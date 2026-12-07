// Tests for XEdDSA packet-signing *policy* - the receive-path accept/reject behavior and the
// send-path signing policy - as opposed to the raw sign/verify primitive (covered in test_crypto).
//
// The decision logic under test lives in Router.cpp free functions. Groups A/B drive a real
// encode -> decode round-trip through the default channel (perhapsEncode/perhapsDecode, black-box,
// no production changes); later groups exercise routing order and policy helpers directly.
//
// The policy contract pinned here:
//   - Compatible (the default) never signs; Balanced and Strict sign broadcasts, and NodeInfo and
//     position even when unicast. Ham mode, which has no PKI, also signs the unicasts PKI would cover;
//     its acks carry an ack proof instead.
//   - A signed NodeInfo must claim the key that signed it, and that key must hash to the sender.
//   - An AES-CCM channel is never signed and overrides the policy: its tag authenticates the packet.
//   - Only Strict drops a packet for lacking a signature, and not on an AES-CCM channel, nor an ack or
//     other routing packet (it carries its own proof), a traceroute, or a key verification message.
//   - A traceroute is never signed, and a signature on one is ignored: every hop rewrites it.
//   - A bad or malformed signature drops the packet in every mode.
//   - Balanced and Strict refuse an unsigned identity update from a known signer, except on an
//     AES-CCM channel (NodeDB::refusesUnsignedIdentity); Compatible accepts it.
//   - An encrypted unicast from a sender whose key we do not hold is answered with PKI_UNKNOWN_PUBKEY and nothing
//     else, which is what makes the sender resend its NodeInfo; every other undecodable frame is dropped silently.
//   - A text DM that draws that answer is not failed by it: our NodeInfo goes out and the DM gets one more
//     attempt, so the first message to a new peer is not the price of pairing with it. One extra attempt only, for a
//     text DM only, and only from the node it was addressed to.
// The regressions guarded are both directions of each rule: signatures spent where they buy nothing
// (Compatible, CCM), and unsigned traffic dropped or trusted where the rule says otherwise.
//
//   Group A  receive-side accept/reject matrix (verify, Strict, AES-CCM override, signer-bit learning)
//   Group B  send-side signing policy (which outgoing packets perhapsEncode signs)
//   Group C  routing pipeline ordering (authenticate before duplicate/retry/relay state)
//   Group E  decoded-ingress policy (checkXeddsaReceivePolicy, the plaintext-MQTT trust boundary)

#include "MeshTypes.h" // include BEFORE TestUtil.h
#include "NodeStatus.h"
#include "TestUtil.h"
#include "airtime.h"
#include "support/MockMeshService.h"
#include <unity.h>

// The whole suite exercises XEdDSA sign/verify and checkXeddsaReceivePolicy, all of which are
// compiled out unless both PKI and XEdDSA are enabled (e.g. stm32 sets MESHTASTIC_EXCLUDE_XEDDSA).
#if !(MESHTASTIC_EXCLUDE_PKI) && !(MESHTASTIC_EXCLUDE_XEDDSA)

#include "UptimeClock.h"
#include "mesh/AckProof.h"
#include "mesh/Channels.h"
#include "mesh/CryptoEngine.h"
#include "mesh/MeshRadio.h"
#include "mesh/MeshService.h"
#include "mesh/NodeDB.h"
#include "mesh/ReliableRouter.h"
#include "mesh/Router.h"
#include "mesh/SinglePortModule.h"
#include "mesh/TransmitHistory.h"
#include "modules/NodeInfoModule.h"
#include "modules/RoutingModule.h"
#include "mqtt/MQTT.h"
#include <ErriezCRC32.h>
#include <cstdio>
#include <cstring>
#include <memory>
#include <pb_decode.h>
#include <pb_encode.h>
#include <vector>

// ---------------------------------------------------------------------------
// Test fixture identifiers
// ---------------------------------------------------------------------------
static constexpr NodeNum LOCAL_NODE = 0x0A0A0A0A;
static constexpr NodeNum REMOTE_NODE = 0x0B0B0B0B;

// A "small" broadcast payload whose signed encoding easily fits a LoRa frame, and an "oversized"
// one whose signed encoding does not, yet still encodes within a LoRa frame unsigned.
static constexpr size_t SMALL_PAYLOAD = 16;
static constexpr size_t OVERSIZED_PAYLOAD = 180;

// ---------------------------------------------------------------------------
// MockNodeDB - inject nodes with controlled public keys / signer bits.
// Mirrors the pattern in test/test_hop_scaling. meshNodes/numMeshNodes are public on NodeDB.
// ---------------------------------------------------------------------------
class MockNodeDB : public NodeDB
{
  public:
    void installDefaultsPreservingIdentity() { installDefaultConfig(true); }

    void clearTestNodes()
    {
        testNodes.clear();
        meshNodes = &testNodes;
        numMeshNodes = 0;
    }

    // Add a bare node and return a stable handle (fetch via getMeshNode so the pointer stays valid
    // even if the vector reallocates after later adds).
    void addNode(NodeNum num)
    {
        meshtastic_NodeInfoLite node = meshtastic_NodeInfoLite_init_zero;
        node.num = num;
        testNodes.push_back(node);
        meshNodes = &testNodes;
        numMeshNodes = testNodes.size();
    }

    void setPublicKey(NodeNum num, const uint8_t *pubKey)
    {
        meshtastic_NodeInfoLite *n = getMeshNode(num);
        TEST_ASSERT_NOT_NULL(n);
        n->public_key.size = 32;
        memcpy(n->public_key.bytes, pubKey, 32);
    }

    void setSignerBit(NodeNum num, bool value)
    {
        meshtastic_NodeInfoLite *n = getMeshNode(num);
        TEST_ASSERT_NOT_NULL(n);
        nodeInfoLiteSetBit(n, NODEINFO_BITFIELD_HAS_XEDDSA_SIGNED_MASK, value);
    }

    void setLongName(NodeNum num, const char *name)
    {
        meshtastic_NodeInfoLite *n = getMeshNode(num);
        TEST_ASSERT_NOT_NULL(n);
        strncpy(n->long_name, name, sizeof(n->long_name) - 1);
        n->long_name[sizeof(n->long_name) - 1] = '\0';
    }

    const char *longName(NodeNum num)
    {
        meshtastic_NodeInfoLite *n = getMeshNode(num);
        TEST_ASSERT_NOT_NULL(n);
        return n->long_name;
    }

    std::vector<meshtastic_NodeInfoLite> testNodes;
};

static MockNodeDB *mockNodeDB = nullptr;

class AuthPipelineRadio : public RadioInterface
{
  public:
    ErrorCode send(meshtastic_MeshPacket *p) override
    {
        sendCalls++;
        lastSent = *p;
        if (holdSent && queuedCount < QUEUED) // the test keeps it waiting
            queued[queuedCount++] = {p->from, p->id};
        packetPool.release(p);
        return failSend ? ERRNO_DISABLED : ERRNO_OK;
    }
    bool cancelSending(NodeNum from, PacketId id) override
    {
        cancelCalls++;
        for (uint8_t i = 0; i < queuedCount; i++) {
            if (queued[i].from == from && queued[i].id == id) {
                queued[i] = queued[--queuedCount];
                return true;
            }
        }
        return false;
    }
    bool findInTxQueue(NodeNum from, PacketId id) override
    {
        findCalls++;
        for (uint8_t i = 0; i < queuedCount; i++)
            if (queued[i].from == from && queued[i].id == id)
                return true;
        return false;
    }
    bool removePendingTXPacket(NodeNum, PacketId, uint32_t) override
    {
        removeCalls++;
        return true;
    }
    uint32_t getPacketTime(uint32_t, bool = false) override { return 7; }
    void reset()
    {
        sendCalls = cancelCalls = findCalls = removeCalls = 0;
        failSend = false;
        holdSent = false;
        queuedCount = 0;
    }
    /// One waiting packet leaves the queue: it has gone out.
    void releaseQueued(PacketId id)
    {
        for (uint8_t i = 0; i < queuedCount; i++) {
            if (queued[i].id == id) {
                queued[i] = queued[--queuedCount];
                return;
            }
        }
    }

    bool failSend = false;
    bool holdSent = false; // test switch: what the radio takes stays waiting until released
    struct Queued {
        NodeNum from;
        PacketId id;
    };
    static constexpr uint8_t QUEUED = 16; // what the transmit queue holds
    Queued queued[QUEUED] = {};
    uint8_t queuedCount = 0;
    uint32_t sendCalls = 0;
    meshtastic_MeshPacket lastSent{};
    uint32_t cancelCalls = 0;
    uint32_t findCalls = 0;
    uint32_t removeCalls = 0;
};

class AuthPipelineRouter : public ReliableRouter
{
  public:
    bool filter(meshtastic_MeshPacket *p) { return ReliableRouter::shouldFilterReceived(p); }
    bool historyContains(const meshtastic_MeshPacket *p) { return wasSeenRecently(p, false); }
    void remember(const meshtastic_MeshPacket *p) { wasSeenRecently(p, true); }
    void forgetRelayer(uint8_t relay, PacketId id, NodeNum from) { removeRelayer(relay, id, from); }
    bool handleUpgrade(meshtastic_MeshPacket *p) { return perhapsHandleUpgradedPacket(p); }
    /// What the router does with a rebroadcast of one of our own packets that we overhear.
    void implicitAck(const meshtastic_MeshPacket *p) { perhapsGenerateImplicitAckForOwnOverheard(p); }
    void addPending(const meshtastic_MeshPacket &p, uint32_t nextTx, uint8_t retries = NUM_INTERMEDIATE_RETX)
    {
        auto *copy = packetPool.allocCopy(p);
        TEST_ASSERT_NOT_NULL(copy);
        const GlobalPacketId key(copy);
        pending.emplace(key, PendingPacket(copy, retries));
        pending.at(key).nextTxMsec = nextTx;
    }
    uint8_t pendingRetriesLeft(NodeNum from, PacketId id)
    {
        PendingPacket *entry = findPendingPacket(from, id);
        return entry ? entry->numRetransmissions : 0;
    }
    uint32_t pendingNextTx(NodeNum from, PacketId id)
    {
        PendingPacket *entry = findPendingPacket(from, id);
        return entry ? entry->nextTxMsec : 0;
    }
    uint8_t pendingTotalAttempts(NodeNum from, PacketId id)
    {
        PendingPacket *entry = findPendingPacket(from, id);
        return entry ? entry->initialNumRetransmissions + 1 : 0;
    }
    size_t pendingCount() const { return pending.size(); }
    static constexpr uint32_t settledLifetimeMs() { return SETTLED_RETRY_LIFETIME_MS; }
    static constexpr uint8_t settledSlots() { return SETTLED_RETRIES; }
    static constexpr uint32_t retryNodeInfoHoldMs() { return RETRY_NODEINFO_HOLD_MS; }
    /// The id the send that first went out under originalId is pending under now (0 unless it was retried).
    PacketId pendingRetryId(NodeNum from, PacketId originalId)
    {
        for (auto &entry : pending) {
            if (entry.second.retryOriginalId == originalId && entry.first.node == from)
                return entry.second.packet->id;
        }
        return 0;
    }
    /// The answer the production router gives a PKI packet from a key it does not hold.
    void refuseUnknownKey(const meshtastic_MeshPacket *p) { nakUnknownPublicKey(p); }
    void clearPending()
    {
        for (auto &entry : pending)
            packetPool.release(entry.second.packet);
        pending.clear();
        for (auto &send : settledRetries)
            send = {};
    }
};

class AuthPipelineRoutingModule : public RoutingModule
{
  public:
    void sendAckNak(meshtastic_Routing_Error err, NodeNum to, PacketId idFrom, ChannelIndex channel, uint8_t hopLimit = 0,
                    bool ackWantsAck = false, const meshtastic_MeshPacket *relaySource = nullptr) override
    {
        ackCalls++;
        lastAckNak = {err, to, idFrom};
        if (relayToLocal) { // the node's routing module hands the answer to the router, which delivers it to the phone
            meshtastic_MeshPacket *p = allocAckNak(err, to, idFrom, channel, hopLimit, relaySource);
            if (p && router->sendLocal(p) == ERRNO_SHOULD_RELEASE)
                packetPool.release(p);
        }
    }
    bool relayToLocal = false;
    uint32_t ackCalls = 0;
    struct AckNak {
        meshtastic_Routing_Error error;
        NodeNum to;
        PacketId idFrom;
    } lastAckNak{};
};

class AuthPipelineModule : public SinglePortModule
{
  public:
    AuthPipelineModule() : SinglePortModule("authPipeline", meshtastic_PortNum_POSITION_APP) {}
    ProcessMessage handleReceived(const meshtastic_MeshPacket &mp) override
    {
        calls++;
        lastAckProofStatus = mp.ack_proof_status;
        return ProcessMessage::CONTINUE;
    }
    uint32_t calls = 0;
    meshtastic_MeshPacket_AckProofStatus lastAckProofStatus = meshtastic_MeshPacket_AckProofStatus_ACK_PROOF_ABSENT;
};

class AuthPipelineMqtt : public MQTT
{
  public:
    int queueSize() { return mqttQueue.numUsed(); }
    std::string popTopic()
    {
        std::unique_ptr<QueueEntry> entry(mqttQueue.dequeuePtr(0));
        return entry ? entry->topic : std::string();
    }
    void clearQueue()
    {
        while (QueueEntry *entry = mqttQueue.dequeuePtr(0))
            delete entry;
    }
};

static AuthPipelineRouter *pipelineRouter = nullptr;
static AuthPipelineRadio *pipelineRadio = nullptr;
static AuthPipelineRoutingModule *pipelineRouting = nullptr;
static AuthPipelineModule *pipelineModule = nullptr;
static AuthPipelineMqtt *pipelineMqtt = nullptr;
static MeshService *pipelineService = nullptr;
// The NodeInfoModule useNodeInfoModule() installs. tearDown() deletes it, after a failed assertion too.
static NodeInfoModule *pipelineNodeInfo = nullptr;
static NodeInfoModule *savedNodeInfoModule = nullptr;
static void removeNodeInfoModule();

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

// Build a decoded packet with a deterministic payload of the requested size.
static meshtastic_MeshPacket makeDecoded(NodeNum from, NodeNum to, meshtastic_PortNum port, size_t payloadLen)
{
    meshtastic_MeshPacket p = meshtastic_MeshPacket_init_zero;
    p.from = from;
    p.to = to;
    p.id = 0x12345678;
    p.channel = 0; // primary channel index (perhapsEncode rewrites this to the channel hash)
    p.which_payload_variant = meshtastic_MeshPacket_decoded_tag;
    p.decoded.portnum = port;
    p.decoded.payload.size = payloadLen;
    for (size_t i = 0; i < payloadLen; i++)
        p.decoded.payload.bytes[i] = (uint8_t)(i & 0xff);
    return p;
}

// Sign a decoded packet with the CryptoEngine's current key - used to simulate a *remote* signer,
// because perhapsEncode only auto-signs packets that originate from us.
static void signWithCurrentKey(meshtastic_MeshPacket *p)
{
    bool ok = crypto->xeddsa_sign(p->from, p->id, p->to, &p->decoded, p->decoded.xeddsa_signature.bytes);
    TEST_ASSERT_TRUE_MESSAGE(ok, "xeddsa_sign failed in test setup");
    p->decoded.xeddsa_signature.size = XEDDSA_SIGNATURE_SIZE;
}

// Encrypt (perhapsEncode) then decrypt+evaluate (perhapsDecode) the same packet in place.
static DecodeState roundTrip(meshtastic_MeshPacket *p)
{
    meshtastic_Routing_Error enc = perhapsEncode(p);
    TEST_ASSERT_EQUAL_MESSAGE(meshtastic_Routing_Error_NONE, enc, "perhapsEncode did not succeed");
    TEST_ASSERT_EQUAL_MESSAGE(meshtastic_MeshPacket_encrypted_tag, p->which_payload_variant,
                              "perhapsEncode left packet unencrypted");
    return perhapsDecode(p);
}

static meshtastic_MeshPacket channelEncode(meshtastic_MeshPacket p)
{
    uint8_t encoded[MAX_LORA_PAYLOAD_LEN + 1] = {};
    const size_t encodedSize = pb_encode_to_bytes(encoded, sizeof(encoded), &meshtastic_Data_msg, &p.decoded);
    TEST_ASSERT_GREATER_THAN(0, encodedSize);
    const int16_t hash = channels.setActiveByIndex(p.channel);
    TEST_ASSERT_GREATER_OR_EQUAL(0, hash);
    crypto->encryptPacket(p.from, p.id, encodedSize, encoded);
    memcpy(p.encrypted.bytes, encoded, encodedSize);
    p.encrypted.size = encodedSize;
    p.channel = hash;
    p.which_payload_variant = meshtastic_MeshPacket_encrypted_tag;
    return p;
}

static meshtastic_MeshPacket makeSignedWirePacket(NodeNum from, NodeNum to, PacketId id, uint8_t hopLimit = 1,
                                                  uint8_t hopStart = 2, uint8_t nextHop = NO_NEXT_HOP_PREFERENCE,
                                                  uint8_t relayNode = 0x33, bool valid = true)
{
    meshtastic_MeshPacket p = makeDecoded(from, to, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    p.id = id;
    p.hop_limit = hopLimit;
    p.hop_start = hopStart;
    p.next_hop = nextHop;
    p.relay_node = relayNode;
    p.transport_mechanism = meshtastic_MeshPacket_TransportMechanism_TRANSPORT_LORA;
    signWithCurrentKey(&p);
    if (!valid)
        p.decoded.xeddsa_signature.bytes[0] ^= 0x80;
    return channelEncode(p);
}

static bool remoteSignerBit()
{
    return nodeInfoLiteHasXeddsaSigned(mockNodeDB->getMeshNode(REMOTE_NODE));
}

static void setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy policy)
{
    config.security.packet_signature_policy = policy;
}

// Size a Data message exactly as the wire encoder would.
static size_t encodedDataSize(const meshtastic_Data *d)
{
    size_t s = 0;
    TEST_ASSERT_TRUE_MESSAGE(pb_get_encoded_size(&s, &meshtastic_Data_msg, d), "pb_get_encoded_size failed");
    return s;
}

// Would this Data still fit a LoRa frame with a 64-byte signature attached? Mirror of the
// production gate in Router.cpp (signedDataFits).
static bool signedEncodingFits(const meshtastic_Data *d)
{
    meshtastic_Data copy = *d;
    copy.xeddsa_signature.size = XEDDSA_SIGNATURE_SIZE;
    return encodedDataSize(&copy) + MESHTASTIC_HEADER_LENGTH <= MAX_LORA_PAYLOAD_LEN;
}

// Switch the primary channel (index 0, default PSK) to AES-CCM, as `use_aead` on a real channel does.
// The default PSK keeps fixupChannel() from clearing the flag again.
static void useAeadPrimaryChannel()
{
    channels.getByIndex(0).settings.use_aead = true;
    channels.onConfigChanged();
    TEST_ASSERT_TRUE_MESSAGE(channels.isAEADEnabled(0), "fixture must leave channel 0 on AES-CCM");
}

// ---------------------------------------------------------------------------
// Unity lifecycle
// ---------------------------------------------------------------------------
void setUp(void)
{
    service = pipelineService;

    // Construct the mock FIRST: the NodeDB constructor can reload persisted state from the
    // host filesystem (portduino VFS) and repopulate the globals - a saved private key
    // re-enables the PKI encrypt path and fails the unicast tests on hosts with leftover prefs.
    mockNodeDB = new MockNodeDB();
    mockNodeDB->clearTestNodes();
#if WARM_NODE_COUNT > 0
    mockNodeDB->warmStore.clear();
#endif
    nodeDB = mockNodeDB;

    // Clean global config/owner AFTER the ctor; zeroed config => rebroadcast ALL (no KNOWN_ONLY
    // drop) and security.private_key.size == 0 (PKI encrypt path skipped => simple channel crypto).
    config = meshtastic_LocalConfig_init_zero;
    moduleConfig = meshtastic_LocalModuleConfig_init_zero;
    owner = meshtastic_User_init_zero;
    // Default to Balanced, the lowest policy that signs and guards signer identity. Production
    // defaults to COMPATIBLE; tests that cover that mode opt in explicitly.
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_BALANCED);
    myNodeInfo.my_node_num = LOCAL_NODE; // drives isFromUs()/getFrom()/isToUs()

    // Working primary channel with the default PSK so encrypt/decrypt round-trips.
    channels.initDefaults();
    channels.onConfigChanged();

    pipelineRouter->clearPending();
    pipelineRouter->rxDupe = 0;
    pipelineRouter->txRelayCanceled = 0;
    pipelineRadio->reset();
    pipelineRouting->ackCalls = 0;
    pipelineRouting->relayToLocal = false;
    pipelineModule->calls = 0;
    pipelineMqtt->clearQueue();
    while (meshtastic_MeshPacket *queued = pipelineService->getForPhone())
        packetPool.release(queued);
    while (meshtastic_QueueStatus *queued = pipelineService->getQueueStatusForPhone())
        pipelineService->releaseQueueStatusToPool(queued);
    resetRoutingAuthEvaluationCount();
}

// Set while C14's saturated AirTime is installed; see useDutyCycleSaturatedAirTime() below.
static AirTime *c14SavedAirTime = nullptr;

void tearDown(void)
{
    // A test that armed the recent-send window may end early: leave no transmit history behind for the next one.
    if (transmitHistory) {
        delete transmitHistory;
        transmitHistory = nullptr;
    }
    removeNodeInfoModule();

    delete mockNodeDB;
    mockNodeDB = nullptr;
    nodeDB = nullptr;

    // Restore globals here, not at the end of a test body: an assertion aborts the body, and these
    // would otherwise leak into every later case. The injected clock is the one the N8-N11
    // suppression-window cases drive; the region and the AirTime swap are C14's duty-cycle setup.
    Time::useRealClock();
    Time::resetMonotonicForTests();
    config.lora.region = meshtastic_Config_LoRaConfig_RegionCode_US;
    initRegion();
    if (c14SavedAirTime) {
        airTime = c14SavedAirTime;
        c14SavedAirTime = nullptr;
    }
}

// ===========================================================================
// Group A - receive-side accept/reject matrix
// ===========================================================================

// A1: valid signature from a node whose key we know -> accepted, marked signed, signer bit learned.
void test_A1_valid_signature_accepted_and_learns_signer(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv); // engine now holds REMOTE's key
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    TEST_ASSERT_FALSE(remoteSignerBit()); // not known as a signer yet

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    signWithCurrentKey(&p);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_TRUE(p.xeddsa_signed);
    TEST_ASSERT_TRUE_MESSAGE(remoteSignerBit(), "verified signature must set the signer bit");
}

// A2: a tampered signature from a known key -> dropped.
void test_A2_bad_signature_dropped(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    signWithCurrentKey(&p);
    p.decoded.xeddsa_signature.bytes[0] ^= 0xFF; // corrupt the signature

    TEST_ASSERT_EQUAL(DECODE_POLICY_REJECT, roundTrip(&p));
}

// A3: signed packet but we have no key for the sender -> accepted unverified, signer bit NOT set.
void test_A3_signed_no_pubkey_accepted_unverified(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_BALANCED);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE); // node exists, but no public key stored

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    signWithCurrentKey(&p);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_FALSE_MESSAGE(p.xeddsa_signed, "cannot be marked verified without a key");
    TEST_ASSERT_FALSE_MESSAGE(remoteSignerBit(), "must not learn signer without verifying");
}

// A4: Balanced accepts an unsigned broadcast even from a known signer - only Strict drops a packet
// for being unsigned. Firmware before 2.8 strips signatures when relaying, so this is normal
// traffic. It must arrive unmarked, and the signer memory must survive for the identity guard
// (NodeDB::refusesUnsignedIdentity). A reject here means the removed downgrade drop is back.
void test_A4_balanced_accepts_unsigned_broadcast_from_signer(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true); // we've seen this node sign before

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    // from != us, so perhapsEncode leaves it unsigned.

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_FALSE(p.xeddsa_signed);
    TEST_ASSERT_TRUE_MESSAGE(remoteSignerBit(), "an unsigned packet must not erase the signer memory");
}

// A5: no prior knowledge - unsigned small broadcast from a non-signer -> accepted.
void test_A5_unsigned_broadcast_from_nonsigner_accepted(void)
{
    mockNodeDB->addNode(REMOTE_NODE); // signer bit clear

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

// A6: unsigned UNICAST from a known signer -> accepted (unicasts are never signed).
void test_A6_unsigned_unicast_from_signer_accepted(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);

    // Unicast to us; PRIVATE_APP avoids the unrelated legacy-DM rejection for TEXT_MESSAGE_APP.
    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_PRIVATE_APP, SMALL_PAYLOAD);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
}

void test_A10_compatible_accepts_unsigned_broadcast_from_signer(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
}

void test_A11_strict_rejects_unsigned_all_portnums_destinations_and_sizes(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    const meshtastic_PortNum ports[] = {
        meshtastic_PortNum_TEXT_MESSAGE_APP, meshtastic_PortNum_POSITION_APP, meshtastic_PortNum_TELEMETRY_APP,
        meshtastic_PortNum_NODEINFO_APP,     meshtastic_PortNum_WAYPOINT_APP,
    };
    for (const auto port : ports) {
        meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, port, SMALL_PAYLOAD);
        TEST_ASSERT_EQUAL(DECODE_POLICY_REJECT, roundTrip(&p));
    }

    meshtastic_MeshPacket unicast = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_POLICY_REJECT, roundTrip(&unicast));

    meshtastic_MeshPacket oversized =
        makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, OVERSIZED_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_POLICY_REJECT, roundTrip(&oversized));
}

void test_A12_strict_rejects_signed_packet_without_key(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    signWithCurrentKey(&p);
    TEST_ASSERT_EQUAL(DECODE_POLICY_REJECT, roundTrip(&p));
}

void test_A13_strict_accepts_locally_authenticated_pki_packet(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub);

    meshtastic_Data data = meshtastic_Data_init_zero;
    data.portnum = meshtastic_PortNum_PRIVATE_APP;
    data.payload.size = SMALL_PAYLOAD;
    memset(data.payload.bytes, 0x5A, data.payload.size);
    uint8_t plaintext[MAX_LORA_PAYLOAD_LEN + 1] = {};
    const size_t plaintextSize = pb_encode_to_bytes(plaintext, sizeof(plaintext), &meshtastic_Data_msg, &data);
    TEST_ASSERT_GREATER_THAN(0, plaintextSize);

    meshtastic_NodeInfoLite_public_key_t localKey = {32, {0}};
    memcpy(localKey.bytes, localPub, sizeof(localPub));
    meshtastic_MeshPacket p = meshtastic_MeshPacket_init_zero;
    p.from = REMOTE_NODE;
    p.to = LOCAL_NODE;
    p.id = 0x0CC01234;
    p.channel = 0;
    p.which_payload_variant = meshtastic_MeshPacket_encrypted_tag;
    crypto->setDHPrivateKey(remotePriv);
    TEST_ASSERT_TRUE(crypto->encryptCurve25519(p.to, p.from, localKey, p.id, plaintextSize, plaintext, p.encrypted.bytes));
    p.encrypted.size = plaintextSize + MESHTASTIC_PKC_OVERHEAD;

    // Only the receiver's private key can establish the local pki_encrypted authentication marker.
    crypto->setDHPrivateKey(localPriv);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, perhapsDecode(&p));
    TEST_ASSERT_TRUE(p.pki_encrypted);
    TEST_ASSERT_EQUAL(meshtastic_PortNum_PRIVATE_APP, p.decoded.portnum);
}

void test_A13b_strict_rejects_spoofed_pki_flag_on_encrypted_ingress(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_NONE, perhapsEncode(&p));
    p.pki_encrypted = true;
    p.public_key.size = 32;
    memset(p.public_key.bytes, 0xAB, p.public_key.size);

    TEST_ASSERT_EQUAL(DECODE_POLICY_REJECT, perhapsDecode(&p));
    TEST_ASSERT_FALSE(p.pki_encrypted);
    TEST_ASSERT_EQUAL(0, p.public_key.size);
}

void test_A14_strict_bootstraps_identity_bound_signed_nodeinfo(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    const NodeNum signer = crc32Buffer(pub, sizeof(pub));

    meshtastic_User user = meshtastic_User_init_zero;
    user.public_key.size = sizeof(pub);
    memcpy(user.public_key.bytes, pub, sizeof(pub));
    meshtastic_MeshPacket p = makeDecoded(signer, NODENUM_BROADCAST, meshtastic_PortNum_NODEINFO_APP, 0);
    p.decoded.payload.size =
        pb_encode_to_bytes(p.decoded.payload.bytes, sizeof(p.decoded.payload.bytes), &meshtastic_User_msg, &user);
    signWithCurrentKey(&p);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    const meshtastic_NodeInfoLite *node = mockNodeDB->getMeshNode(signer);
    TEST_ASSERT_NOT_NULL(node);
    TEST_ASSERT_EQUAL_UINT8_ARRAY(pub, node->public_key.bytes, sizeof(pub));
    TEST_ASSERT_TRUE(p.xeddsa_signed);
}

void test_A15_strict_rejects_nodeinfo_key_without_identity_binding(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);

    meshtastic_User user = meshtastic_User_init_zero;
    user.public_key.size = sizeof(pub);
    memcpy(user.public_key.bytes, pub, sizeof(pub));
    meshtastic_MeshPacket p =
        makeDecoded(crc32Buffer(pub, sizeof(pub)) ^ 1, NODENUM_BROADCAST, meshtastic_PortNum_NODEINFO_APP, 0);
    p.decoded.payload.size =
        pb_encode_to_bytes(p.decoded.payload.bytes, sizeof(p.decoded.payload.bytes), &meshtastic_User_msg, &user);
    signWithCurrentKey(&p);

    TEST_ASSERT_EQUAL(DECODE_POLICY_REJECT, roundTrip(&p));
    TEST_ASSERT_NULL(mockNodeDB->getMeshNode(p.from));
}

void test_A16_compatible_rejects_invalid_first_contact_nodeinfo(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);

    meshtastic_User user = meshtastic_User_init_zero;
    user.public_key.size = sizeof(pub);
    memcpy(user.public_key.bytes, pub, sizeof(pub));
    meshtastic_MeshPacket p =
        makeDecoded(crc32Buffer(pub, sizeof(pub)) ^ 1, NODENUM_BROADCAST, meshtastic_PortNum_NODEINFO_APP, 0);
    p.decoded.payload.size =
        pb_encode_to_bytes(p.decoded.payload.bytes, sizeof(p.decoded.payload.bytes), &meshtastic_User_msg, &user);
    signWithCurrentKey(&p);

    TEST_ASSERT_EQUAL(DECODE_POLICY_REJECT, roundTrip(&p));
}

#if WARM_NODE_COUNT > 0
void test_A17_strict_verifies_signer_from_warm_key_store(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    TEST_ASSERT_TRUE(mockNodeDB->warmStore.absorb(REMOTE_NODE, 1, pub));
    TEST_ASSERT_NULL(mockNodeDB->getMeshNode(REMOTE_NODE));

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    signWithCurrentKey(&p);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_TRUE(p.xeddsa_signed);
    const meshtastic_NodeInfoLite *rehydrated = mockNodeDB->getMeshNode(REMOTE_NODE);
    TEST_ASSERT_NOT_NULL_MESSAGE(rehydrated, "verified warm signer must be re-admitted to the hot store");
    TEST_ASSERT_EQUAL_UINT8_ARRAY(pub, rehydrated->public_key.bytes, sizeof(pub));
    TEST_ASSERT_TRUE_MESSAGE(nodeInfoLiteHasXeddsaSigned(rehydrated), "re-admitted signer must retain its signer memory");

    // Model its next hot-store eviction and prove Balanced still remembers the signer - so it keeps
    // refusing unsigned identity updates - without allocating a hot node merely to ask.
    // Mirror what NodeDB eviction actually stores for a signer: warmProtectedCategory() yields
    // XeddsaSigner *and* the dedicated warm signer bit is set from nodeInfoLiteHasXeddsaSigned().
    // isKnownXeddsaSigner() reads that signer bit, not the protected category.
    TEST_ASSERT_TRUE(mockNodeDB->warmStore.absorb(REMOTE_NODE, 2, pub, meshtastic_Config_DeviceConfig_Role_CLIENT,
                                                  static_cast<uint8_t>(WarmProtected::XeddsaSigner), /*signer=*/true));
    mockNodeDB->clearTestNodes();
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_BALANCED);
    TEST_ASSERT_TRUE_MESSAGE(mockNodeDB->refusesUnsignedIdentity(REMOTE_NODE, 0, false),
                             "Balanced signer memory must survive repeated hot-store eviction");
    TEST_ASSERT_NULL_MESSAGE(mockNodeDB->getMeshNode(REMOTE_NODE), "asking must not allocate a hot node");
}
#endif

// A18-A20: an AES-CCM channel overrides the signature policy. Its packets are never signed (B19),
// and the CCM tag already authenticates them, so Strict must not drop them for lacking a
// signature - otherwise Strict and a CCM channel could not be used together at all. A bad
// signature is still dropped there, as in every mode.

// A18: Strict accepts an unsigned packet on a CCM channel.
void test_A18_strict_accepts_unsigned_on_aead_channel(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    useAeadPrimaryChannel();
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

// A19: Strict accepts a signature it cannot verify on a CCM channel - an older node still signs
// there, and its key may not be known yet. Off a CCM channel A12 drops the same packet.
void test_A19_strict_accepts_unverifiable_signature_on_aead_channel(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    useAeadPrimaryChannel();
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv); // signing key the receiver does not hold

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    signWithCurrentKey(&p);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_FALSE_MESSAGE(p.xeddsa_signed, "cannot be marked verified without a key");
}

// A20: a bad signature is dropped on a CCM channel too: the override relaxes what must be signed,
// not what a signature that is present must prove.
void test_A20_bad_signature_dropped_on_aead_channel(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    useAeadPrimaryChannel();
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    signWithCurrentKey(&p);
    p.decoded.xeddsa_signature.bytes[0] ^= 0xFF;

    TEST_ASSERT_EQUAL(DECODE_POLICY_REJECT, roundTrip(&p));
}

// A21-A23: a signed NodeInfo verified against a key we already store must be internally
// consistent - it claims the key that signed it, and that key hashes to the sender's node number,
// as first contact already requires (A14/A15). Without this, a valid signature would vouch for a
// NodeInfo advertising someone else's key, or a key planted on trust under the wrong node number
// could keep proving itself with fresh signatures.

// Encode a NodeInfo from `from` advertising `advertised`, signed with the engine's current key.
static meshtastic_MeshPacket makeSignedNodeInfo(NodeNum from, const uint8_t *advertised)
{
    meshtastic_User user = meshtastic_User_init_zero;
    user.public_key.size = 32;
    memcpy(user.public_key.bytes, advertised, 32);
    meshtastic_MeshPacket p = makeDecoded(from, LOCAL_NODE, meshtastic_PortNum_NODEINFO_APP, 0);
    p.decoded.request_id = 0x5EED0002; // shaped as a reply to our request
    p.decoded.payload.size =
        pb_encode_to_bytes(p.decoded.payload.bytes, sizeof(p.decoded.payload.bytes), &meshtastic_User_msg, &user);
    signWithCurrentKey(&p);
    return p;
}

// A21: signed by the stored key, but advertising a different key -> dropped, signer not learned.
void test_A21_signed_nodeinfo_advertising_another_key_dropped(void)
{
    uint8_t otherPub[32], otherPriv[32], pub[32], priv[32];
    crypto->generateKeyPair(otherPub, otherPriv);
    crypto->generateKeyPair(pub, priv); // generated last, so the engine signs with this one
    const NodeNum signer = crc32Buffer(pub, sizeof(pub));
    mockNodeDB->addNode(signer);
    mockNodeDB->setPublicKey(signer, pub);

    meshtastic_MeshPacket p = makeSignedNodeInfo(signer, otherPub);

    TEST_ASSERT_EQUAL(DECODE_POLICY_REJECT, roundTrip(&p));
    TEST_ASSERT_FALSE(nodeInfoLiteHasXeddsaSigned(mockNodeDB->getMeshNode(signer)));
}

// A22: advertising the stored key that signed it, but that key does not hash to the sender -> a key
// planted on trust under the wrong node number, dropped.
void test_A22_signed_nodeinfo_with_unbound_stored_key_dropped(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE); // REMOTE_NODE is not crc32(pub)
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    meshtastic_MeshPacket p = makeSignedNodeInfo(REMOTE_NODE, pub);

    TEST_ASSERT_EQUAL(DECODE_POLICY_REJECT, roundTrip(&p));
    TEST_ASSERT_FALSE(remoteSignerBit());
}

// A23: control - the consistent reply is accepted and marked signed.
void test_A23_consistent_signed_nodeinfo_reply_accepted(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    const NodeNum signer = crc32Buffer(pub, sizeof(pub));
    mockNodeDB->addNode(signer);
    mockNodeDB->setPublicKey(signer, pub);

    meshtastic_MeshPacket p = makeSignedNodeInfo(signer, pub);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_TRUE(p.xeddsa_signed);
}

// A24-A26: Strict does not drop acks or traceroutes. An ack carries its own proof (AckProof.h),
// and a traceroute is rewritten at every hop so it can never carry a valid signature. If A24 fails,
// a Strict node never sees an ack and retransmits every reliable packet to exhaustion; if A25
// fails, traceroutes through or to a Strict node stop working.

// A24: an unsigned ack reaches a Strict node.
void test_A24_strict_accepts_unsigned_ack(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    meshtastic_MeshPacket ack = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_ROUTING_APP, SMALL_PAYLOAD);
    ack.decoded.request_id = 0xACC0FFEE;

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&ack));
    TEST_ASSERT_FALSE(ack.xeddsa_signed);
}

// A25: unsigned traceroute requests and replies reach a Strict node.
void test_A25_strict_accepts_unsigned_traceroute(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    meshtastic_MeshPacket request = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_TRACEROUTE_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&request));

    meshtastic_MeshPacket reply = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_TRACEROUTE_APP, SMALL_PAYLOAD);
    reply.decoded.request_id = 0x7AACE001;
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&reply));
}

// A27: Strict accepts an unsigned key verification message. The bootstrap messages (M1/M2) go out
// channel-encrypted precisely because the peer's key is not known yet, so they cannot carry a
// signature the receiver could verify; the handshake is authenticated by the security number the
// users exchange, which hash1 binds to both keys. If this fails, two Strict nodes that do not
// already hold each other's keys can never run key verification.
void test_A27_strict_accepts_unsigned_key_verification(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_KEY_VERIFICATION_APP, SMALL_PAYLOAD);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

// A26: a signature on a traceroute is ignored rather than verified. Older firmware signed some
// traceroutes, and after one relay rewrote them those signatures no longer verify; dropping them as
// bad signatures would cut those traceroutes off. The packet is accepted but never marked signed.
void test_A26_traceroute_signature_ignored(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_TRACEROUTE_APP, SMALL_PAYLOAD);
    signWithCurrentKey(&p);
    p.decoded.payload.bytes[0] ^= 0xFF; // a relay rewrote the route after it was signed

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

// ===========================================================================
// Group B - send-side signing policy (perhapsEncode)
// ===========================================================================

// B1: our own small broadcast is auto-signed (and verifies on the way back in).
void test_B1_local_broadcast_is_signed(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv); // engine signs with this; store the matching pubkey for us
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_EQUAL_MESSAGE(XEDDSA_SIGNATURE_SIZE, p.decoded.xeddsa_signature.size, "broadcast should be auto-signed");
    TEST_ASSERT_TRUE(p.xeddsa_signed);
}

// B2: preserve the existing wire behavior: a non-PKI unicast is not signed, other than the NodeInfo
// and position unicasts B21/B23 pin.
void test_B2_local_unicast_not_signed(void)
{
    mockNodeDB->addNode(REMOTE_NODE);

    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_PRIVATE_APP, SMALL_PAYLOAD);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_EQUAL_MESSAGE(0, p.decoded.xeddsa_signature.size, "unicast must remain unsigned");
}

// B3: our own oversized broadcast is NOT signed (signature wouldn't fit).
void test_B3_local_oversized_broadcast_not_signed(void)
{
    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, OVERSIZED_PAYLOAD);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_EQUAL_MESSAGE(0, p.decoded.xeddsa_signature.size, "oversized broadcast must not be signed");
}

// B4: F2 regression sweep - every broadcast payload size that fits a LoRa frame unsigned must
// still be deliverable: signing steps aside exactly when the signed encoding stops fitting,
// never producing TOO_LARGE (the old heuristic dead-banded payloads 167-168). Because the first
// verified packet sets our signer bit in the mock DB, the later unsigned sizes also prove an
// unsigned packet from a known signer is still accepted under Balanced.
void test_B4_all_broadcast_sizes_deliverable_no_deadband(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);

    bool sawSigned = false, sawUnsigned = false;
    for (size_t n = 1; n <= 232; n++) {
        char msg[32];
        snprintf(msg, sizeof(msg), "payload size %u", (unsigned)n);

        meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, n);
        TEST_ASSERT_EQUAL_MESSAGE(DECODE_SUCCESS, roundTrip(&p), msg);

        // Exact oracle: signed iff the signed encoding fits the frame. signedEncodingFits() forces
        // the signature size itself, so it reads the same whether or not p.decoded came back signed.
        const bool isSigned = p.decoded.xeddsa_signature.size == XEDDSA_SIGNATURE_SIZE;
        TEST_ASSERT_EQUAL_MESSAGE(signedEncodingFits(&p.decoded), isSigned, msg);

        if (isSigned) {
            TEST_ASSERT_FALSE_MESSAGE(sawUnsigned, msg);    // monotonic: once too big, never signed again
            TEST_ASSERT_TRUE_MESSAGE(p.xeddsa_signed, msg); // and it verified on the way back in
            sawSigned = true;
        } else {
            sawUnsigned = true;
        }
    }
    TEST_ASSERT_TRUE_MESSAGE(sawSigned, "sweep never produced a signed packet");
    TEST_ASSERT_TRUE_MESSAGE(sawUnsigned, "sweep never crossed the fit boundary");
}

// B5: a client-preset signature on a packet outside the existing broadcast sign class is discarded.
void test_B5_preset_signature_on_local_packet_cleared(void)
{
    mockNodeDB->addNode(REMOTE_NODE);

    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_PRIVATE_APP, SMALL_PAYLOAD);
    p.decoded.xeddsa_signature.size = XEDDSA_SIGNATURE_SIZE;
    memset(p.decoded.xeddsa_signature.bytes, 0xAB, XEDDSA_SIGNATURE_SIZE);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_EQUAL_MESSAGE(0, p.decoded.xeddsa_signature.size, "preset signature must be discarded on unicast");
}

// B6: the exact-fit gate tracks Data *shape*, not just payload size. A tapback-style broadcast
// (want_response + reply_id + emoji) carries extra wire bytes that shift the fit boundary; the
// sweep proves no dead band exists for that shape either, and - once the signer bit is learned -
// that its unsigned sizes are still accepted. Window
// straddles this shape's boundary; capped at 200 so even the unsigned rich encoding stays well
// inside the frame (at n=221 it first hits the pre-existing, signing-unrelated TOO_LARGE).
void test_B6_rich_shape_sweep_no_deadband(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);

    bool sawSigned = false, sawUnsigned = false;
    for (size_t n = 100; n <= 200; n++) {
        char msg[32];
        snprintf(msg, sizeof(msg), "payload size %u", (unsigned)n);

        meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, n);
        p.decoded.want_response = true;
        p.decoded.reply_id = 0x11223344;
        p.decoded.emoji = 1;
        TEST_ASSERT_EQUAL_MESSAGE(DECODE_SUCCESS, roundTrip(&p), msg);

        const bool isSigned = p.decoded.xeddsa_signature.size == XEDDSA_SIGNATURE_SIZE;
        TEST_ASSERT_EQUAL_MESSAGE(signedEncodingFits(&p.decoded), isSigned, msg);

        if (isSigned) {
            TEST_ASSERT_FALSE_MESSAGE(sawUnsigned, msg);
            TEST_ASSERT_TRUE_MESSAGE(p.xeddsa_signed, msg);
            sawSigned = true;
        } else {
            sawUnsigned = true;
        }
    }
    TEST_ASSERT_TRUE_MESSAGE(sawSigned, "rich sweep never produced a signed packet");
    TEST_ASSERT_TRUE_MESSAGE(sawUnsigned, "rich sweep never crossed the fit boundary");
}

void test_B7_infrastructure_port_signing_matrix(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);

    const meshtastic_PortNum ports[] = {
        meshtastic_PortNum_NODEINFO_APP,
        meshtastic_PortNum_ROUTING_APP,
        meshtastic_PortNum_TRACEROUTE_APP,
        meshtastic_PortNum_POSITION_APP,
    };
    for (const auto port : ports) {
        // A traceroute is never signed: every hop rewrites it (B22).
        const size_t broadcastExpected = port == meshtastic_PortNum_TRACEROUTE_APP ? 0 : XEDDSA_SIGNATURE_SIZE;
        meshtastic_MeshPacket broadcast = makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, port, SMALL_PAYLOAD);
        TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&broadcast));
        TEST_ASSERT_EQUAL_MESSAGE(broadcastExpected, broadcast.decoded.xeddsa_signature.size,
                                  "signable infrastructure broadcast must be signed, traceroute never");

        // NodeInfo and position are signed even when unicast (B21, B23); acks and traceroutes are not.
        meshtastic_MeshPacket unicast = makeDecoded(LOCAL_NODE, REMOTE_NODE, port, SMALL_PAYLOAD);
        TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&unicast));
        const bool signedPort = port == meshtastic_PortNum_NODEINFO_APP || port == meshtastic_PortNum_POSITION_APP;
        TEST_ASSERT_EQUAL_MESSAGE(signedPort ? XEDDSA_SIGNATURE_SIZE : 0, unicast.decoded.xeddsa_signature.size,
                                  "only NodeInfo and position may be signed among infrastructure unicasts");
    }
}

void test_B8_licensed_broadcast_and_unicast_are_signed(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);
    owner.is_licensed = true;
    channels.ensureLicensedOperation();

    meshtastic_MeshPacket broadcast =
        makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&broadcast));
    TEST_ASSERT_EQUAL(XEDDSA_SIGNATURE_SIZE, broadcast.decoded.xeddsa_signature.size);
    TEST_ASSERT_TRUE(broadcast.xeddsa_signed);

    meshtastic_MeshPacket direct = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&direct));
    TEST_ASSERT_EQUAL(XEDDSA_SIGNATURE_SIZE, direct.decoded.xeddsa_signature.size);
    TEST_ASSERT_TRUE(direct.xeddsa_signed);
}

void test_B9_licensed_unicast_never_uses_pki_encryption(void)
{
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    memcpy(config.security.private_key.bytes, localPriv, sizeof(localPriv));
    config.security.private_key.size = sizeof(localPriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);
    mockNodeDB->addNode(REMOTE_NODE);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub);
    crypto->setDHPrivateKey(localPriv);

    owner.is_licensed = true;
    channels.ensureLicensedOperation();
    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);

    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_NONE, perhapsEncode(&p));
    TEST_ASSERT_FALSE(p.pki_encrypted);
    meshtastic_Data plaintext = meshtastic_Data_init_zero;
    TEST_ASSERT_TRUE(pb_decode_from_bytes(p.encrypted.bytes, p.encrypted.size, &meshtastic_Data_msg, &plaintext));
    TEST_ASSERT_EQUAL(XEDDSA_SIGNATURE_SIZE, plaintext.xeddsa_signature.size);
}

void test_B10_licensed_oversized_unicast_remains_unsigned(void)
{
    owner.is_licensed = true;
    channels.ensureLicensedOperation();
    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, OVERSIZED_PAYLOAD);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_EQUAL(0, p.decoded.xeddsa_signature.size);
}

void test_B11_normal_unicast_still_uses_pki(void)
{
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub);
    memcpy(config.security.private_key.bytes, localPriv, sizeof(localPriv));
    config.security.private_key.size = sizeof(localPriv);
    crypto->setDHPrivateKey(localPriv);

    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_NONE, perhapsEncode(&p));
    TEST_ASSERT_TRUE(p.pki_encrypted);

    myNodeInfo.my_node_num = REMOTE_NODE;
    crypto->setDHPrivateKey(remotePriv);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, perhapsDecode(&p));
    TEST_ASSERT_TRUE(p.pki_encrypted);
    TEST_ASSERT_EQUAL(0, p.decoded.xeddsa_signature.size);
}

void test_B12_licensed_receiver_does_not_decrypt_pki(void)
{
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub);
    memcpy(config.security.private_key.bytes, localPriv, sizeof(localPriv));
    config.security.private_key.size = sizeof(localPriv);
    crypto->setDHPrivateKey(localPriv);

    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_NONE, perhapsEncode(&p));
    TEST_ASSERT_TRUE(p.pki_encrypted);

    owner.is_licensed = true;
    channels.ensureLicensedOperation();
    myNodeInfo.my_node_num = REMOTE_NODE;
    crypto->setDHPrivateKey(remotePriv);
    TEST_ASSERT_EQUAL(DECODE_FAILURE, perhapsDecode(&p));
}

void test_B13_licensed_port_and_destination_signing_matrix(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);
    owner.is_licensed = true;
    channels.ensureLicensedOperation();

    const meshtastic_PortNum ports[] = {
        meshtastic_PortNum_TEXT_MESSAGE_APP, meshtastic_PortNum_POSITION_APP, meshtastic_PortNum_TELEMETRY_APP,
        meshtastic_PortNum_ROUTING_APP,      meshtastic_PortNum_NODEINFO_APP,
    };
    const NodeNum destinations[] = {NODENUM_BROADCAST, REMOTE_NODE};
    for (const auto port : ports) {
        for (const auto destination : destinations) {
            meshtastic_MeshPacket packet = makeDecoded(LOCAL_NODE, destination, port, SMALL_PAYLOAD);
            TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&packet));
            // A ham ack is not signed: it carries an ack proof instead (B24). A routing broadcast is
            // signed like any other broadcast.
            const bool hamAck = port == meshtastic_PortNum_ROUTING_APP && destination != NODENUM_BROADCAST;
            TEST_ASSERT_EQUAL_MESSAGE(hamAck ? 0 : XEDDSA_SIGNATURE_SIZE, packet.decoded.xeddsa_signature.size,
                                      hamAck ? "a ham ack must not be signed" : "ham must sign this packet");
            TEST_ASSERT_EQUAL(!hamAck, packet.xeddsa_signed);
            TEST_ASSERT_FALSE(packet.pki_encrypted);
        }
    }
}

// B14: PKI needs only the two keys, so a DM can arrive over a channel we do not carry. Its ack is a
// ROUTING packet, which is PKC-excluded, so it would be channel-encoded and die with NO_CHANNEL -
// and the sender would then retransmit to exhaustion for a message that WAS delivered. Fall back to
// PKC for exactly that case.
void test_B14_ack_with_no_usable_channel_falls_back_to_pkc(void)
{
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub);
    memcpy(config.security.private_key.bytes, localPriv, sizeof(localPriv));
    config.security.private_key.size = sizeof(localPriv);
    crypto->setDHPrivateKey(localPriv);

    // A secondary channel index that does not resolve - otherwise the test proves nothing.
    const ChannelIndex deadChannel = 1;
    TEST_ASSERT_LESS_THAN_MESSAGE(0, channels.getHash(deadChannel), "test needs an unusable channel index");

    meshtastic_MeshPacket ack = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_ROUTING_APP, SMALL_PAYLOAD);
    ack.decoded.request_id = 0xFEED5150;
    ack.channel = deadChannel;

    TEST_ASSERT_EQUAL_MESSAGE(meshtastic_Routing_Error_NONE, perhapsEncode(&ack),
                              "ack on an unusable channel must not fail to send");
    TEST_ASSERT_TRUE_MESSAGE(ack.pki_encrypted, "it must have gone out over PKC");
}

// The fallback must not paper over a genuinely unsendable ack: with no key for the destination there
// is nothing to encrypt to, and NO_CHANNEL is still the honest answer.
void test_B15_ack_with_no_channel_and_no_key_still_fails(void)
{
    uint8_t localPub[32], localPriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);
    memcpy(config.security.private_key.bytes, localPriv, sizeof(localPriv));
    config.security.private_key.size = sizeof(localPriv);
    crypto->setDHPrivateKey(localPriv);
    // REMOTE_NODE deliberately absent from the DB, so we hold no key for it.

    const ChannelIndex deadChannel = 1;
    TEST_ASSERT_LESS_THAN(0, channels.getHash(deadChannel));

    meshtastic_MeshPacket ack = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_ROUTING_APP, SMALL_PAYLOAD);
    ack.decoded.request_id = 0xFEED5150;
    ack.channel = deadChannel;

    TEST_ASSERT_EQUAL_MESSAGE(meshtastic_Routing_Error_NO_CHANNEL, perhapsEncode(&ack),
                              "without a destination key the ack is genuinely unsendable");
}

// The fallback is scoped to acks: a non-ROUTING unicast on an unusable channel still fails, so this
// does not quietly turn every channel-less packet into a PKC packet.
void test_B16_non_ack_on_unusable_channel_still_fails(void)
{
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub);
    memcpy(config.security.private_key.bytes, localPriv, sizeof(localPriv));
    config.security.private_key.size = sizeof(localPriv);
    crypto->setDHPrivateKey(localPriv);

    const ChannelIndex deadChannel = 1;
    TEST_ASSERT_LESS_THAN(0, channels.getHash(deadChannel));

    // TRACEROUTE is PKC-excluded like ROUTING, but carries no request_id and is not an ack.
    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TRACEROUTE_APP, SMALL_PAYLOAD);
    p.channel = deadChannel;

    TEST_ASSERT_EQUAL_MESSAGE(meshtastic_Routing_Error_NO_CHANNEL, perhapsEncode(&p), "the PKC fallback must apply to acks only");
}

// A ROUTING packet on a channel that DOES resolve keeps taking the channel path, so relays retain
// the readable acks they use for next-hop learning and retransmission cancel.
void test_B17_ack_on_a_usable_channel_stays_on_the_channel(void)
{
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub);
    memcpy(config.security.private_key.bytes, localPriv, sizeof(localPriv));
    config.security.private_key.size = sizeof(localPriv);
    crypto->setDHPrivateKey(localPriv);

    meshtastic_MeshPacket ack = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_ROUTING_APP, SMALL_PAYLOAD);
    ack.decoded.request_id = 0xFEED5150;
    ack.channel = 0; // the primary, which initDefaults() made usable

    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_NONE, perhapsEncode(&ack));
    TEST_ASSERT_FALSE_MESSAGE(ack.pki_encrypted, "a sendable ack must stay readable to relays");
}

// B18: Compatible never signs. It is the default, and a signature costs 66 bytes of airtime on
// every broadcast - the overhead a crowded mesh cannot afford - for receivers that by default do
// not require one. A signature here means Compatible started paying that cost again.
void test_B18_compatible_does_not_sign(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
    TEST_ASSERT_EQUAL_MESSAGE(0, p.decoded.xeddsa_signature.size, "Compatible must not sign");
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

// B19: an AES-CCM channel is never signed, under any policy: its 12-byte tag already authenticates
// the packet, so a signature would only spend 66 bytes. A18 is the receive-side half: Strict
// accepts these unsigned packets.
void test_B19_aead_channel_broadcast_not_signed(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);
    useAeadPrimaryChannel();

    const meshtastic_Config_SecurityConfig_PacketSignaturePolicy signingPolicies[] = {
        meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_BALANCED,
        meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT,
    };
    for (const auto policy : signingPolicies) {
        setPolicy(policy);
        meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
        TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&p));
        TEST_ASSERT_EQUAL_MESSAGE(0, p.decoded.xeddsa_signature.size, "an AES-CCM channel must not be signed");
    }
}

// B21: a unicast NodeInfo - a request or a reply - carries the key the peer will use for PKI, so
// Balanced and Strict sign it like a broadcast. That lets a Strict node learn a new peer's key from
// a reply, which it would otherwise drop, and lets first contact verify the key. Compatible still
// signs nothing (B18). If the Strict assertion fails, Strict nodes can no longer exchange keys on
// request; if the Compatible one fails, Compatible pays for signatures again.
void test_B21_unicast_nodeinfo_signing_follows_policy(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);

    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    meshtastic_MeshPacket strictReply = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_NODEINFO_APP, SMALL_PAYLOAD);
    strictReply.decoded.request_id = 0x5EED0001;
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&strictReply));
    TEST_ASSERT_EQUAL_MESSAGE(XEDDSA_SIGNATURE_SIZE, strictReply.decoded.xeddsa_signature.size,
                              "Strict must sign a NodeInfo reply");
    TEST_ASSERT_TRUE(strictReply.xeddsa_signed);

    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    meshtastic_MeshPacket compatibleReply = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_NODEINFO_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&compatibleReply));
    TEST_ASSERT_EQUAL_MESSAGE(0, compatibleReply.decoded.xeddsa_signature.size, "Compatible must not sign a NodeInfo reply");
}

// B23: a unicast position - a "request position" or the reply to one - is PKI-excluded, so a
// signature is its only authentication. Balanced and Strict sign it, and a Strict receiver accepts
// it; Compatible signs nothing. If the Strict half fails, position requests to or from a Strict node
// stop working; if the Compatible half fails, Compatible pays for signatures again.
void test_B23_unicast_position_signing_follows_policy(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);

    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    meshtastic_MeshPacket strictReply = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    strictReply.decoded.request_id = 0x5EED0003;
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&strictReply));
    TEST_ASSERT_EQUAL_MESSAGE(XEDDSA_SIGNATURE_SIZE, strictReply.decoded.xeddsa_signature.size,
                              "Strict must sign a position reply");
    TEST_ASSERT_TRUE(strictReply.xeddsa_signed);

    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    meshtastic_MeshPacket compatibleReply = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&compatibleReply));
    TEST_ASSERT_EQUAL_MESSAGE(0, compatibleReply.decoded.xeddsa_signature.size, "Compatible must not sign a position reply");
}

// B22: a traceroute is never signed, under any policy and in ham mode, where every other unicast is.
// Each relay rewrites the route, so a signature would be invalid from the second hop on - and a bad
// signature drops the packet in every mode, which would cut every traceroute off after one hop.
void test_B22_traceroute_never_signed(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);

    meshtastic_MeshPacket broadcast =
        makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TRACEROUTE_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&broadcast));
    TEST_ASSERT_EQUAL_MESSAGE(0, broadcast.decoded.xeddsa_signature.size, "a traceroute broadcast must not be signed");

    owner.is_licensed = true;
    channels.ensureLicensedOperation();
    meshtastic_MeshPacket hamUnicast = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TRACEROUTE_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&hamUnicast));
    TEST_ASSERT_EQUAL_MESSAGE(0, hamUnicast.decoded.xeddsa_signature.size, "a ham traceroute must not be signed");
}

// B24: ham mode authenticates an ack the way regular mode does, with the ack proof, not a signature.
// Pins both halves: the ack goes out unsigned (a 66-byte signature would cost more than the ~10-byte
// proof, and a Strict peer that lacks our key would drop a signature it cannot check, retransmitting
// to exhaustion), and the proof is still attached, because it needs only the two keys, not PKI.
// Guards against ham mode drifting back to signing acks, or losing its delivery receipt.
void test_B24_licensed_ack_carries_proof_not_signature(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub);
    memcpy(config.security.private_key.bytes, localPriv, sizeof(localPriv));
    config.security.private_key.size = sizeof(localPriv);
    crypto->setDHPrivateKey(localPriv);
    owner.is_licensed = true;
    channels.ensureLicensedOperation();

    meshtastic_MeshPacket ack = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_ROUTING_APP, 0);
    ack.decoded.request_id = 0xB2400024;
    meshtastic_Routing routing = meshtastic_Routing_init_zero;
    routing.which_variant = meshtastic_Routing_error_reason_tag;
    routing.error_reason = meshtastic_Routing_Error_NONE;
    ack.decoded.payload.size =
        pb_encode_to_bytes(ack.decoded.payload.bytes, sizeof(ack.decoded.payload.bytes), &meshtastic_Routing_msg, &routing);
    TEST_ASSERT_GREATER_THAN(0, ack.decoded.payload.size);
    ackProofAttach(&ack);

    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&ack));
    TEST_ASSERT_EQUAL_MESSAGE(0, ack.decoded.xeddsa_signature.size, "a ham ack must not be signed");
    TEST_ASSERT_FALSE(ack.pki_encrypted);

    // The peer verifies the proof under our key, as ReliableRouter does when the ack arrives.
    myNodeInfo.my_node_num = REMOTE_NODE;
    crypto->setDHPrivateKey(remotePriv);
    TEST_ASSERT_EQUAL_MESSAGE((int)AckProofResult::VALID, (int)ackProofVerifyWithKey(&ack, ack.decoded.request_id, localPub),
                              "a ham ack must carry a valid ack proof");
}

// B20: ham mode follows the policy like any other node. B8 pins that a licensed node signs
// broadcasts and unicasts under Balanced; under Compatible it signs neither.
void test_B20_licensed_compatible_does_not_sign(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, pub);
    owner.is_licensed = true;
    channels.ensureLicensedOperation();

    meshtastic_MeshPacket broadcast =
        makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&broadcast));
    TEST_ASSERT_EQUAL(0, broadcast.decoded.xeddsa_signature.size);

    meshtastic_MeshPacket direct = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    TEST_ASSERT_EQUAL(DECODE_SUCCESS, roundTrip(&direct));
    TEST_ASSERT_EQUAL(0, direct.decoded.xeddsa_signature.size);
}

// ===========================================================================
// Group C - routing pipeline and NodeInfo authentication ordering
// ===========================================================================

class NodeInfoTestShim : public NodeInfoModule
{
  public:
    using MeshModule::currentRequest; // allocReply() only suppresses while a request is in flight
    using NodeInfoModule::allocReply;
    using NodeInfoModule::handleReceivedProtobuf;
};

static meshtastic_MeshPacket makeNodeInfoPacket(bool signed_)
{
    meshtastic_MeshPacket mp = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_NODEINFO_APP, SMALL_PAYLOAD);
    mp.xeddsa_signed = signed_;
    return mp;
}

void test_N1_unsigned_nodeinfo_from_signer_dropped(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);

    NodeInfoTestShim shim;
    meshtastic_MeshPacket mp = makeNodeInfoPacket(false);
    meshtastic_User user = meshtastic_User_init_zero;
    user.is_licensed = owner.is_licensed;

    TEST_ASSERT_TRUE_MESSAGE(shim.handleReceivedProtobuf(mp, &user), "unsigned NodeInfo from signer must be dropped");
}

void test_N2_signed_nodeinfo_from_signer_not_dropped(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);

    NodeInfoTestShim shim;
    meshtastic_MeshPacket mp = makeNodeInfoPacket(true);
    meshtastic_User user = meshtastic_User_init_zero;
    user.is_licensed = owner.is_licensed;

    TEST_ASSERT_FALSE(shim.handleReceivedProtobuf(mp, &user));
}

void test_N3_unsigned_nodeinfo_from_nonsigner_not_dropped(void)
{
    mockNodeDB->addNode(REMOTE_NODE);

    NodeInfoTestShim shim;
    meshtastic_MeshPacket mp = makeNodeInfoPacket(false);
    meshtastic_User user = meshtastic_User_init_zero;
    user.is_licensed = owner.is_licensed;

    TEST_ASSERT_FALSE(shim.handleReceivedProtobuf(mp, &user));
}

// N12-N13: N1's refusal of an unsigned NodeInfo broadcast from a known signer applies under
// Balanced and Strict only. Compatible accepts it, because firmware before 2.8 strips signatures
// when relaying; refusing there would freeze every signer's name behind an older relay.
void test_N12_compatible_unsigned_nodeinfo_from_signer_not_dropped(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);
    mockNodeDB->setLongName(REMOTE_NODE, "Genuine");

    NodeInfoTestShim shim;
    meshtastic_MeshPacket mp = makeNodeInfoPacket(false);
    meshtastic_User user = meshtastic_User_init_zero;
    user.is_licensed = owner.is_licensed;
    strcpy(user.long_name, "Renamed");

    TEST_ASSERT_FALSE_MESSAGE(shim.handleReceivedProtobuf(mp, &user), "Compatible must accept unsigned NodeInfo");
    TEST_ASSERT_EQUAL_STRING_MESSAGE("Renamed", mockNodeDB->longName(REMOTE_NODE), "Compatible must apply the update");
}

// N13: an AES-CCM channel overrides the policy: its packets are never signed and its tag
// authenticates them, so even under Balanced an unsigned NodeInfo heard there updates a signer.
// If this fails, a node's name freezes as soon as it talks only on a CCM channel.
void test_N13_unsigned_nodeinfo_from_signer_on_aead_channel_not_dropped(void)
{
    useAeadPrimaryChannel();
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);
    mockNodeDB->setLongName(REMOTE_NODE, "Genuine");

    NodeInfoTestShim shim;
    meshtastic_MeshPacket mp = makeNodeInfoPacket(false); // heard on channel index 0, now AES-CCM
    meshtastic_User user = meshtastic_User_init_zero;
    user.is_licensed = owner.is_licensed;
    strcpy(user.long_name, "Renamed");

    TEST_ASSERT_FALSE_MESSAGE(shim.handleReceivedProtobuf(mp, &user), "a CCM-authenticated NodeInfo must be accepted");
    TEST_ASSERT_EQUAL_STRING_MESSAGE("Renamed", mockNodeDB->longName(REMOTE_NODE), "a CCM-authenticated update must land");
}

static void preparePipelineSigner(NodeNum sender)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(sender);
    mockNodeDB->setPublicKey(sender, pub);
}

// A real NodeInfoModule, so the NodeInfo our router sends on a PKI_UNKNOWN_PUBKEY answer goes through the pipeline and
// out of the radio. Not an object scoped to the test: a failed assertion leaves the test by longjmp without running its
// destructor, and a module is a thread the controller would keep a dangling pointer to. tearDown() removes it either way.
static void useNodeInfoModule()
{
    savedNodeInfoModule = nodeInfoModule;
    pipelineNodeInfo = new NodeInfoModule();
    nodeInfoModule = pipelineNodeInfo;
}

static void removeNodeInfoModule()
{
    delete pipelineNodeInfo;
    pipelineNodeInfo = nullptr;
    nodeInfoModule = savedNodeInfoModule;
}

// A routing answer (its own id answerId) about our packet requestId, channel-encoded as it arrives off the air.
static meshtastic_MeshPacket makeRoutingAnswer(NodeNum from, PacketId answerId, PacketId requestId,
                                               meshtastic_Routing_Error error)
{
    meshtastic_MeshPacket answer = makeDecoded(from, LOCAL_NODE, meshtastic_PortNum_ROUTING_APP, 0);
    answer.id = answerId;
    answer.hop_start = answer.hop_limit = 3; // straight from the answering node; a missing hop_start is dropped as pre-2.3
    answer.decoded.request_id = requestId;
    answer.decoded.request_id = requestId;
    meshtastic_Routing routing = meshtastic_Routing_init_zero;
    routing.which_variant = meshtastic_Routing_error_reason_tag;
    routing.error_reason = error;
    answer.decoded.payload.size =
        pb_encode_to_bytes(answer.decoded.payload.bytes, sizeof(answer.decoded.payload.bytes), &meshtastic_Routing_msg, &routing);
    return channelEncode(answer);
}

// Drains the phone queue and hands back the packet with that id, if it arrived.
static meshtastic_MeshPacket *takeFromPhone(PacketId id)
{
    meshtastic_MeshPacket *found = nullptr;
    while (meshtastic_MeshPacket *queued = pipelineService->getForPhone()) {
        if (!found && queued->id == id)
            found = queued;
        else
            packetPool.release(queued);
    }
    return found;
}

static void runPipelineIngress(const meshtastic_MeshPacket &p)
{
    meshtastic_MeshPacket *copy = packetPool.allocCopy(p);
    TEST_ASSERT_NOT_NULL(copy);
    pipelineRouter->enqueueReceivedMessage(copy);
    pipelineRouter->runOnce();
}

static void assertNoRejectedPipelineEffects(NodeNum sender, uint32_t lastHeardBefore)
{
    TEST_ASSERT_EQUAL(0, pipelineRadio->sendCalls);
    TEST_ASSERT_EQUAL(0, pipelineRadio->cancelCalls);
    TEST_ASSERT_EQUAL(0, pipelineRadio->findCalls);
    TEST_ASSERT_EQUAL(0, pipelineRadio->removeCalls);
    TEST_ASSERT_EQUAL(0, pipelineRouting->ackCalls);
    TEST_ASSERT_EQUAL(0, pipelineRouter->rxDupe);
    TEST_ASSERT_EQUAL(0, pipelineRouter->txRelayCanceled);
    TEST_ASSERT_EQUAL(0, pipelineModule->calls);
    TEST_ASSERT_EQUAL(0, pipelineMqtt->queueSize());
    TEST_ASSERT_NULL(pipelineService->getForPhone());
    const meshtastic_NodeInfoLite *node = mockNodeDB->getMeshNode(sender);
    TEST_ASSERT_NOT_NULL(node);
    TEST_ASSERT_EQUAL_UINT32(lastHeardBefore, node->last_heard);
}

void test_C1_invalid_first_copy_does_not_poison_valid_same_id(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    preparePipelineSigner(REMOTE_NODE);
    const PacketId id = 0xC1000001;
    const uint32_t lastHeard = mockNodeDB->getMeshNode(REMOTE_NODE)->last_heard;

    meshtastic_MeshPacket invalid = makeSignedWirePacket(REMOTE_NODE, NODENUM_BROADCAST, id, 1, 2, 0, 0x31, false);
    moduleConfig.mqtt.enabled = true;
    runPipelineIngress(invalid);
    assertNoRejectedPipelineEffects(REMOTE_NODE, lastHeard);
    TEST_ASSERT_FALSE(pipelineRouter->historyContains(&invalid));

    meshtastic_MeshPacket valid = makeSignedWirePacket(REMOTE_NODE, NODENUM_BROADCAST, id);
    TEST_ASSERT_EQUAL(static_cast<int>(RoutingAuthVerdict::ACCEPT), static_cast<int>(passesRoutingAuthGate(&valid)));
    TEST_ASSERT_EQUAL_MESSAGE(meshtastic_MeshPacket_encrypted_tag, valid.which_payload_variant,
                              "routing auth gate must preserve encrypted relay/MQTT bytes");
    TEST_ASSERT_FALSE_MESSAGE(pipelineRouter->filter(&valid), "valid same-ID packet was poisoned by rejected first copy");
    TEST_ASSERT_TRUE(pipelineRouter->historyContains(&valid));
}

void test_C2_invalid_ordinary_duplicate_has_no_cancel_or_delivery_effects(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    preparePipelineSigner(REMOTE_NODE);
    const PacketId id = 0xC2000002;
    meshtastic_MeshPacket prior = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    prior.id = id;
    prior.hop_limit = 1;
    prior.hop_start = 2;
    prior.transport_mechanism = meshtastic_MeshPacket_TransportMechanism_TRANSPORT_LORA;
    pipelineRouter->remember(&prior);
    const uint32_t lastHeard = mockNodeDB->getMeshNode(REMOTE_NODE)->last_heard;

    meshtastic_MeshPacket invalid = makeSignedWirePacket(REMOTE_NODE, NODENUM_BROADCAST, id, 1, 2, 0, 0x32, false);
    runPipelineIngress(invalid);
    assertNoRejectedPipelineEffects(REMOTE_NODE, lastHeard);
    TEST_ASSERT_TRUE(pipelineRouter->historyContains(&prior));
}

void test_C3_invalid_repeated_packet_cannot_ack_or_change_retry_state(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    preparePipelineSigner(LOCAL_NODE);
    const PacketId id = 0xC3000003;
    meshtastic_MeshPacket prior = makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    prior.id = id;
    prior.hop_limit = 2;
    prior.hop_start = 2;
    prior.transport_mechanism = meshtastic_MeshPacket_TransportMechanism_TRANSPORT_LORA;
    pipelineRouter->remember(&prior);
    // "Far future, so no retransmission is due." Must be a representable future time, not
    // UINT32_MAX: doRetransmissions() compares with an unsigned half-range test, under which
    // UINT32_MAX is ~1ms in the *past* and would fire a retransmit and rewrite nextTxMsec.
    const uint32_t notDueTxMsec = Time::getMillis() + 3600000UL;
    pipelineRouter->addPending(prior, notDueTxMsec);
    const uint32_t lastHeard = mockNodeDB->getMeshNode(LOCAL_NODE)->last_heard;

    meshtastic_MeshPacket invalid = makeSignedWirePacket(LOCAL_NODE, NODENUM_BROADCAST, id, 2, 2, 0, 0x34, false);
    runPipelineIngress(invalid);
    assertNoRejectedPipelineEffects(LOCAL_NODE, lastHeard);
    TEST_ASSERT_EQUAL(1, pipelineRouter->pendingCount());
    TEST_ASSERT_EQUAL_UINT32(notDueTxMsec, pipelineRouter->pendingNextTx(LOCAL_NODE, id));
}

void test_C4_invalid_fallback_packet_cannot_relay(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    preparePipelineSigner(REMOTE_NODE);
    const PacketId id = 0xC4000004;
    const uint8_t ourRelay = mockNodeDB->getLastByteOfNodeNum(LOCAL_NODE);
    meshtastic_MeshPacket prior = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    prior.id = id;
    prior.next_hop = 0x22;
    prior.relay_node = ourRelay;
    prior.hop_limit = 1;
    prior.hop_start = 2;
    pipelineRouter->remember(&prior);
    meshtastic_MeshPacket relayed = prior;
    relayed.relay_node = 0x35;
    pipelineRouter->remember(&relayed);
    pipelineRouter->forgetRelayer(ourRelay, id, REMOTE_NODE);
    const uint32_t lastHeard = mockNodeDB->getMeshNode(REMOTE_NODE)->last_heard;

    meshtastic_MeshPacket invalid = makeSignedWirePacket(REMOTE_NODE, LOCAL_NODE, id, 1, 2, 0, 0x35, false);
    runPipelineIngress(invalid);
    assertNoRejectedPipelineEffects(REMOTE_NODE, lastHeard);
}

void test_C5_invalid_upgrade_cannot_remove_pending_valid_send(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    preparePipelineSigner(REMOTE_NODE);
    const PacketId id = 0xC5000005;
    meshtastic_MeshPacket prior = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    prior.id = id;
    prior.hop_limit = 1;
    prior.hop_start = 2;
    pipelineRouter->remember(&prior);
    const uint32_t lastHeard = mockNodeDB->getMeshNode(REMOTE_NODE)->last_heard;

    meshtastic_MeshPacket directInvalid = makeSignedWirePacket(REMOTE_NODE, NODENUM_BROADCAST, id, 2, 2, 0, 0x36, false);
    TEST_ASSERT_TRUE(pipelineRouter->handleUpgrade(&directInvalid));
    TEST_ASSERT_EQUAL(0, pipelineRadio->removeCalls);

    meshtastic_MeshPacket invalid = makeSignedWirePacket(REMOTE_NODE, NODENUM_BROADCAST, id, 2, 2, 0, 0x36, false);
    runPipelineIngress(invalid);
    assertNoRejectedPipelineEffects(REMOTE_NODE, lastHeard);

    // The rejected upgrade did not raise the history watermark or remove the queued valid copy;
    // a later authenticated replacement still performs the intended upgrade.
    meshtastic_MeshPacket valid = makeSignedWirePacket(REMOTE_NODE, NODENUM_BROADCAST, id, 2, 2, 0, 0x36, true);
    TEST_ASSERT_EQUAL(static_cast<int>(RoutingAuthVerdict::ACCEPT), static_cast<int>(passesRoutingAuthGate(&valid)));
    TEST_ASSERT_TRUE(pipelineRouter->filter(&valid));
    TEST_ASSERT_EQUAL(1, pipelineRadio->removeCalls);
}

void test_C6_opaque_unknown_channel_is_relay_only(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    meshtastic_MeshPacket opaque = meshtastic_MeshPacket_init_zero;
    opaque.from = REMOTE_NODE;
    opaque.to = NODENUM_BROADCAST;
    opaque.id = 0xC6000006;
    opaque.channel = 0xFE;
    opaque.hop_limit = 1;
    opaque.hop_start = 2;
    opaque.which_payload_variant = meshtastic_MeshPacket_encrypted_tag;
    opaque.encrypted.size = 16;
    memset(opaque.encrypted.bytes, 0xA5, opaque.encrypted.size);

    TEST_ASSERT_EQUAL(static_cast<int>(RoutingAuthVerdict::OPAQUE_RELAY_ONLY), static_cast<int>(passesRoutingAuthGate(&opaque)));
    moduleConfig.mqtt.enabled = true;
    runPipelineIngress(opaque);
    TEST_ASSERT_EQUAL_MESSAGE(1, pipelineRadio->sendCalls, "opaque broadcast should take only the safety-controlled relay path");
    TEST_ASSERT_EQUAL(0, pipelineRouting->ackCalls);
    TEST_ASSERT_EQUAL(0, pipelineModule->calls);
    TEST_ASSERT_EQUAL(0, pipelineMqtt->queueSize());
    TEST_ASSERT_NULL(pipelineService->getForPhone());
    TEST_ASSERT_FALSE(pipelineRouter->historyContains(&opaque));
    TEST_ASSERT_NULL(mockNodeDB->getMeshNode(REMOTE_NODE));

    pipelineRadio->reset();
    meshtastic_MeshPacket addressed = opaque;
    addressed.to = LOCAL_NODE;
    addressed.id++;
    runPipelineIngress(addressed);
    TEST_ASSERT_EQUAL_MESSAGE(0, pipelineRadio->sendCalls, "opaque packet addressed to us must not be relayed");
    TEST_ASSERT_EQUAL(0, pipelineRouting->ackCalls);
    TEST_ASSERT_EQUAL(0, pipelineModule->calls);
    TEST_ASSERT_EQUAL(0, pipelineMqtt->queueSize());
    TEST_ASSERT_NULL(pipelineService->getForPhone());
    TEST_ASSERT_FALSE(pipelineRouter->historyContains(&addressed));

    // CORE_PORTNUMS_ONLY carries an opaque frame: the portnum filter cannot apply to a payload the relay
    // cannot read, and the ROUTER role defaults to this mode (#11843).
    pipelineRadio->reset();
    config.device.rebroadcast_mode = meshtastic_Config_DeviceConfig_RebroadcastMode_CORE_PORTNUMS_ONLY;
    meshtastic_MeshPacket core = opaque;
    core.id += 0x10;
    runPipelineIngress(core);
    TEST_ASSERT_EQUAL_MESSAGE(1, pipelineRadio->sendCalls, "CORE_PORTNUMS_ONLY must relay an opaque frame");
    TEST_ASSERT_EQUAL(0, pipelineRouting->ackCalls);
    TEST_ASSERT_EQUAL(0, pipelineModule->calls);
    TEST_ASSERT_EQUAL(0, pipelineMqtt->queueSize());
    TEST_ASSERT_NULL(pipelineService->getForPhone());
    TEST_ASSERT_FALSE(pipelineRouter->historyContains(&core));

    const meshtastic_Config_DeviceConfig_RebroadcastMode blockedModes[] = {
        meshtastic_Config_DeviceConfig_RebroadcastMode_LOCAL_ONLY,
        meshtastic_Config_DeviceConfig_RebroadcastMode_NONE,
    };
    for (const auto mode : blockedModes) {
        pipelineRadio->reset();
        config.device.rebroadcast_mode = mode;
        meshtastic_MeshPacket blocked = opaque;
        blocked.id++;
        blocked.id += static_cast<uint32_t>(mode);
        blocked.transport_mechanism = meshtastic_MeshPacket_TransportMechanism_TRANSPORT_MULTICAST_UDP;
        runPipelineIngress(blocked);
        TEST_ASSERT_EQUAL_MESSAGE(0, pipelineRadio->sendCalls, "restricted rebroadcast mode must suppress opaque relay");
        TEST_ASSERT_EQUAL(0, pipelineRouting->ackCalls);
        TEST_ASSERT_EQUAL(0, pipelineModule->calls);
        TEST_ASSERT_EQUAL(0, pipelineMqtt->queueSize());
        TEST_ASSERT_NULL(pipelineService->getForPhone());
        TEST_ASSERT_FALSE(pipelineRouter->historyContains(&blocked));
    }
}

void test_C7_strict_rejects_unsigned_decoded_simradio_ingress(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    mockNodeDB->addNode(REMOTE_NODE);
    const uint32_t lastHeard = mockNodeDB->getMeshNode(REMOTE_NODE)->last_heard;
    meshtastic_MeshPacket injected = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    injected.transport_mechanism = meshtastic_MeshPacket_TransportMechanism_TRANSPORT_LORA;
    runPipelineIngress(injected);
    assertNoRejectedPipelineEffects(REMOTE_NODE, lastHeard);
    TEST_ASSERT_FALSE(pipelineRouter->historyContains(&injected));
}

void test_C8_trusted_local_decoded_delivery_is_not_filtered(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    meshtastic_MeshPacket *local =
        packetPool.allocCopy(makeDecoded(0, LOCAL_NODE, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD));
    TEST_ASSERT_NOT_NULL(local);
    TEST_ASSERT_EQUAL(ERRNO_SHOULD_RELEASE, pipelineRouter->sendLocal(local, RX_SRC_USER));
    TEST_ASSERT_EQUAL_MESSAGE(1, pipelineModule->calls, "trusted phone-origin packet must reach local modules");
    packetPool.release(local);
}

void test_C9_known_channel_malformed_plaintext_has_no_pipeline_effects(void)
{
    meshtastic_MeshPacket malformed = meshtastic_MeshPacket_init_zero;
    malformed.from = REMOTE_NODE;
    malformed.to = NODENUM_BROADCAST;
    malformed.id = 0xC9000009;
    malformed.which_payload_variant = meshtastic_MeshPacket_encrypted_tag;
    malformed.encrypted.size = 3;
    malformed.encrypted.bytes[0] = 0xFF;
    malformed.encrypted.bytes[1] = 0xFF;
    malformed.encrypted.bytes[2] = 0xFF;
    malformed.channel = channels.setActiveByIndex(0);
    crypto->encryptPacket(malformed.from, malformed.id, malformed.encrypted.size, malformed.encrypted.bytes);

    // Verdict is opaque-relay-eligible now (see test_C17); hop_limit 0 is what keeps this a no-op.
    meshtastic_MeshPacket verdictCopy = malformed;
    TEST_ASSERT_EQUAL(static_cast<int>(RoutingAuthVerdict::OPAQUE_RELAY_ONLY),
                      static_cast<int>(passesRoutingAuthGate(&verdictCopy)));

    mockNodeDB->addNode(REMOTE_NODE);
    const uint32_t lastHeard = mockNodeDB->getMeshNode(REMOTE_NODE)->last_heard;
    runPipelineIngress(malformed);
    assertNoRejectedPipelineEffects(REMOTE_NODE, lastHeard);
    TEST_ASSERT_FALSE(pipelineRouter->historyContains(&malformed));
}

void test_C10_legacy_channel_dm_failure_has_no_pipeline_effects(void)
{
    meshtastic_MeshPacket legacyDm = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    legacyDm = channelEncode(legacyDm);
    mockNodeDB->addNode(REMOTE_NODE);
    const uint32_t lastHeard = mockNodeDB->getMeshNode(REMOTE_NODE)->last_heard;
    moduleConfig.mqtt.enabled = true;
    runPipelineIngress(legacyDm);
    assertNoRejectedPipelineEffects(REMOTE_NODE, lastHeard);
    TEST_ASSERT_FALSE(pipelineRouter->historyContains(&legacyDm));
}

void test_C11_malformed_pki_plaintext_has_no_pipeline_effects(void)
{
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub);

    const uint8_t malformedPlaintext[] = {0xFF, 0xFF, 0xFF};
    meshtastic_NodeInfoLite_public_key_t localKey = {32, {0}};
    memcpy(localKey.bytes, localPub, sizeof(localPub));
    meshtastic_MeshPacket malformed = meshtastic_MeshPacket_init_zero;
    malformed.from = REMOTE_NODE;
    malformed.to = LOCAL_NODE;
    malformed.id = 0xCB00000B;
    malformed.channel = 0;
    malformed.which_payload_variant = meshtastic_MeshPacket_encrypted_tag;
    crypto->setDHPrivateKey(remotePriv);
    TEST_ASSERT_TRUE(crypto->encryptCurve25519(malformed.to, malformed.from, localKey, malformed.id, sizeof(malformedPlaintext),
                                               malformedPlaintext, malformed.encrypted.bytes));
    malformed.encrypted.size = sizeof(malformedPlaintext) + MESHTASTIC_PKC_OVERHEAD;
    crypto->setDHPrivateKey(localPriv);

    const uint32_t lastHeard = mockNodeDB->getMeshNode(REMOTE_NODE)->last_heard;
    moduleConfig.mqtt.enabled = true;
    runPipelineIngress(malformed);
    assertNoRejectedPipelineEffects(REMOTE_NODE, lastHeard);
    TEST_ASSERT_FALSE(pipelineRouter->historyContains(&malformed));
}

void test_C12_exact_authenticated_replay_reuses_verdict_without_collision_bypass(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    preparePipelineSigner(REMOTE_NODE);
    meshtastic_MeshPacket valid = makeSignedWirePacket(REMOTE_NODE, NODENUM_BROADCAST, 0xCC00000C);
    // Full ingress replaces this nonzero wire timestamp with the local arrival time. The exact
    // authentication handoff must be consumed before that mutation, avoiding a second evaluation.
    valid.rx_time = 0x12345678;
    runPipelineIngress(valid);
    TEST_ASSERT_EQUAL_MESSAGE(1, routingAuthEvaluationCount(), "full ingress must consume the primed verdict exactly once");
    runPipelineIngress(valid);
    TEST_ASSERT_EQUAL_MESSAGE(2, routingAuthEvaluationCount(), "consumed verdict must not authenticate a later replay");

    // Broadcast, so isToUs() is false like any colliding-hash foreign broadcast (see test_C17);
    // this still guards that the cache is reevaluated per exact bytes, not reused for a same-ID replay.
    meshtastic_MeshPacket collision = valid;
    collision.encrypted.bytes[0] ^= 0x80;
    TEST_ASSERT_EQUAL(static_cast<int>(RoutingAuthVerdict::OPAQUE_RELAY_ONLY),
                      static_cast<int>(passesRoutingAuthGate(&collision)));
    TEST_ASSERT_EQUAL_MESSAGE(3, routingAuthEvaluationCount(), "same packet ID with different bytes must be reevaluated");
}

// A local reliable send that fails before reaching the radio must not outlive the error as a scheduled retransmission.
void test_C13_failed_initial_reliable_send_does_not_retry(void)
{
    meshtastic_MeshPacket initial = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_ROUTING_APP, SMALL_PAYLOAD);
    initial.id = 0xC13C13C1;
    initial.want_ack = true;
    initial.channel = MAX_NUM_CHANNELS; // Out of range, so encoding returns NO_CHANNEL.

    auto *packet = packetPool.allocCopy(initial);
    TEST_ASSERT_NOT_NULL(packet);

    pipelineRouter->send(packet);
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRouting->ackCalls,
                                     "initial encoding failure must be reported to the originating client");
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRouter->pendingCount(),
                                     "failed initial send must not leave a retransmission pending");

    pipelineRadio->failSend = true;
    meshtastic_MeshPacket interfaceFailure = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_ROUTING_APP, SMALL_PAYLOAD);
    interfaceFailure.id = 0xC13C13C2;
    interfaceFailure.want_ack = true;
    packet = packetPool.allocCopy(interfaceFailure);
    TEST_ASSERT_NOT_NULL(packet);

    pipelineService->sendToMesh(packet, RX_SRC_USER);
    meshtastic_QueueStatus *status = pipelineService->getQueueStatusForPhone();
    TEST_ASSERT_NOT_NULL(status);
    TEST_ASSERT_EQUAL(ERRNO_DISABLED, status->res);
    TEST_ASSERT_EQUAL_UINT32(interfaceFailure.id, status->mesh_packet_id);
    pipelineService->releaseQueueStatusToPool(status);
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRouting->ackCalls,
                                     "interface errors are reported to the client through QueueStatus, not a routing NAK");
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRouter->pendingCount(),
                                     "failed interface enqueue must not leave a retransmission pending");
}

// C14 needs a node that has used its whole hourly duty-cycle allowance. Swaps in a separate AirTime
// rather than poking the global's buckets, which are private now.
//
// Deliberately NOT a scoped guard: Unity's TEST_ABORT() is longjmp, which does not run destructors
// of automatic objects, so a guard would leave `airTime` dangling into an abandoned stack frame on
// any assertion failure - and later cases dereference it (NodeInfoModule::allocReply). tearDown()
// restores the global unconditionally instead. The instance is a function-local static so it
// outlives the longjmp.
//
// Note it also parks channel utilisation at ~6000%, because logAirtime() credits that for every
// report type. C14 gates on utilizationTXPercent() alone; do not reuse this for an
// isTxAllowedChannelUtil() path, which would then pass for the wrong reason.
static void useDutyCycleSaturatedAirTime()
{
    static AirTime saturated;
    c14SavedAirTime = airTime;
    airTime = &saturated;
    saturated.logAirtime(TX_LOG, MS_IN_HOUR); // utilizationTXPercent() sums every bucket -> 100%
}

void test_C14_duty_cycle_limited_reliable_send_remains_pending(void)
{
    config.lora.region = meshtastic_Config_LoRaConfig_RegionCode_EU_868;
    config.lora.override_duty_cycle = false;
    initRegion();
    useDutyCycleSaturatedAirTime();

    meshtastic_MeshPacket initial = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_ROUTING_APP, SMALL_PAYLOAD);
    initial.id = 0xC14C14C1;
    initial.want_ack = true;
    auto *packet = packetPool.allocCopy(initial);
    TEST_ASSERT_NOT_NULL(packet);

    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_DUTY_CYCLE_LIMIT, pipelineRouter->send(packet));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRouting->ackCalls,
                                     "duty-cycle rejection must still notify the originating client");
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRouter->pendingCount(),
                                     "duty-cycle rejection must retain the retry for when airtime is available");

    config.lora.region = meshtastic_Config_LoRaConfig_RegionCode_US;
    initRegion();
}

void test_C15_reliable_unicast_tracks_five_total_attempts(void)
{
    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_ROUTING_APP, SMALL_PAYLOAD);
    p.id = 0x51530001;
    p.want_ack = true;

    TEST_ASSERT_EQUAL(ERRNO_OK, pipelineRouter->send(packetPool.allocCopy(p)));
    TEST_ASSERT_EQUAL_UINT8(5, pipelineRouter->pendingTotalAttempts(LOCAL_NODE, p.id));
}

void test_C16_reliable_broadcast_keeps_three_total_attempts(void)
{
    meshtastic_MeshPacket p = makeDecoded(LOCAL_NODE, NODENUM_BROADCAST, meshtastic_PortNum_ROUTING_APP, SMALL_PAYLOAD);
    p.id = 0x51530002;
    p.want_ack = true;

    TEST_ASSERT_EQUAL(ERRNO_OK, pipelineRouter->send(packetPool.allocCopy(p)));
    TEST_ASSERT_EQUAL_UINT8(3, pipelineRouter->pendingTotalAttempts(LOCAL_NODE, p.id));
}

void test_C17_colliding_channel_hash_foreign_broadcast_is_relay_only(void)
{
    // Foreign channel whose PSK collides with our channel 0's one-byte hash (see test_C9/test_C12
    // for the paired tradeoff): indistinguishable from tampering, so it must relay opaquely.
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_STRICT);
    meshtastic_MeshPacket foreign = meshtastic_MeshPacket_init_zero;
    foreign.from = REMOTE_NODE;
    foreign.to = NODENUM_BROADCAST;
    foreign.id = 0xC1700017;
    foreign.hop_limit = 1;
    foreign.hop_start = 2;
    foreign.which_payload_variant = meshtastic_MeshPacket_encrypted_tag;
    const int16_t hash = channels.setActiveByIndex(0);
    TEST_ASSERT_GREATER_OR_EQUAL_MESSAGE(0, hash, "no usable primary channel");
    foreign.channel = (uint8_t)hash; // collides with our channel 0, but the ciphertext below is not ours
    foreign.encrypted.size = 16;
    memset(foreign.encrypted.bytes, 0xA5, foreign.encrypted.size);

    TEST_ASSERT_EQUAL(static_cast<int>(RoutingAuthVerdict::OPAQUE_RELAY_ONLY), static_cast<int>(passesRoutingAuthGate(&foreign)));

    // Same undecodable frame claiming to be from us must still be dropped: OPAQUE_RELAY_ONLY would
    // reach perhapsGenerateImplicitAckForOwnOverheard, which acts on header bytes alone.
    meshtastic_MeshPacket spoofed = foreign;
    spoofed.from = LOCAL_NODE;
    TEST_ASSERT_EQUAL(static_cast<int>(RoutingAuthVerdict::REJECT), static_cast<int>(passesRoutingAuthGate(&spoofed)));
}

// C18: MeshPacket.ack_proof_status is set only by our own ack verification. A value that arrives
// with a packet must be gone by the time modules and the phone see it - including after the routing
// auth cache restores its authenticated copy, which is how the clear was first lost.
void test_C18_inbound_ack_proof_status_is_cleared_before_modules_and_phone(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    mockNodeDB->addNode(REMOTE_NODE);
    meshtastic_MeshPacket injected = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    injected.transport_mechanism = meshtastic_MeshPacket_TransportMechanism_TRANSPORT_LORA;
    injected.hop_start = 2; // a missing hop_start reads as pre-hop firmware and never reaches modules
    injected.hop_limit = 1;
    injected.ack_proof_status = meshtastic_MeshPacket_AckProofStatus_ACK_PROOF_VALID;
    pipelineModule->lastAckProofStatus = meshtastic_MeshPacket_AckProofStatus_ACK_PROOF_VALID;

    runPipelineIngress(injected);

    TEST_ASSERT_EQUAL(1, pipelineModule->calls);
    TEST_ASSERT_EQUAL(meshtastic_MeshPacket_AckProofStatus_ACK_PROOF_ABSENT, pipelineModule->lastAckProofStatus);
    meshtastic_MeshPacket *toPhone = pipelineService->getForPhone();
    TEST_ASSERT_NOT_NULL(toPhone);
    TEST_ASSERT_EQUAL(meshtastic_MeshPacket_AckProofStatus_ACK_PROOF_ABSENT, toPhone->ack_proof_status);
    packetPool.release(toPhone);
}

// C19: the other half of C18. A proven ack from the node we addressed, for a DM still pending, must
// reach the phone reading ACK_PROOF_VALID - the verdict ReliableRouter reaches while sniffing has to
// survive into the copy MeshService::handleFromRadio() queues, or the client never sees a receipt.
void test_C19_proven_ack_reaches_phone_as_valid(void)
{
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub);

    meshtastic_MeshPacket original = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    original.id = 0xC1900019;
    pipelineRouter->addPending(original, UINT32_MAX);

    meshtastic_MeshPacket ack = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_ROUTING_APP, 0);
    ack.id = 0xC1900020;
    ack.hop_start = 2;
    ack.hop_limit = 1;
    ack.transport_mechanism = meshtastic_MeshPacket_TransportMechanism_TRANSPORT_LORA;
    ack.decoded.request_id = original.id;
    meshtastic_Routing routing = meshtastic_Routing_init_zero;
    routing.which_variant = meshtastic_Routing_error_reason_tag;
    routing.error_reason = meshtastic_Routing_Error_NONE;
    ack.decoded.payload.size =
        pb_encode_to_bytes(ack.decoded.payload.bytes, sizeof(ack.decoded.payload.bytes), &meshtastic_Routing_msg, &routing);
    TEST_ASSERT_GREATER_THAN(0, ack.decoded.payload.size);
    crypto->setDHPrivateKey(remotePriv);
    TEST_ASSERT_TRUE(ackProofAttachWithKey(&ack, localPub));
    crypto->setDHPrivateKey(localPriv);

    runPipelineIngress(ack);

    meshtastic_MeshPacket *delivered = nullptr;
    while (meshtastic_MeshPacket *queued = pipelineService->getForPhone()) {
        if (!delivered && queued->id == ack.id)
            delivered = queued;
        else
            packetPool.release(queued);
    }
    TEST_ASSERT_NOT_NULL_MESSAGE(delivered, "the ack must reach the phone");
    TEST_ASSERT_EQUAL(meshtastic_MeshPacket_AckProofStatus_ACK_PROOF_VALID, delivered->ack_proof_status);
    packetPool.release(delivered);
}

// C20: a PKI DM between two other nodes is opaque to us, so it takes the relay-only path. It must still go
// up to MQTT on the PKI topic, or a DM (and the ACK that answers it) never crosses a broker. The copy heard
// from each relay is published only once.
void test_C20_opaque_pki_dm_is_uplinked_to_mqtt_once(void)
{
    moduleConfig.mqtt.enabled = true;
    moduleConfig.mqtt.encryption_enabled = true;
    strcpy(moduleConfig.mqtt.root, "msh");
    channels.getByIndex(0).settings.uplink_enabled = true;

    meshtastic_MeshPacket dm = meshtastic_MeshPacket_init_zero;
    dm.from = REMOTE_NODE;
    dm.to = REMOTE_NODE + 1;
    dm.id = 0xC2000020;
    dm.channel = 0; // PKI packets carry no channel hash
    dm.hop_limit = 2;
    dm.hop_start = 3;
    dm.which_payload_variant = meshtastic_MeshPacket_encrypted_tag;
    dm.encrypted.size = 40;
    memset(dm.encrypted.bytes, 0x5A, dm.encrypted.size);

    TEST_ASSERT_EQUAL(static_cast<int>(RoutingAuthVerdict::OPAQUE_RELAY_ONLY), static_cast<int>(passesRoutingAuthGate(&dm)));
    runPipelineIngress(dm);
    TEST_ASSERT_EQUAL_MESSAGE(1, pipelineRadio->sendCalls, "the DM is still relayed over LoRa");
    TEST_ASSERT_EQUAL_MESSAGE(1, pipelineMqtt->queueSize(), "the DM must be uplinked to MQTT");
    TEST_ASSERT_EQUAL_STRING("msh/2/e/PKI/!0a0a0a0a", pipelineMqtt->popTopic().c_str());
    TEST_ASSERT_EQUAL(0, pipelineModule->calls);
    TEST_ASSERT_NULL(pipelineService->getForPhone());
    TEST_ASSERT_FALSE(pipelineRouter->historyContains(&dm));

    meshtastic_MeshPacket relayed = dm;
    relayed.hop_limit = 1;
    runPipelineIngress(relayed);
    TEST_ASSERT_EQUAL_MESSAGE(0, pipelineMqtt->queueSize(), "a relay's copy of the same DM must not be uplinked again");

    // A frame on a channel we lack is not PKI-shaped and stays off MQTT.
    meshtastic_MeshPacket foreign = dm;
    foreign.id++;
    foreign.channel = 0xFE;
    runPipelineIngress(foreign);
    TEST_ASSERT_EQUAL(0, pipelineMqtt->queueSize());

    // Without MQTT encryption there is no plaintext to publish, so nothing goes up.
    moduleConfig.mqtt.encryption_enabled = false;
    meshtastic_MeshPacket plain = dm;
    plain.id += 2;
    runPipelineIngress(plain);
    TEST_ASSERT_EQUAL(0, pipelineMqtt->queueSize());
}

// C21: a NodeInfo reply overheard over LoRa, addressed to a third node, from a node we had never heard.
// NodeInfoModule admits the sender while RoutingModule delivers nothing, so the hear must still be
// recorded; otherwise clients read the node as not heard on the current LoRa settings.
void test_C21_overheard_nodeinfo_reply_marks_sender_heard(void)
{
    static constexpr NodeNum THIRD_NODE = 0x0C0C0C0C;
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    mockNodeDB->refreshCommittedLoraSlot();
    TEST_ASSERT_NULL(mockNodeDB->getMeshNode(REMOTE_NODE));
    NodeInfoTestShim nodeInfo;

    meshtastic_User user = meshtastic_User_init_zero;
    snprintf(user.id, sizeof(user.id), "!%08x", REMOTE_NODE);
    strncpy(user.long_name, "Overheard", sizeof(user.long_name) - 1);
    strncpy(user.short_name, "OVR", sizeof(user.short_name) - 1);
    meshtastic_MeshPacket reply = makeDecoded(REMOTE_NODE, THIRD_NODE, meshtastic_PortNum_NODEINFO_APP, 0);
    reply.decoded.payload.size =
        pb_encode_to_bytes(reply.decoded.payload.bytes, sizeof(reply.decoded.payload.bytes), &meshtastic_User_msg, &user);
    TEST_ASSERT_GREATER_THAN(0, reply.decoded.payload.size);
    reply.id = 0xC2100001;
    reply.hop_limit = 2;
    reply.hop_start = 3;
    reply.transport_mechanism = meshtastic_MeshPacket_TransportMechanism_TRANSPORT_LORA;
    runPipelineIngress(channelEncode(reply));

    const meshtastic_NodeInfoLite *node = mockNodeDB->getMeshNode(REMOTE_NODE);
    TEST_ASSERT_NOT_NULL_MESSAGE(node, "NodeInfoModule should admit the overheard sender");
    TEST_ASSERT_TRUE_MESSAGE(nodeInfoLiteHasUser(node), "the overheard NodeInfo should land");
    TEST_ASSERT_TRUE_MESSAGE(nodeInfoLiteHeardOnSlot(node, mockNodeDB->committedLoraSlot()),
                             "a sender heard over our radio must read as heard on the current LoRa settings");
}

// C22: a packet the router decodes but then keeps from the modules still records the hear. NeighborInfo with the
// module disabled is skipped in Router::dispatchReceived() before callModules(); if noteRfHear() ran only for packets
// the modules saw, a known node whose only traffic on this slot is such a packet would read as not heard.
void test_C22_skipped_neighborinfo_still_marks_sender_heard(void)
{
    setPolicy(meshtastic_Config_SecurityConfig_PacketSignaturePolicy_PACKET_SIGNATURE_POLICY_COMPATIBLE);
    mockNodeDB->refreshCommittedLoraSlot();
    mockNodeDB->addNode(REMOTE_NODE);
    TEST_ASSERT_FALSE(nodeInfoLiteHasRfHear(mockNodeDB->getMeshNode(REMOTE_NODE)));
    TEST_ASSERT_FALSE_MESSAGE(moduleConfig.has_neighbor_info, "fixture must leave NeighborInfo disabled");

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_NEIGHBORINFO_APP, SMALL_PAYLOAD);
    p.id = 0xC2200001;
    p.hop_limit = 2;
    p.hop_start = 3;
    p.transport_mechanism = meshtastic_MeshPacket_TransportMechanism_TRANSPORT_LORA;
    runPipelineIngress(channelEncode(p));

    TEST_ASSERT_TRUE_MESSAGE(nodeInfoLiteHeardOnSlot(mockNodeDB->getMeshNode(REMOTE_NODE), mockNodeDB->committedLoraSlot()),
                             "a decoded packet heard over our radio marks its sender heard, modules or not");
}

// C29: when the retry itself goes unanswered the send ends as every unanswered send does, with MAX_RETRANSMIT.
// That answer is the router's own, not the addressee's: it must carry the id the client used, not the retry's.
void test_C29_unanswered_retry_fails_the_send_for_the_clients_id(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC2900029;
    dm.want_ack = true;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC2900030, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId retryId = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryId, "the refusal must arm the retry");
    for (int guard = 0; guard < 16 && pipelineRouter->pendingCount(); guard++) {
        pipelineRadio->reset();
        const uint32_t next = pipelineRouter->pendingNextTx(LOCAL_NODE, retryId);
        TEST_ASSERT_NOT_EQUAL_MESSAGE(0, next, "a pending send has a next attempt");
        Time::setTestMillis(next);
        pipelineRouter->runOnce();
    }
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRouter->pendingCount(), "the send ends once its attempts are used up");
    // The router's own answer: to us, for the id the client used, not the retry's. (The routing module in this
    // harness only records the answers it is asked for.)
    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_MAX_RETRANSMIT, pipelineRouting->lastAckNak.error);
    TEST_ASSERT_EQUAL_HEX32(LOCAL_NODE, pipelineRouting->lastAckNak.to);
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(dm.id, pipelineRouting->lastAckNak.idFrom, "the phone waits for the id it used");
}

// C30: on the air the receive filter files a packet in PacketHistory before the router refuses it. A packet we
// refused - did not handle - must not stay filed: the sender's retry of it would be answered as a duplicate, as
// delivered, without being delivered.
void test_C30_refused_packet_does_not_count_as_seen(void)
{
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);
    Time::setTestMillis(1000000);
    meshtastic_Data text = meshtastic_Data_init_zero;
    text.portnum = meshtastic_PortNum_TEXT_MESSAGE_APP;
    text.payload.size = SMALL_PAYLOAD;
    memset(text.payload.bytes, 0x5A, text.payload.size);
    uint8_t plaintext[MAX_LORA_PAYLOAD_LEN + 1] = {};
    const size_t plaintextSize = pb_encode_to_bytes(plaintext, sizeof(plaintext), &meshtastic_Data_msg, &text);
    TEST_ASSERT_GREATER_THAN(0, plaintextSize);
    meshtastic_NodeInfoLite_public_key_t localKey = {32, {0}};
    memcpy(localKey.bytes, localPub, sizeof(localPub));
    meshtastic_MeshPacket dm = meshtastic_MeshPacket_init_zero;
    dm.from = REMOTE_NODE;
    dm.to = LOCAL_NODE;
    dm.id = 0xC3000030;
    dm.channel = 0; // PKI packets carry no channel hash
    dm.want_ack = true;
    dm.hop_start = 3;
    dm.hop_limit = 3;
    dm.which_payload_variant = meshtastic_MeshPacket_encrypted_tag;
    crypto->setDHPrivateKey(remotePriv);
    TEST_ASSERT_TRUE(crypto->encryptCurve25519(dm.to, dm.from, localKey, dm.id, plaintextSize, plaintext, dm.encrypted.bytes));
    dm.encrypted.size = plaintextSize + MESHTASTIC_PKC_OVERHEAD;
    crypto->setDHPrivateKey(localPriv);
    // What the receive filter does with every packet that reaches it, refused or not.
    pipelineRouter->remember(&dm);
    TEST_ASSERT_TRUE_MESSAGE(pipelineRouter->historyContains(&dm), "PacketHistory must keep a packet it was given");
    pipelineRouter->refuseUnknownKey(&dm); // the answer a PKI DM from a key we do not hold gets
    TEST_ASSERT_FALSE_MESSAGE(pipelineRouter->historyContains(&dm), "a refused packet must not count as seen");
    // The sender's retry of it, once its key is known, is a packet like any other: delivered, and acknowledged.
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub);
    runPipelineIngress(dm);
    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_NONE, pipelineRouting->lastAckNak.error);
    meshtastic_MeshPacket *delivered = nullptr;
    while (meshtastic_MeshPacket *queued = pipelineService->getForPhone()) {
        if (!delivered && queued->id == dm.id && queued->which_payload_variant == meshtastic_MeshPacket_decoded_tag)
            delivered = queued;
        else
            packetPool.release(queued);
    }
    TEST_ASSERT_NOT_NULL_MESSAGE(delivered, "the retried DM must reach the phone");
    TEST_ASSERT_EQUAL_UINT8(meshtastic_PortNum_TEXT_MESSAGE_APP, delivered->decoded.portnum);
    packetPool.release(delivered);
}

// C31: our NodeInfo broadcast a moment ago must not hold back the one a refusal asks for. That peer just said it
// holds no key of ours, so it missed the broadcast, or was reset. Held back for a minute as the routine send is, the
// retry would leave before the peer can read our key, and the first DM would fail right after our own announcement.
void test_C31_recent_nodeinfo_broadcast_does_not_hold_back_the_one_a_refusal_asks_for(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    transmitHistory = TransmitHistory::getInstance();                    // fresh: nothing was loaded from disk
    transmitHistory->setLastSentToMesh(meshtastic_PortNum_NODEINFO_APP); // our announcement just went out
    // The routine send is held back for a minute after that...
    TEST_ASSERT_FALSE_MESSAGE(nodeInfoModule->sendOurNodeInfo(REMOTE_NODE, false, 0, true),
                              "fixture: the routine NodeInfo is held back for a minute after our last one");
    // ...but a DM the addressee refuses for want of our key still gets it, and with it the retry.
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC3100031;
    dm.want_ack = true;
    pipelineRadio->reset();
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3100032, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRadio->sendCalls, "the refusal still gets our NodeInfo");
    TEST_ASSERT_EQUAL_HEX32(REMOTE_NODE, pipelineRadio->lastSent.to);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id), "and the retry is armed");
    TEST_ASSERT_NULL(pipelineService->getForPhone());
}

// C23: the authenticity gate answers before ReliableRouter::sniffReceived(), and it drops every undecodable frame
// it addresses to us. That took the PKI_UNKNOWN_PUBKEY answer off the air: sniffReceived() still gives it, but a
// radio-received frame never reached it. A sender whose key we do not hold then retransmitted blind until it gave
// up, and the two nodes never exchanged keys. A missing key is a handshake step, not tampering: that frame, and only
// that one, is answered. A sender whose key we hold but cannot decrypt with stays silent (C11), and so does a frame
// that asked for no ack.
void test_C23_pki_dm_from_unknown_key_is_answered_with_pki_unknown_pubkey(void)
{
    uint8_t localPub[32], localPriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->setDHPrivateKey(localPriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);
    mockNodeDB->addNode(REMOTE_NODE); // heard of, but no key yet

    meshtastic_MeshPacket dm = meshtastic_MeshPacket_init_zero;
    dm.from = REMOTE_NODE;
    dm.to = LOCAL_NODE;
    dm.id = 0xC2300023;
    dm.channel = 0; // PKI packets carry no channel hash
    dm.want_ack = true;
    dm.hop_start = 3;
    dm.hop_limit = 3;
    dm.which_payload_variant = meshtastic_MeshPacket_encrypted_tag;
    dm.encrypted.size = 40;
    memset(dm.encrypted.bytes, 0x5A, dm.encrypted.size);

    meshtastic_MeshPacket verdictCopy = dm;
    TEST_ASSERT_EQUAL(static_cast<int>(RoutingAuthVerdict::NAK_UNKNOWN_PUBKEY),
                      static_cast<int>(passesRoutingAuthGate(&verdictCopy)));

    runPipelineIngress(dm);

    TEST_ASSERT_EQUAL_UINT32(1, pipelineRouting->ackCalls);
    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY, pipelineRouting->lastAckNak.error);
    TEST_ASSERT_EQUAL_HEX32(REMOTE_NODE, pipelineRouting->lastAckNak.to);
    TEST_ASSERT_EQUAL_HEX32(dm.id, pipelineRouting->lastAckNak.idFrom);
    // The frame itself is still rejected: not relayed, delivered or remembered.
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRadio->sendCalls);
    TEST_ASSERT_EQUAL_UINT32(0, pipelineModule->calls);
    TEST_ASSERT_NULL(pipelineService->getForPhone());
    TEST_ASSERT_FALSE(pipelineRouter->historyContains(&dm));

    // No ack requested: nobody is waiting for the answer.
    meshtastic_MeshPacket unacked = dm;
    unacked.id++;
    unacked.want_ack = false;
    runPipelineIngress(unacked);
    TEST_ASSERT_EQUAL_UINT32(1, pipelineRouting->ackCalls);
    TEST_ASSERT_NULL(pipelineService->getForPhone());

    // RoutingModule::handleReceivedProtobuf() used to screen a frame before sniffReceived() could answer it, and a
    // licensed node does not serve a sender it knows to be unlicensed. The answer comes earlier now; the rule came with it.
    owner.is_licensed = true;
    nodeInfoLiteSetBit(mockNodeDB->getMeshNode(REMOTE_NODE), NODEINFO_BITFIELD_HAS_USER_MASK, true);
    meshtastic_MeshPacket refused = dm;
    refused.id += 2;
    TEST_ASSERT_EQUAL(static_cast<int>(RoutingAuthVerdict::REJECT), static_cast<int>(passesRoutingAuthGate(&refused)));
    runPipelineIngress(refused);
    TEST_ASSERT_EQUAL_UINT32(1, pipelineRouting->ackCalls);
}

// C24: the other half of the exchange C23 starts. Once the sender's NodeInfo has put its key in our NodeDB, the
// frame it retransmits decrypts, reaches us and is acked. Without this the answer would only explain a failure.
void test_C24_pki_dm_decrypts_once_the_senders_key_is_known(void)
{
    uint8_t localPub[32], localPriv[32], remotePub[32], remotePriv[32];
    crypto->generateKeyPair(localPub, localPriv);
    crypto->generateKeyPair(remotePub, remotePriv);
    mockNodeDB->addNode(LOCAL_NODE);
    mockNodeDB->setPublicKey(LOCAL_NODE, localPub);

    // A real text message, PKI-encrypted for us with the remote's key: a well-formed frame, only the key is missing here.
    meshtastic_Data text = meshtastic_Data_init_zero;
    text.portnum = meshtastic_PortNum_TEXT_MESSAGE_APP;
    text.payload.size = SMALL_PAYLOAD;
    memset(text.payload.bytes, 0x5A, text.payload.size);
    uint8_t plaintext[MAX_LORA_PAYLOAD_LEN + 1] = {};
    const size_t plaintextSize = pb_encode_to_bytes(plaintext, sizeof(plaintext), &meshtastic_Data_msg, &text);
    TEST_ASSERT_GREATER_THAN(0, plaintextSize);

    meshtastic_NodeInfoLite_public_key_t localKey = {32, {0}};
    memcpy(localKey.bytes, localPub, sizeof(localPub));
    meshtastic_MeshPacket dm = meshtastic_MeshPacket_init_zero;
    dm.from = REMOTE_NODE;
    dm.to = LOCAL_NODE;
    dm.id = 0xC2400024;
    dm.channel = 0; // PKI packets carry no channel hash
    dm.want_ack = true;
    dm.hop_start = 3;
    dm.hop_limit = 3;
    dm.which_payload_variant = meshtastic_MeshPacket_encrypted_tag;
    crypto->setDHPrivateKey(remotePriv);
    TEST_ASSERT_TRUE(crypto->encryptCurve25519(dm.to, dm.from, localKey, dm.id, plaintextSize, plaintext, dm.encrypted.bytes));
    dm.encrypted.size = plaintextSize + MESHTASTIC_PKC_OVERHEAD;
    crypto->setDHPrivateKey(localPriv);

    runPipelineIngress(dm);
    TEST_ASSERT_EQUAL_UINT32(1, pipelineRouting->ackCalls);
    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY, pipelineRouting->lastAckNak.error);
    TEST_ASSERT_NULL(pipelineService->getForPhone());

    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, remotePub); // the NodeInfo the answer makes the sender send

    runPipelineIngress(dm); // its retransmission
    TEST_ASSERT_EQUAL_UINT32(2, pipelineRouting->ackCalls);
    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_NONE, pipelineRouting->lastAckNak.error);
    meshtastic_MeshPacket *delivered = nullptr;
    while (meshtastic_MeshPacket *queued = pipelineService->getForPhone()) {
        if (!delivered && queued->id == dm.id)
            delivered = queued;
        else
            packetPool.release(queued);
    }
    TEST_ASSERT_NOT_NULL_MESSAGE(delivered, "the retransmitted DM must reach the phone");
    TEST_ASSERT_EQUAL(meshtastic_MeshPacket_decoded_tag, delivered->which_payload_variant);
    TEST_ASSERT_TRUE(delivered->pki_encrypted);
    TEST_ASSERT_EQUAL_UINT8(meshtastic_PortNum_TEXT_MESSAGE_APP, delivered->decoded.portnum);
    packetPool.release(delivered);
}

// Drains the phone queue and hands back the request ids of the routing answers that were in it.
static std::vector<PacketId> routingAnswersForPhone()
{
    std::vector<PacketId> ids;
    while (meshtastic_MeshPacket *queued = pipelineService->getForPhone()) {
        if (queued->which_payload_variant == meshtastic_MeshPacket_decoded_tag &&
            queued->decoded.portnum == meshtastic_PortNum_ROUTING_APP)
            ids.push_back(queued->decoded.request_id);
        packetPool.release(queued);
    }
    return ids;
}

// C32: only the refusal that arms a retry gets our NodeInfo ahead of its interval, because only that retry needs the key
// at once. Any other PKI_UNKNOWN_PUBKEY answer gets the routine NodeInfo, held back as usual inside the interval: one
// about a send we do not hold, a repeat of the refusal once the retry is armed, and the refusal of the retry itself.
// Otherwise every such answer would put a NodeInfo on the air, whatever our interval says.
void test_C32_only_the_refusal_that_arms_a_retry_beats_the_nodeinfo_interval(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    transmitHistory = TransmitHistory::getInstance();                    // fresh: nothing was loaded from disk
    transmitHistory->setLastSentToMesh(meshtastic_PortNum_NODEINFO_APP); // our announcement just went out

    // About a send we do not hold: the routine NodeInfo, which the interval holds back.
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3200001, 0xC32000F1, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRadio->sendCalls,
                                     "an answer about no send of ours gets only the routine NodeInfo");
    while (meshtastic_MeshPacket *queued = pipelineService->getForPhone()) // that answer is the phone's to see, as before
        packetPool.release(queued);

    // The refusal of a pending text DM: our NodeInfo goes out at once, and the retry is armed.
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC3200002;
    dm.want_ack = true;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3200003, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId retryId = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryId, "fixture: the refusal arms the retry");
    TEST_ASSERT_EQUAL_UINT32(1, pipelineRadio->sendCalls);

    // A repeat of that refusal, the retry still out: no second NodeInfo inside the interval.
    Time::setTestMillis(1000500);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3200004, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRadio->sendCalls, "a repeat of the refusal gets no second NodeInfo");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(retryId, pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id), "and leaves the retry alone");

    // The retry goes out and is refused in its turn: that answer is final, and gets no NodeInfo either.
    pipelineRadio->reset();
    Time::setTestMillis(pipelineRouter->pendingNextTx(LOCAL_NODE, retryId));
    transmitHistory->setLastSentToMesh(meshtastic_PortNum_NODEINFO_APP); // our NodeInfo went out just before the retry
    pipelineRouter->runOnce();
    TEST_ASSERT_EQUAL_HEX32(retryId, pipelineRadio->lastSent.id);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3200005, retryId, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRadio->sendCalls, "the retry's refusal is final: no NodeInfo for it");
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRouter->pendingCount());
    std::vector<PacketId> seen = routingAnswersForPhone();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, seen.size(), "the retry's refusal is the phone's to see");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(dm.id, seen[0], "the phone waits for the id it used");
}

// C33: when the retry's attempts are used up the router mints MAX_RETRANSMIT itself, for the id the client used, and it
// does so while the retried send's record still stands (doRetransmissions asks for that NAK before it drops the record).
// An answer under that id is held back while such a record stands - which is what keeps repeats of the refusal off the
// phone - so the router's own answer must never be: without more, the phone would never hear that its send failed.
// After it the send is settled: an ACK for the retry that comes that late still reaches the phone for the client's id.
void test_C33_own_max_retransmit_for_a_retried_send_reaches_the_phone(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    pipelineRouting->relayToLocal = true; // answers reach the phone the way they do on a node
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC3300029;
    dm.want_ack = true;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3300030, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId retryId = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryId, "fixture: the refusal arms the retry");
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, routingAnswersForPhone().size(), "fixture: the phone has heard nothing yet");
    for (int guard = 0; guard < 16 && pipelineRouter->pendingCount(); guard++) {
        pipelineRadio->reset();
        const uint32_t next = pipelineRouter->pendingNextTx(LOCAL_NODE, retryId);
        TEST_ASSERT_NOT_EQUAL_MESSAGE(0, next, "a pending send has a next attempt");
        Time::setTestMillis(next);
        pipelineRouter->runOnce();
    }
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRouter->pendingCount(), "the send ends once its attempts are used up");
    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_MAX_RETRANSMIT, pipelineRouting->lastAckNak.error);
    std::vector<PacketId> seen = routingAnswersForPhone();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, seen.size(), "the phone must hear that its send failed");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(dm.id, seen[0], "the phone waits for the id it used");

    // Settled by that answer. An ACK for the retry that comes this late is still the send's answer.
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3300031, retryId, meshtastic_Routing_Error_NONE));
    seen = routingAnswersForPhone();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, seen.size(), "a late ACK for the retry is the phone's to see");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(dm.id, seen[0], "reported for the id the client used, not under the retry's");
}

// C34: the addressee answers every copy of the retry it hears, and only the first of those settles the send. The later
// ones are that send's answer all the same: they reach the phone for the id the client used, not under an id it never
// gave. A refusal of the first attempt that arrives only after that is stale news of a send that is done - the phone,
// told so, would show as failed a message that was delivered.
void test_C34_answers_to_a_settled_retry_are_still_its_own(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC3400026;
    dm.want_ack = true;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3400027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId retryId = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryId, "fixture: the refusal arms the retry");

    // The addressee's first answer to the retry settles the send.
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3400028, retryId, meshtastic_Routing_Error_NONE));
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRouter->pendingCount());
    std::vector<PacketId> seen = routingAnswersForPhone();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, seen.size(), "the phone gets the send's answer");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(dm.id, seen[0], "the phone waits for the id it used");

    // The addressee had answered another copy of the retry as well, heard a moment later.
    Time::setTestMillis(1000400);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3400029, retryId, meshtastic_Routing_Error_NONE));
    seen = routingAnswersForPhone();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, seen.size(), "a second answer to the retry is still the send's answer");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(dm.id, seen[0], "for the id the client used, not under the retry's");

    // A copy of the first attempt had reached the addressee before our NodeInfo did. Its refusal of that copy, on the
    // air all this time, is stale news now: not the phone's to see, and nothing goes out for it.
    Time::setTestMillis(1000900);
    transmitHistory = TransmitHistory::getInstance();
    transmitHistory->setLastSentToMesh(meshtastic_PortNum_NODEINFO_APP); // inside the routine NodeInfo interval
    pipelineRadio->reset();
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC340002A, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, routingAnswersForPhone().size(), "a late refusal of the first attempt is stale news");
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRadio->sendCalls, "and puts nothing on the air");
}

// C35: a send that cannot be encoded is failed by the router itself, with a NAK under the id the packet carries at that
// moment (Router::abortSendAndNak()). For a retried send that is the retry's id. The router's own answer is never held
// back (C33), but it must still reach the phone for the id the client used, not under the retry's.
void test_C35_own_nak_under_the_retry_id_is_reported_for_the_clients_id(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    pipelineRouting->relayToLocal = true; // answers reach the phone the way they do on a node
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC3500026;
    dm.want_ack = true;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3500027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId retryId = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryId, "fixture: the refusal arms the retry");
    // What abortSendAndNak() asks for once the addressee's key is gone and the retry cannot be encoded.
    pipelineRouting->sendAckNak(meshtastic_Routing_Error_PKI_SEND_FAIL_PUBLIC_KEY, LOCAL_NODE, retryId, 0);
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRouter->pendingCount(), "the send is settled by it");
    std::vector<PacketId> seen = routingAnswersForPhone();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, seen.size(), "the answer is the phone's to see");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(dm.id, seen[0], "reported for the id the client used, not under the retry's");
    // An answer under the first id is the client's to see too, and the send is settled: a late refusal is stale news.
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3500028, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, routingAnswersForPhone().size(), "a refusal after the send is settled is stale");
}

// C36: a NodeInfo that is still waiting to go out must not be cancelled by a later request for one that the interval
// then holds back. sendOurNodeInfo() used to cancel the waiting packet before asking allocReply(), which is where the
// hold-back lives. For the retry that mattered: the NodeInfo the first refusal queued was the one the retry counts on,
// and a second copy of that refusal arriving while it waited took it off the air.
void test_C36_held_back_nodeinfo_leaves_the_waiting_one_alone(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    transmitHistory = TransmitHistory::getInstance();                    // fresh: nothing was loaded from disk
    transmitHistory->setLastSentToMesh(meshtastic_PortNum_NODEINFO_APP); // our announcement just went out
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC3600026;
    dm.want_ack = true;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    pipelineRadio->reset();
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3600027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRadio->sendCalls, "fixture: the refusal queued our NodeInfo");
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRadio->cancelCalls);
    // A second copy of the refusal while that NodeInfo waits: the routine NodeInfo is held back by the interval, and
    // must leave the waiting one alone.
    Time::setTestMillis(1000500);
    pipelineRadio->reset();
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3600028, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRadio->sendCalls, "nothing new goes out inside the interval");
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRadio->cancelCalls,
                                     "a NodeInfo held back by the interval must not cancel the one waiting");
    // The routine request of any peer gets the same treatment...
    TEST_ASSERT_FALSE(nodeInfoModule->sendOurNodeInfo(REMOTE_NODE, false, 0, true));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRadio->cancelCalls, "nor does a held-back routine request");
    // ...while a NodeInfo that does go out replaces the waiting one, as before.
    TEST_ASSERT_TRUE(nodeInfoModule->sendOurNodeInfoToPeerWithoutKey(REMOTE_NODE, 0));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRadio->cancelCalls, "a replacement cancels what it replaces");
}

// C37: the settled record has a bound, in both directions. A filed record lives SETTLED_RETRY_LIFETIME_MS and no
// longer: a refusal that comes later is not held back, and the ids no longer re-address an answer, so they cannot
// shadow later ones. And nothing pushes a live record out: with SETTLED_RETRIES of them live, the next settled retry
// is not filed. Its settling answer is still reported for ours; a later refusal of its first id may then reach the
// phone, as before such sends were remembered at all.
void test_C37_settled_retries_live_their_whole_lifetime_and_are_never_pushed_out(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    const uint32_t t0 = 1000000;
    Time::setTestMillis(t0);
    // Nine retried sends settle one after the other: each refused once, then answered.
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.want_ack = true;
    PacketId retryIds[9];
    for (int i = 0; i < 9; i++) {
        dm.id = 0xC3700100 + i;
        pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
        runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3700200 + i, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
        retryIds[i] = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
        TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryIds[i], "fixture: the refusal arms the retry");
        runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3700300 + i, retryIds[i], meshtastic_Routing_Error_NONE));
        std::vector<PacketId> settled = routingAnswersForPhone();
        TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, settled.size(), "fixture: the send settled");
        TEST_ASSERT_EQUAL_HEX32_MESSAGE(dm.id, settled[0], "and its settling answer is reported for the client's id");
    }
    // A late refusal of the first attempt of each of the nine sends.
    Time::setTestMillis(t0 + 1000);
    for (int i = 0; i < 9; i++)
        runPipelineIngress(
            makeRoutingAnswer(REMOTE_NODE, 0xC3700400 + i, 0xC3700100 + i, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    // The first eight were filed, and are kept from the phone whatever settled after them. The ninth found every slot
    // live and was not filed: its late refusal is the phone's to see.
    std::vector<PacketId> seen = routingAnswersForPhone();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, seen.size(), "only the send that was not filed lets its late refusal through");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(0xC3700108, seen[0], "and that is the ninth");
    // A later answer under a filed retry's id is reported for ours. Under the ninth's it comes as it arrived.
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3700500, retryIds[7], meshtastic_Routing_Error_NONE));
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3700501, retryIds[8], meshtastic_Routing_Error_NONE));
    seen = routingAnswersForPhone();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(2, seen.size(), "both answers are the phone's to see");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(0xC3700107, seen[0], "a filed record still re-addresses its answer");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(retryIds[8], seen[1], "an unfiled one has nothing left to re-address it with");
    // Records expire one at a time, with the clock. Three more sends settle half a lifetime apart, the first of them
    // once the eight above have expired.
    PacketId late[3];
    uint32_t now = t0 + pipelineRouter->settledLifetimeMs() + 5000;
    for (int k = 0; k < 3; k++) {
        Time::setTestMillis(now);
        dm.id = 0xC3700600 + k;
        pipelineRouter->addPending(dm, now + 3600000UL);
        runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3700700 + k, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
        late[k] = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
        TEST_ASSERT_NOT_EQUAL_MESSAGE(0, late[k], "fixture: the refusal arms the retry");
        runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3700710 + k, late[k], meshtastic_Routing_Error_NONE));
        TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, routingAnswersForPhone().size(), "fixture: the send settled");
        now += pipelineRouter->settledLifetimeMs() / 2;
    }
    // Of those three the first is a lifetime old by now, the other two are live.
    for (int k = 0; k < 3; k++)
        runPipelineIngress(
            makeRoutingAnswer(REMOTE_NODE, 0xC3700720 + k, 0xC3700600 + k, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    seen = routingAnswersForPhone();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, seen.size(), "only the expired record lets its late refusal through");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(0xC3700600, seen[0], "the one a lifetime old");
    // An expired record no longer re-addresses an answer either.
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3700730, late[0], meshtastic_Routing_Error_NONE));
    seen = routingAnswersForPhone();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, seen.size(), "the answer still reaches the phone");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(late[0], seen[0], "under the id it arrived with");
}

// C38: the NodeInfo a retry waits on travels no slower than the retry. The transmit queue is ordered by priority, and
// stably within one priority, so the NodeInfo goes first only if the retry, queued later, cannot pass it. The retry's
// priority is the one the transmit queue gives it: a text DM that arrives without one is sent as HIGH.
void test_C38_nodeinfo_a_retry_waits_on_takes_the_retrys_priority(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC3800026;
    dm.want_ack = true;
    dm.priority = meshtastic_MeshPacket_Priority_RELIABLE; // what the Python client gives a text DM
    pipelineRadio->reset();
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3800027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRadio->sendCalls, "fixture: the refusal queued our NodeInfo");
    TEST_ASSERT_EQUAL_UINT8_MESSAGE(dm.priority, pipelineRadio->lastSent.priority,
                                    "the NodeInfo must not be behind the retry in the transmit queue");
    // A send without a priority of its own is sent by the queue as HIGH: the NodeInfo is too.
    dm.id = 0xC3800028;
    dm.priority = meshtastic_MeshPacket_Priority_UNSET;
    pipelineRadio->reset();
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3800029, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRadio->sendCalls, "fixture: the refusal queued our NodeInfo");
    TEST_ASSERT_EQUAL_UINT8_MESSAGE(meshtastic_MeshPacket_Priority_HIGH, pipelineRadio->lastSent.priority,
                                    "the NodeInfo travels as the retry will, not as the client sent it");
}

// C39: our own retry, heard back on another bearer, is taken as an implicit ACK that reports delivery but leaves the
// LoRa retries running. No record is settled by it, and it still has to reach the phone for the id the client used,
// not under the retry's.
void test_C39_implicit_ack_for_a_pending_retry_is_reported_for_the_clients_id(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC3900026;
    dm.want_ack = true;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC3900027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId retryId = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryId, "fixture: the refusal arms the retry");
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, routingAnswersForPhone().size(), "fixture: the phone has heard nothing");
    // A relay's rebroadcast of our retry, heard on another bearer: the router mints the implicit ACK for it, which
    // reaches the phone the way it does on a node.
    pipelineRouting->relayToLocal = true;
    meshtastic_MeshPacket rebroadcast = dm;
    rebroadcast.id = retryId;
    rebroadcast.transport_mechanism = meshtastic_MeshPacket_TransportMechanism_TRANSPORT_MULTICAST_UDP;
    pipelineRouter->implicitAck(&rebroadcast);
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRouter->pendingCount(),
                                     "an implicit ACK on another bearer keeps the LoRa retries");
    std::vector<PacketId> seen = routingAnswersForPhone();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, seen.size(), "it does report delivery");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(dm.id, seen[0], "for the id the client used, not under the retry's");
}

// C40: sendOurNodeInfo() keeps the id of one queued NodeInfo and cancels it when a newer one is ready. With refusals
// from two peers before the first NodeInfo leaves, the NodeInfo queued for the first peer used to be removed by the
// one for the second, and the first retry went out without our key. A NodeInfo queued for one node is that node's
// copy: only the next broadcast or the next one to the same node replaces it.
void test_C40_nodeinfo_queued_for_another_node_is_left_alone(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.want_ack = true;
    dm.id = 0xC4000026;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC4000027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_HEX32(REMOTE_NODE, pipelineRadio->lastSent.to); // our NodeInfo for the first peer
    pipelineRadio->reset();
    // The second peer refuses a DM of ours before that NodeInfo has left.
    dm.id = 0xC4000028;
    meshtastic_MeshPacket toOther = dm;
    toOther.to = REMOTE_NODE + 1;
    pipelineRouter->addPending(toOther, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE + 1, 0xC4000029, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_HEX32(REMOTE_NODE + 1, pipelineRadio->lastSent.to);
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRadio->cancelCalls, "the NodeInfo queued for the first peer must stay");
    // Nor does a broadcast remove it...
    TEST_ASSERT_TRUE(nodeInfoModule->sendOurNodeInfoToPeerWithoutKey(NODENUM_BROADCAST, 0));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(0, pipelineRadio->cancelCalls, "a broadcast leaves a queued copy for one node alone");
    // ...while a queued broadcast, or a copy for the same node, is still replaced by the next one.
    TEST_ASSERT_TRUE(nodeInfoModule->sendOurNodeInfoToPeerWithoutKey(REMOTE_NODE + 1, 0));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRadio->cancelCalls, "fixture: the broadcast is replaced");
    TEST_ASSERT_TRUE(nodeInfoModule->sendOurNodeInfoToPeerWithoutKey(REMOTE_NODE + 1, 0));
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(2, pipelineRadio->cancelCalls, "and so is a copy for the same node");
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(2, pipelineRouter->pendingCount(), "both retries are still armed");
}

// C42: a retry counts on our NodeInfo reaching the addressee first. While a NodeInfo for that addressee is still
// waiting to go out, the retry waits too, without spending an attempt, whatever the priorities in the transmit queue
// and whatever became of the NodeInfo sent for it. Once the NodeInfo has gone, the retry follows. The wait is bounded:
// past a minute the retry goes out regardless, and the addressee's answer is the truth.
void test_C42_retry_waits_while_a_nodeinfo_for_its_addressee_is_still_queued(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC4200026;
    dm.want_ack = true;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    pipelineRadio->holdSent = true; // from here on, what the radio takes stays waiting
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC4200027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId retryId = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryId, "fixture: the refusal arms the retry");
    const PacketId nodeInfo = pipelineRadio->lastSent.id; // our NodeInfo for the addressee, waiting to go out
    const uint8_t attempts = pipelineRouter->pendingRetriesLeft(LOCAL_NODE, retryId);
    const uint32_t before = pipelineRadio->sendCalls;
    // Each time the retry falls due, our NodeInfo is still waiting in the transmit queue.
    for (int i = 0; i < 3; i++) {
        const uint32_t next = pipelineRouter->pendingNextTx(LOCAL_NODE, retryId);
        TEST_ASSERT_NOT_EQUAL_MESSAGE(0, next, "the retry stays pending");
        Time::setTestMillis(next);
        pipelineRouter->runOnce();
        TEST_ASSERT_EQUAL_UINT32_MESSAGE(before, pipelineRadio->sendCalls, "the retry does not go out ahead of our NodeInfo");
    }
    TEST_ASSERT_EQUAL_UINT8_MESSAGE(attempts, pipelineRouter->pendingRetriesLeft(LOCAL_NODE, retryId),
                                    "and spends no attempt waiting");
    // The NodeInfo has gone out: the retry follows at its next turn.
    pipelineRadio->releaseQueued(nodeInfo);
    Time::setTestMillis(pipelineRouter->pendingNextTx(LOCAL_NODE, retryId));
    pipelineRouter->runOnce();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(before + 1, pipelineRadio->sendCalls, "the retry goes out once our NodeInfo is on the air");
    TEST_ASSERT_EQUAL_HEX32(retryId, pipelineRadio->lastSent.id);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC4200028, retryId, meshtastic_Routing_Error_NONE));
    // A NodeInfo that never leaves the queue must not hold a retry for good.
    dm.id = 0xC4200029;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC420002A, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId late = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, late, "fixture: the refusal arms the retry");
    const uint32_t beforeLate = pipelineRadio->sendCalls;
    Time::setTestMillis(Time::getMillis() + pipelineRouter->retryNodeInfoHoldMs() + 5000);
    pipelineRouter->runOnce();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(beforeLate + 1, pipelineRadio->sendCalls, "past the limit the retry goes out regardless");
    TEST_ASSERT_EQUAL_HEX32(late, pipelineRadio->lastSent.id);
}

// C43: the hold must find the NodeInfo a retry counts on when it is no longer the newest one queued. A routine
// NodeInfo to the same peer may replace the one the refusal queued, at its routine priority, and a refusal from a
// second peer then queues that peer's NodeInfo on top. The first peer's retry still waits for the first peer's
// NodeInfo, and for that one only.
void test_C43_retry_waits_for_its_own_nodeinfo_among_others(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.want_ack = true;
    dm.id = 0xC4300026;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    pipelineRadio->holdSent = true; // from here on, what the radio takes stays waiting
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC4300027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId retryA = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryA, "fixture: the refusal arms the retry");
    // A routine NodeInfo to the same peer replaces the one the refusal queued, at its routine priority.
    TEST_ASSERT_TRUE(nodeInfoModule->sendOurNodeInfo(REMOTE_NODE, false, 0, true));
    const PacketId nodeInfoA = pipelineRadio->lastSent.id;
    TEST_ASSERT_EQUAL_UINT8(meshtastic_MeshPacket_Priority_DEFAULT, pipelineRadio->lastSent.priority);
    // A second peer refuses a DM of ours: its NodeInfo is queued on top, and is the module's newest.
    dm.id = 0xC4300028;
    meshtastic_MeshPacket toOther = dm;
    toOther.to = REMOTE_NODE + 1;
    pipelineRouter->addPending(toOther, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE + 1, 0xC4300029, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_EQUAL_HEX32(REMOTE_NODE + 1, pipelineRadio->lastSent.to);
    // The first peer's retry falls due. Its NodeInfo is still waiting, so it waits too.
    const uint32_t before = pipelineRadio->sendCalls;
    for (int i = 0; i < 3; i++) {
        const uint32_t next = pipelineRouter->pendingNextTx(LOCAL_NODE, retryA);
        TEST_ASSERT_NOT_EQUAL_MESSAGE(0, next, "the retry stays pending");
        Time::setTestMillis(next);
        pipelineRouter->runOnce();
        TEST_ASSERT_EQUAL_UINT32_MESSAGE(before, pipelineRadio->sendCalls, "the retry does not go out ahead of its NodeInfo");
    }
    // That NodeInfo has gone out. The second peer's is still waiting, and holds the first peer's retry no longer.
    pipelineRadio->releaseQueued(nodeInfoA);
    Time::setTestMillis(pipelineRouter->pendingNextTx(LOCAL_NODE, retryA));
    pipelineRouter->runOnce();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(before + 1, pipelineRadio->sendCalls,
                                     "the retry goes out once its own NodeInfo is on the air");
    TEST_ASSERT_EQUAL_HEX32(retryA, pipelineRadio->lastSent.id);
}

// C44: the NodeInfos kept for the hold are the ones still waiting, not simply the last few sent. Further sends for
// another peer, each replacing the one before it, must not push the first peer's waiting NodeInfo out of the record.
void test_C44_many_sends_for_another_peer_do_not_hide_a_waiting_nodeinfo(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.want_ack = true;
    dm.id = 0xC4400026;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    pipelineRadio->holdSent = true; // from here on, what the radio takes stays waiting
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC4400027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId retryA = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryA, "fixture: the refusal arms the retry");
    // A routine NodeInfo to the same peer replaces the one the refusal queued, at its routine priority.
    TEST_ASSERT_TRUE(nodeInfoModule->sendOurNodeInfo(REMOTE_NODE, false, 0, true));
    const PacketId nodeInfoA = pipelineRadio->lastSent.id;
    // Eight NodeInfos for a second peer, each replacing the one before it: more sends than the module keeps track of.
    for (int i = 0; i < 8; i++)
        TEST_ASSERT_TRUE(nodeInfoModule->sendOurNodeInfoToPeerWithoutKey(REMOTE_NODE + 1, 0));
    // The first peer's retry falls due. Its NodeInfo is still waiting, so it waits too.
    const uint32_t before = pipelineRadio->sendCalls;
    for (int i = 0; i < 3; i++) {
        const uint32_t next = pipelineRouter->pendingNextTx(LOCAL_NODE, retryA);
        TEST_ASSERT_NOT_EQUAL_MESSAGE(0, next, "the retry stays pending");
        Time::setTestMillis(next);
        pipelineRouter->runOnce();
        TEST_ASSERT_EQUAL_UINT32_MESSAGE(before, pipelineRadio->sendCalls, "the retry does not go out ahead of its NodeInfo");
    }
    // That NodeInfo has gone out: the retry follows.
    pipelineRadio->releaseQueued(nodeInfoA);
    Time::setTestMillis(pipelineRouter->pendingNextTx(LOCAL_NODE, retryA));
    pipelineRouter->runOnce();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(before + 1, pipelineRadio->sendCalls,
                                     "the retry goes out once its own NodeInfo is on the air");
    TEST_ASSERT_EQUAL_HEX32(retryA, pipelineRadio->lastSent.id);
}

// C45: as many NodeInfos as can be waiting at once. The transmit queue holds MAX_TX_QUEUE packets, and the record
// keeps a slot for each, so a waiting NodeInfo is never pushed out of it: not by NodeInfos for eight other peers
// queued after a routine one replaced the first peer's.
void test_C45_as_many_waiting_nodeinfos_as_the_queue_holds(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.want_ack = true;
    dm.id = 0xC4500026;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    pipelineRadio->holdSent = true; // from here on, what the radio takes stays waiting
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC4500027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId retryA = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryA, "fixture: the refusal arms the retry");
    // A routine NodeInfo to the same peer replaces the one the refusal queued, at its routine priority.
    TEST_ASSERT_TRUE(nodeInfoModule->sendOurNodeInfo(REMOTE_NODE, false, 0, true));
    const PacketId nodeInfoA = pipelineRadio->lastSent.id;
    // A NodeInfo for each of eight other peers: none of them replaces another, and all of them wait.
    for (int i = 0; i < 8; i++)
        TEST_ASSERT_TRUE(nodeInfoModule->sendOurNodeInfoToPeerWithoutKey(REMOTE_NODE + 1 + i, 0));
    // The first peer's retry falls due. Its NodeInfo is still waiting, so it waits too.
    const uint32_t before = pipelineRadio->sendCalls;
    for (int i = 0; i < 3; i++) {
        const uint32_t next = pipelineRouter->pendingNextTx(LOCAL_NODE, retryA);
        TEST_ASSERT_NOT_EQUAL_MESSAGE(0, next, "the retry stays pending");
        Time::setTestMillis(next);
        pipelineRouter->runOnce();
        TEST_ASSERT_EQUAL_UINT32_MESSAGE(before, pipelineRadio->sendCalls, "the retry does not go out ahead of its NodeInfo");
    }
    // That NodeInfo has gone out: the retry follows, the others still waiting.
    pipelineRadio->releaseQueued(nodeInfoA);
    Time::setTestMillis(pipelineRouter->pendingNextTx(LOCAL_NODE, retryA));
    pipelineRouter->runOnce();
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(before + 1, pipelineRadio->sendCalls,
                                     "the retry goes out once its own NodeInfo is on the air");
    TEST_ASSERT_EQUAL_HEX32(retryA, pipelineRadio->lastSent.id);
}

// C25: the C23 answer reaches the sender as a PKI_UNKNOWN_PUBKEY NAK, and sniffReceived() answered it by sending
// our NodeInfo and then failing the send. That is the pairing, done at the expense of the packet that triggered it: the
// first DM to any new peer was lost and had to be sent again. retryAfterNodeInfo() in src/mesh/ReliableRouter.cpp
// keeps a text DM pending for one more attempt instead. The answer must not reach the phone, or the client shows a
// failure the retry then overturns; the record must stay; and when the re-armed timer fires the DM must go out again -
// under a fresh id, see C30 - after which the answer to that attempt reaches the phone for the DM's own id.
void test_C25_unknown_pubkey_answer_keeps_text_dm_pending_and_retries_it(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC2500025;
    dm.want_ack = true;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC2500026, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_NULL_MESSAGE(pipelineService->getForPhone(), "the answer must not fail the send at the phone");
    TEST_ASSERT_EQUAL_UINT32(1, pipelineRadio->sendCalls);
    TEST_ASSERT_EQUAL_HEX32(REMOTE_NODE, pipelineRadio->lastSent.to); // our NodeInfo to the peer
    TEST_ASSERT_EQUAL_UINT32(1, pipelineRouter->pendingCount());
    // The addressee files the id it refused as handled, and answers a repeat of it as a duplicate without delivering
    // it: the retry goes out under a fresh id, and the pending record with it.
    const PacketId retryId = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryId, "the send must be pending under a retry id");
    TEST_ASSERT_NOT_EQUAL_HEX32(dm.id, retryId);
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRouter->pendingNextTx(LOCAL_NODE, dm.id));
    TEST_ASSERT_EQUAL_UINT32(1000000 + pipelineRadio->getRetransmissionMsec(&dm),
                             pipelineRouter->pendingNextTx(LOCAL_NODE, retryId));
    // The addressee answers every copy of the attempt it hears. Another copy before the retry is on the air changes
    // nothing: the send is still pending under the same retry id, the phone still hears nothing, and the retry is not
    // re-armed from scratch.
    Time::setTestMillis(1000500);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC2500027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_NULL(pipelineService->getForPhone());
    TEST_ASSERT_EQUAL_UINT32(1, pipelineRouter->pendingCount());
    TEST_ASSERT_EQUAL_HEX32(retryId, pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id));
    TEST_ASSERT_LESS_THAN_UINT32(1000500 + pipelineRadio->getRetransmissionMsec(&dm),
                                 pipelineRouter->pendingNextTx(LOCAL_NODE, retryId));
    pipelineRadio->reset();
    Time::setTestMillis(pipelineRouter->pendingNextTx(LOCAL_NODE, retryId));
    pipelineRouter->runOnce();
    TEST_ASSERT_EQUAL_UINT32(1, pipelineRadio->sendCalls);
    TEST_ASSERT_EQUAL_HEX32(retryId, pipelineRadio->lastSent.id);
    TEST_ASSERT_EQUAL_HEX32(REMOTE_NODE, pipelineRadio->lastSent.to);
    TEST_ASSERT_EQUAL_UINT32(1, pipelineRouter->pendingCount());
    TEST_ASSERT_NULL(pipelineService->getForPhone());
    // Nor does a copy that arrives once the retry is on the air: it is not the answer to the retry, and neither
    // cancels the retry nor fails the send at the phone.
    Time::setTestMillis(1000900);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC2500029, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    TEST_ASSERT_NULL_MESSAGE(pipelineService->getForPhone(), "a late copy of the refusal is not the phone's to see");
    TEST_ASSERT_EQUAL_UINT32_MESSAGE(1, pipelineRouter->pendingCount(), "a late copy of the refusal must not cancel the retry");
    // The ACK for the retry settles the send, and is the phone's to see - for the id the client used.
    meshtastic_MeshPacket ack = makeRoutingAnswer(REMOTE_NODE, 0xC2500028, retryId, meshtastic_Routing_Error_NONE);
    runPipelineIngress(ack);
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRouter->pendingCount());
    meshtastic_MeshPacket *delivered = takeFromPhone(ack.id);
    TEST_ASSERT_NOT_NULL_MESSAGE(delivered, "the ACK for the retry must reach the phone");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(dm.id, delivered->decoded.request_id, "the phone waits for the id it used");
    packetPool.release(delivered);
}

// C26: the retry is one extra attempt, not a loop. If the peer still holds no key of ours, the answer to that attempt is
// final: the record goes and the answer reaches the phone, which reports the DM as not delivered.
void test_C26_second_unknown_pubkey_answer_is_final(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.id = 0xC2600026;
    dm.want_ack = true;
    pipelineRouter->addPending(dm, Time::getMillis() + 3600000UL);
    runPipelineIngress(makeRoutingAnswer(REMOTE_NODE, 0xC2600027, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY));
    const PacketId retryId = pipelineRouter->pendingRetryId(LOCAL_NODE, dm.id);
    TEST_ASSERT_NOT_EQUAL_MESSAGE(0, retryId, "the refusal must arm the retry");
    const uint8_t attemptsBefore = pipelineRouter->pendingRetriesLeft(LOCAL_NODE, retryId);
    Time::setTestMillis(pipelineRouter->pendingNextTx(LOCAL_NODE, retryId));
    pipelineRouter->runOnce(); // the retry goes out
    TEST_ASSERT_EQUAL_HEX32(retryId, pipelineRadio->lastSent.id);
    TEST_ASSERT_EQUAL_UINT8(attemptsBefore - 1, pipelineRouter->pendingRetriesLeft(LOCAL_NODE, retryId));
    // The addressee's answer to that attempt bears the retry's id: it is final, and is the phone's to see for ours.
    meshtastic_MeshPacket second =
        makeRoutingAnswer(REMOTE_NODE, 0xC2600028, retryId, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY);
    runPipelineIngress(second);
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRouter->pendingCount());
    meshtastic_MeshPacket *nak = takeFromPhone(second.id);
    TEST_ASSERT_NOT_NULL_MESSAGE(nak, "the final answer must reach the phone");
    TEST_ASSERT_EQUAL_HEX32_MESSAGE(dm.id, nak->decoded.request_id, "the phone waits for the id it used");
    meshtastic_Routing routing = meshtastic_Routing_init_zero;
    TEST_ASSERT_TRUE(
        pb_decode_from_bytes(nak->decoded.payload.bytes, nak->decoded.payload.size, &meshtastic_Routing_msg, &routing));
    TEST_ASSERT_EQUAL(meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY, routing.error_reason);
    packetPool.release(nak);
}

// C27: only the node we addressed can be missing our key, and only a text DM waits for it. Any other such answer -
// about another portnum, from another node, or with another reason - is settled on the spot, as every answer was before.
void test_C27_unknown_pubkey_retry_is_for_text_from_the_addressee_only(void)
{
    useNodeInfoModule();
    owner.public_key.size = 32;
    Time::setTestMillis(1000000);
    const uint32_t notDueTxMsec = Time::getMillis() + 3600000UL;

    meshtastic_MeshPacket request = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_POSITION_APP, SMALL_PAYLOAD);
    request.id = 0xC2700027;
    request.want_ack = true;
    pipelineRouter->addPending(request, notDueTxMsec);
    meshtastic_MeshPacket answered =
        makeRoutingAnswer(REMOTE_NODE, 0xC2700028, request.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY);
    runPipelineIngress(answered);
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRouter->pendingCount());
    meshtastic_MeshPacket *nak = takeFromPhone(answered.id);
    TEST_ASSERT_NOT_NULL_MESSAGE(nak, "a non-text request is failed by its answer");
    packetPool.release(nak);

    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.want_ack = true;

    dm.id = 0xC2700029;
    pipelineRouter->addPending(dm, notDueTxMsec);
    meshtastic_MeshPacket thirdParty =
        makeRoutingAnswer(REMOTE_NODE + 1, 0xC270002A, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY);
    runPipelineIngress(thirdParty);
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRouter->pendingCount());
    nak = takeFromPhone(thirdParty.id);
    TEST_ASSERT_NOT_NULL_MESSAGE(nak, "an answer from a node the DM was not addressed to is final");
    packetPool.release(nak);

    dm.id = 0xC270002B;
    pipelineRouter->addPending(dm, notDueTxMsec);
    meshtastic_MeshPacket otherReason = makeRoutingAnswer(REMOTE_NODE, 0xC270002C, dm.id, meshtastic_Routing_Error_NO_CHANNEL);
    runPipelineIngress(otherReason);
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRouter->pendingCount());
    nak = takeFromPhone(otherReason.id);
    TEST_ASSERT_NOT_NULL_MESSAGE(nak, "an answer for another reason is final: a NodeInfo would not mend it");
    packetPool.release(nak);
}

// C28: the extra attempt is only kept when it has a chance. Our NodeInfo must have a key to give the addressee, and an
// attempt must be left to spend. Otherwise the answer is final at once, as it was before.
void test_C28_unknown_pubkey_answer_is_final_when_no_retry_could_succeed(void)
{
    useNodeInfoModule();
    Time::setTestMillis(1000000);
    const uint32_t notDueTxMsec = Time::getMillis() + 3600000UL;

    meshtastic_MeshPacket dm = makeDecoded(LOCAL_NODE, REMOTE_NODE, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    dm.want_ack = true;

    dm.id = 0xC2800028; // we hold no key of our own, so there is no NodeInfo that would help
    pipelineRouter->addPending(dm, notDueTxMsec);
    meshtastic_MeshPacket keyless =
        makeRoutingAnswer(REMOTE_NODE, 0xC2800029, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY);
    runPipelineIngress(keyless);
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRouter->pendingCount());
    meshtastic_MeshPacket *nak = takeFromPhone(keyless.id);
    TEST_ASSERT_NOT_NULL_MESSAGE(nak, "with no key to announce the answer is final");
    packetPool.release(nak);

    owner.public_key.size = 32;
    dm.id = 0xC280002A;
    pipelineRouter->addPending(dm, notDueTxMsec, 1); // the first send was the last attempt
    meshtastic_MeshPacket spent = makeRoutingAnswer(REMOTE_NODE, 0xC280002B, dm.id, meshtastic_Routing_Error_PKI_UNKNOWN_PUBKEY);
    runPipelineIngress(spent);
    TEST_ASSERT_EQUAL_UINT32(0, pipelineRouter->pendingCount());
    nak = takeFromPhone(spent.id);
    TEST_ASSERT_NOT_NULL_MESSAGE(nak, "with no attempt left the answer is final");
    packetPool.release(nak);
}

// C5: the packet survives (C4) but the identity claim inside it must not land - the pubkey guard
// can't tell a signer from an impersonator replaying its (public) key. Only the write is refused.
void test_N5_unsigned_unicast_nodeinfo_from_signer_does_not_change_name(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);
    mockNodeDB->setLongName(REMOTE_NODE, "Genuine");

    NodeInfoTestShim shim;
    meshtastic_MeshPacket mp = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_NODEINFO_APP, SMALL_PAYLOAD);
    mp.xeddsa_signed = false;
    meshtastic_User user = meshtastic_User_init_zero;
    user.is_licensed = owner.is_licensed;
    strcpy(user.long_name, "Spoofed");
    strcpy(user.short_name, "SPF");

    TEST_ASSERT_FALSE_MESSAGE(shim.handleReceivedProtobuf(mp, &user), "the packet itself must still be accepted");
    TEST_ASSERT_EQUAL_STRING_MESSAGE("Genuine", mockNodeDB->longName(REMOTE_NODE),
                                     "unsigned unicast NodeInfo from a signer must not rewrite its stored name");
}

// C6: the same exchange signed - the update is authenticated and must land, pinning C5 as a
// targeted refusal rather than a blanket block on unicast NodeInfo from signers.
void test_N6_signed_unicast_nodeinfo_from_signer_changes_name(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);
    mockNodeDB->setLongName(REMOTE_NODE, "Genuine");

    NodeInfoTestShim shim;
    meshtastic_MeshPacket mp = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_NODEINFO_APP, SMALL_PAYLOAD);
    mp.xeddsa_signed = true;
    meshtastic_User user = meshtastic_User_init_zero;
    user.is_licensed = owner.is_licensed;
    strcpy(user.long_name, "Renamed");
    strcpy(user.short_name, "RNM");

    TEST_ASSERT_FALSE(shim.handleReceivedProtobuf(mp, &user));
    TEST_ASSERT_EQUAL_STRING_MESSAGE("Renamed", mockNodeDB->longName(REMOTE_NODE),
                                     "a signed update from a signer must still be learned");
}

// C7: a node that has never signed is unaffected - the ordinary case for most of the mesh.
void test_N7_unsigned_unicast_nodeinfo_from_nonsigner_changes_name(void)
{
    mockNodeDB->addNode(REMOTE_NODE); // signer bit clear
    mockNodeDB->setLongName(REMOTE_NODE, "Genuine");

    NodeInfoTestShim shim;
    meshtastic_MeshPacket mp = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_NODEINFO_APP, SMALL_PAYLOAD);
    mp.xeddsa_signed = false;
    meshtastic_User user = meshtastic_User_init_zero;
    user.is_licensed = owner.is_licensed;
    strcpy(user.long_name, "Renamed");
    strcpy(user.short_name, "RNM");

    TEST_ASSERT_FALSE(shim.handleReceivedProtobuf(mp, &user));
    TEST_ASSERT_EQUAL_STRING_MESSAGE("Renamed", mockNodeDB->longName(REMOTE_NODE),
                                     "non-signer identity learning must be unaffected");
}

// ---------------------------------------------------------------------------
// N8-N11: the 12h reply-suppression window.
//
// The stamp is uptime SECONDS, not milliseconds: entries live for as long as the node stays in the
// DB, so a 32-bit millisecond stamp aliased back into the window once uptime passed 49.7 days and
// suppressed a legitimate reply for up to 12h. Driven through Time::setTestMillis() rather than by
// waiting.
// ---------------------------------------------------------------------------

static constexpr uint32_t kSuppressSecs = 12 * 60 * 60;

// Deliver a NodeInfo request from `sender` and report whether we would reply to it.
static bool wouldReplyToNodeInfoRequest(NodeInfoTestShim &shim, NodeNum sender)
{
    meshtastic_MeshPacket mp = makeDecoded(sender, NODENUM_BROADCAST, meshtastic_PortNum_NODEINFO_APP, SMALL_PAYLOAD);
    mp.decoded.want_response = true;
    meshtastic_User user = meshtastic_User_init_zero;
    user.is_licensed = owner.is_licensed;

    shim.handleReceivedProtobuf(mp, &user);

    NodeInfoTestShim::currentRequest = &mp;
    meshtastic_MeshPacket *reply = shim.allocReply();
    NodeInfoTestShim::currentRequest = nullptr;

    if (reply) {
        packetPool.release(reply);
        return true;
    }
    return false;
}

// Step the injected clock the way the main loop does - advance, then publish the wrap carry.
static void advanceUptime(uint32_t deltaMs)
{
    Time::advanceTestMillis(deltaMs);
    Time::serviceMonotonic();
}

void test_N8_second_request_inside_the_window_is_suppressed(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    Time::setTestMillis(60 * 1000);
    Time::serviceMonotonic();

    NodeInfoTestShim shim;
    TEST_ASSERT_TRUE_MESSAGE(wouldReplyToNodeInfoRequest(shim, REMOTE_NODE), "first request must be answered");

    advanceUptime(60 * 60 * 1000); // 1h later, well inside the 12h window
    TEST_ASSERT_FALSE_MESSAGE(wouldReplyToNodeInfoRequest(shim, REMOTE_NODE), "repeat request inside 12h must be suppressed");
}

void test_N9_request_after_the_window_is_answered(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    Time::setTestMillis(60 * 1000);
    Time::serviceMonotonic();

    NodeInfoTestShim shim;
    TEST_ASSERT_TRUE(wouldReplyToNodeInfoRequest(shim, REMOTE_NODE));

    advanceUptime((kSuppressSecs + 60) * 1000); // 12h + a minute
    TEST_ASSERT_TRUE_MESSAGE(wouldReplyToNodeInfoRequest(shim, REMOTE_NODE), "request after 12h must be answered");
}

// The regression. A stamp is only aliased by a counter that wraps underneath it, so the failure
// needs a *full* 2^32 ms of uptime to elapse, not merely a crossing of the boundary: with 32-bit
// millisecond stamps `now - stamp` then computes as 0 and the sender looks like it was answered
// this instant. Uptime seconds do not wrap for 136 years, so the entry reads as ~49.7 days old.
void test_N10_stale_stamp_does_not_alias_after_a_full_wrap(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    Time::setTestMillis(0x80000000u); // ~24.8 days of uptime
    Time::serviceMonotonic();

    NodeInfoTestShim shim;
    TEST_ASSERT_TRUE(wouldReplyToNodeInfoRequest(shim, REMOTE_NODE));

    // A whole millis() cycle, in two serviced halves - one publish per window is the contract.
    advanceUptime(0x80000000u);
    advanceUptime(0x80000000u);

    TEST_ASSERT_TRUE_MESSAGE(wouldReplyToNodeInfoRequest(shim, REMOTE_NODE),
                             "a stamp one full wrap old must read as ~49.7 days, not as this instant");
}

// Suppression must still behave normally either side of the boundary: still suppressing inside the
// window, and answering again once 12h have passed, with the stamp and the reading on opposite
// sides of the wrap.
void test_N11_window_still_applies_across_the_wrap(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    Time::setTestMillis(0xFFFF0000u); // just short of the wrap
    Time::serviceMonotonic();

    NodeInfoTestShim shim;
    TEST_ASSERT_TRUE(wouldReplyToNodeInfoRequest(shim, REMOTE_NODE));

    advanceUptime(0x20000u); // ~131s later, and now past the wrap
    TEST_ASSERT_FALSE_MESSAGE(wouldReplyToNodeInfoRequest(shim, REMOTE_NODE),
                              "the window must still bite when the stamp sits the other side of the wrap");

    advanceUptime((kSuppressSecs + 60) * 1000);
    TEST_ASSERT_TRUE_MESSAGE(wouldReplyToNodeInfoRequest(shim, REMOTE_NODE),
                             "and must still release once 12h have passed across the wrap");
}

void test_L1_licensed_nodeinfo_publishes_public_key(void)
{
    owner.is_licensed = true;
    owner.public_key.size = 32;
    memset(owner.public_key.bytes, 0x5A, owner.public_key.size);

    NodeInfoTestShim shim;
    meshtastic_MeshPacket *reply = shim.allocReply();
    TEST_ASSERT_NOT_NULL(reply);
    meshtastic_User published = meshtastic_User_init_zero;
    TEST_ASSERT_TRUE(
        pb_decode_from_bytes(reply->decoded.payload.bytes, reply->decoded.payload.size, &meshtastic_User_msg, &published));
    TEST_ASSERT_TRUE(published.is_licensed);
    TEST_ASSERT_EQUAL(32, published.public_key.size);
    TEST_ASSERT_EQUAL_UINT8_ARRAY(owner.public_key.bytes, published.public_key.bytes, 32);
    packetPool.release(reply);
}

void test_L2_licensed_identity_key_is_generated_and_preserved(void)
{
    owner.is_licensed = true;
    config.lora.region = meshtastic_Config_LoRaConfig_RegionCode_US;
    config.security = meshtastic_Config_SecurityConfig_init_zero;

    TEST_ASSERT_TRUE(mockNodeDB->generateCryptoKeyPair());
    uint8_t privateKey[32], publicKey[32];
    memcpy(privateKey, config.security.private_key.bytes, sizeof(privateKey));
    memcpy(publicKey, config.security.public_key.bytes, sizeof(publicKey));
    const NodeNum migratedNodeNum = myNodeInfo.my_node_num;
    TEST_ASSERT_NOT_EQUAL(LOCAL_NODE, migratedNodeNum);
    TEST_ASSERT_TRUE(mockNodeDB->licensedIdentityMigrationPending);

    MockMeshService mockService;
    service = &mockService;
    TEST_ASSERT_TRUE(mockNodeDB->notifyPendingLicensedIdentityMigration());
    TEST_ASSERT_EQUAL(1, mockService.notificationCount);
    TEST_ASSERT_FALSE(mockNodeDB->licensedIdentityMigrationPending);
    TEST_ASSERT_FALSE(mockNodeDB->notifyPendingLicensedIdentityMigration());
    TEST_ASSERT_EQUAL(1, mockService.notificationCount);
    service = pipelineService;

    config.security.public_key.size = 0;
    owner.public_key.size = 0;
    TEST_ASSERT_TRUE(mockNodeDB->generateCryptoKeyPair());
    TEST_ASSERT_EQUAL(migratedNodeNum, myNodeInfo.my_node_num);
    TEST_ASSERT_EQUAL_UINT8_ARRAY(privateKey, config.security.private_key.bytes, sizeof(privateKey));
    TEST_ASSERT_EQUAL_UINT8_ARRAY(publicKey, config.security.public_key.bytes, sizeof(publicKey));
    TEST_ASSERT_EQUAL_UINT8_ARRAY(publicKey, owner.public_key.bytes, sizeof(publicKey));
}

void test_L3_factory_config_reset_preserves_valid_identity_private_key(void)
{
    uint8_t publicKey[32], privateKey[32];
    crypto->generateKeyPair(publicKey, privateKey);
    config.has_security = true;
    config.security.private_key.size = 32;
    memcpy(config.security.private_key.bytes, privateKey, sizeof(privateKey));

    mockNodeDB->installDefaultsPreservingIdentity();
    TEST_ASSERT_EQUAL(32, config.security.private_key.size);
    TEST_ASSERT_EQUAL_UINT8_ARRAY(privateKey, config.security.private_key.bytes, sizeof(privateKey));
    TEST_ASSERT_EQUAL(0, config.security.public_key.size);

    owner.is_licensed = true;
    config.lora.region = meshtastic_Config_LoRaConfig_RegionCode_US;
    TEST_ASSERT_TRUE(mockNodeDB->generateCryptoKeyPair());
    TEST_ASSERT_EQUAL_UINT8_ARRAY(privateKey, config.security.private_key.bytes, sizeof(privateKey));
    TEST_ASSERT_EQUAL_UINT8_ARRAY(publicKey, config.security.public_key.bytes, sizeof(publicKey));
}

void test_L4_licensed_low_entropy_identity_is_regenerated(void)
{
    static const uint8_t compromisedPublicKey[32] = {
        0xac, 0xaf, 0x8c, 0x1c, 0x3c, 0x1c, 0x37, 0xac, 0x4f, 0x03, 0xa1, 0xe9, 0xfc, 0x37, 0x23, 0x29,
        0xc8, 0xa3, 0x5d, 0x7f, 0x05, 0x26, 0xeb, 0x00, 0xbd, 0x26, 0xb8, 0x2e, 0xb1, 0x94, 0x7d, 0x24,
    };
    owner.is_licensed = true;
    config.lora.region = meshtastic_Config_LoRaConfig_RegionCode_US;
    config.security.private_key.size = 32;
    memset(config.security.private_key.bytes, 0xA5, 32);
    config.security.public_key.size = 32;
    memcpy(config.security.public_key.bytes, compromisedPublicKey, sizeof(compromisedPublicKey));
    TEST_ASSERT_TRUE(mockNodeDB->checkLowEntropyPublicKey(config.security.public_key));

    uint8_t oldPrivateKey[32];
    memcpy(oldPrivateKey, config.security.private_key.bytes, sizeof(oldPrivateKey));
    TEST_ASSERT_TRUE(mockNodeDB->generateCryptoKeyPair());
    TEST_ASSERT_TRUE(mockNodeDB->keyIsLowEntropy);
    TEST_ASSERT_FALSE(mockNodeDB->checkLowEntropyPublicKey(config.security.public_key));
    TEST_ASSERT_FALSE(memcmp(oldPrivateKey, config.security.private_key.bytes, sizeof(oldPrivateKey)) == 0);
}

// ===========================================================================
// Group E - decoded-ingress policy (checkXeddsaReceivePolicy)
// ===========================================================================
// Already-decoded packets never reach perhapsDecode's crypto path (it early-returns), so
// plaintext-MQTT downlink applies this policy function directly at ingress (MQTT.cpp). These
// tests drive it the same way, with decoded packets.
// End-to-end MQTT wiring is covered in test_mqtt.

// E1: unsigned broadcast from a known signer -> accepted unmarked under Balanced, exactly as on the
// RF path (A4). Only Strict drops for a missing signature; the signer's identity is guarded by
// NodeDB::refusesUnsignedIdentity instead.
void test_E1_decoded_unsigned_broadcast_from_signer_accepted(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);

    TEST_ASSERT_TRUE(checkXeddsaReceivePolicy(&p));
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

// E2: unsigned broadcast from a non-signer -> accepted.
void test_E2_decoded_unsigned_broadcast_from_nonsigner_accepted(void)
{
    mockNodeDB->addNode(REMOTE_NODE); // signer bit clear

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);

    TEST_ASSERT_TRUE(checkXeddsaReceivePolicy(&p));
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

// E3: valid signature with a known key -> accepted, marked verified, signer bit learned.
void test_E3_decoded_valid_signature_verified_and_learns_signer(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    signWithCurrentKey(&p);

    TEST_ASSERT_TRUE(checkXeddsaReceivePolicy(&p));
    TEST_ASSERT_TRUE(p.xeddsa_signed);
    TEST_ASSERT_TRUE_MESSAGE(remoteSignerBit(), "verified signature must set the signer bit");
}

// E4: corrupted signature with a known key -> dropped.
void test_E4_decoded_bad_signature_dropped(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    signWithCurrentKey(&p);
    p.decoded.xeddsa_signature.bytes[0] ^= 0xFF;

    TEST_ASSERT_FALSE(checkXeddsaReceivePolicy(&p));
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

// E6: Balanced accepts unsigned unicast from a signer for legacy compatibility.
void test_E6_decoded_unsigned_unicast_from_signer_accepted(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, LOCAL_NODE, meshtastic_PortNum_PRIVATE_APP, SMALL_PAYLOAD);

    TEST_ASSERT_TRUE(checkXeddsaReceivePolicy(&p));
}

// E8: a crafted partial (non-0, non-64) signature is malformed - honest senders emit only 0 or 64
// bytes - and is dropped in every mode, like a bad signature. Accepting it as "unsigned" would let a
// forger keep junk in the field that clients and later relays might misread as a signature.
void test_E8_decoded_partial_signature_from_signer_dropped(void)
{
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setSignerBit(REMOTE_NODE, true);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, 146);
    p.decoded.xeddsa_signature.size = XEDDSA_SIGNATURE_SIZE - 1;
    memset(p.decoded.xeddsa_signature.bytes, 0xCD, p.decoded.xeddsa_signature.size);

    TEST_ASSERT_FALSE_MESSAGE(checkXeddsaReceivePolicy(&p), "partial signature from a signer must be dropped");
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

// E9: the malformed-size reject is unconditional - a partial signature is dropped even from a
// node we've never seen sign (an honest sender never emits a 1..63-byte signature field).
void test_E9_decoded_partial_signature_from_nonsigner_dropped(void)
{
    mockNodeDB->addNode(REMOTE_NODE); // signer bit clear

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    p.decoded.xeddsa_signature.size = 10;
    memset(p.decoded.xeddsa_signature.bytes, 0x5A, p.decoded.xeddsa_signature.size);

    TEST_ASSERT_FALSE_MESSAGE(checkXeddsaReceivePolicy(&p), "partial signature must be dropped as malformed");
}

// E14: the reason this change exists. A signed broadcast reply (a tapback: the client sets reply_id
// on an outgoing text, firmware signs the broadcast) has its reply_id in the Data envelope, outside
// the signed payload. Channel crypto is AES-CTR with no MAC, so before this binding a listener
// holding the PSK could re-point a signed tapback at a different message and it would still verify.
void test_E14_decoded_signed_reply_retargeted_reply_id_dropped(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    p.decoded.reply_id = 0x5555AAAA;
    signWithCurrentKey(&p);

    TEST_ASSERT_TRUE(checkXeddsaReceivePolicy(&p));
    TEST_ASSERT_TRUE(p.xeddsa_signed);

    p.decoded.reply_id ^= 1; // re-point the tapback at a different message
    TEST_ASSERT_FALSE_MESSAGE(checkXeddsaReceivePolicy(&p), "a retargeted reply must fail verification");
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

// E15: the same for request_id. Nothing broadcast carries one today, so this is forward cover for
// any future signed packet that does - and for licensed mode, where unicasts are signed.
void test_E15_decoded_signed_response_retargeted_request_id_dropped(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    p.decoded.request_id = 0xAAAA5555;
    signWithCurrentKey(&p);

    TEST_ASSERT_TRUE(checkXeddsaReceivePolicy(&p));
    p.decoded.request_id ^= 1;
    TEST_ASSERT_FALSE_MESSAGE(checkXeddsaReceivePolicy(&p), "a retargeted response must fail verification");
}

// E17: the other half of the reaction attack. A reaction is a TEXT_MESSAGE carrying the emoji in
// the payload, reply_id naming the message reacted to, and the emoji flag telling the client to
// render it as a reaction. Binding reply_id alone would still let a PSK holder flip that flag and
// turn a signed reply into a signed reaction - or the reverse - on a message the sender never saw.
void test_E17_decoded_signed_reaction_emoji_flag_flip_dropped(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    p.decoded.reply_id = 0x5555AAAA;
    p.decoded.emoji = 1;
    signWithCurrentKey(&p);

    TEST_ASSERT_TRUE(checkXeddsaReceivePolicy(&p));
    TEST_ASSERT_TRUE(p.xeddsa_signed);

    p.decoded.emoji = 0; // render the reaction as a plain reply instead
    TEST_ASSERT_FALSE_MESSAGE(checkXeddsaReceivePolicy(&p), "flipping the emoji flag must fail verification");
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

// E18: bitfield bit 0 is OK_TO_MQTT, the sender's consent to being uploaded to a public broker, and
// MQTT.cpp reads it to decide. Unsigned, a PSK holder could set it on a message the sender marked
// private and no gateway would know the difference. Stripping the optional field is covered too,
// since presence is signed separately from the value.
void test_E18_decoded_signed_broadcast_bitfield_tamper_dropped(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    p.decoded.has_bitfield = true;
    p.decoded.bitfield = 0; // sender withheld MQTT consent
    signWithCurrentKey(&p);

    TEST_ASSERT_TRUE(checkXeddsaReceivePolicy(&p));

    meshtastic_MeshPacket granted = p;
    granted.decoded.bitfield |= BITFIELD_OK_TO_MQTT_MASK;
    TEST_ASSERT_FALSE_MESSAGE(checkXeddsaReceivePolicy(&granted), "granting MQTT consent in flight must fail verification");

    meshtastic_MeshPacket stripped = p;
    stripped.decoded.has_bitfield = false;
    stripped.decoded.bitfield = 0;
    TEST_ASSERT_FALSE_MESSAGE(checkXeddsaReceivePolicy(&stripped), "stripping the bitfield must fail verification");
}

// E19: `to` lives in the cleartext header and relays never rewrite it, but it was outside the
// signature. A signed broadcast could be re-addressed as a direct message and still verify,
// delivering a public statement as an apparent private one from the same signer.
void test_E19_decoded_signed_broadcast_readdressed_as_dm_dropped(void)
{
    uint8_t pub[32], priv[32];
    crypto->generateKeyPair(pub, priv);
    mockNodeDB->addNode(REMOTE_NODE);
    mockNodeDB->setPublicKey(REMOTE_NODE, pub);

    meshtastic_MeshPacket p = makeDecoded(REMOTE_NODE, NODENUM_BROADCAST, meshtastic_PortNum_TEXT_MESSAGE_APP, SMALL_PAYLOAD);
    signWithCurrentKey(&p);
    TEST_ASSERT_TRUE(checkXeddsaReceivePolicy(&p));

    p.to = LOCAL_NODE; // re-addressed from the channel to us
    TEST_ASSERT_FALSE_MESSAGE(checkXeddsaReceivePolicy(&p), "a re-addressed broadcast must fail verification");
    TEST_ASSERT_FALSE(p.xeddsa_signed);
}

void setup()
{
    initializeTestEnvironment();
    AirTime *savedAirTime = airTime;
    meshtastic::NodeStatus *savedNodeStatus = nodeStatus;
    AirTime testAirTime;
    meshtastic::NodeStatus testNodeStatus;
    airTime = &testAirTime;
    nodeStatus = &testNodeStatus;

    config.lora.region = meshtastic_Config_LoRaConfig_RegionCode_US;
    initRegion();
    pipelineRouter = new AuthPipelineRouter();
    auto pipelineRadioOwner = std::make_unique<AuthPipelineRadio>();
    pipelineRadio = pipelineRadioOwner.get();
    pipelineRouter->addInterface(std::move(pipelineRadioOwner));
    router = pipelineRouter;
    routingModule = pipelineRouting = new AuthPipelineRoutingModule();
    pipelineModule = new AuthPipelineModule();
    service = pipelineService = new MeshService();
    mqtt = pipelineMqtt = new AuthPipelineMqtt();

    UNITY_BEGIN();

    printf("\n=== Group A: receive-side accept/reject ===\n");
    RUN_TEST(test_A1_valid_signature_accepted_and_learns_signer);
    RUN_TEST(test_A2_bad_signature_dropped);
    RUN_TEST(test_A3_signed_no_pubkey_accepted_unverified);
    RUN_TEST(test_A4_balanced_accepts_unsigned_broadcast_from_signer);
    RUN_TEST(test_A5_unsigned_broadcast_from_nonsigner_accepted);
    RUN_TEST(test_A6_unsigned_unicast_from_signer_accepted);
    RUN_TEST(test_A10_compatible_accepts_unsigned_broadcast_from_signer);
    RUN_TEST(test_A11_strict_rejects_unsigned_all_portnums_destinations_and_sizes);
    RUN_TEST(test_A12_strict_rejects_signed_packet_without_key);
    RUN_TEST(test_A13_strict_accepts_locally_authenticated_pki_packet);
    RUN_TEST(test_A13b_strict_rejects_spoofed_pki_flag_on_encrypted_ingress);
    RUN_TEST(test_A14_strict_bootstraps_identity_bound_signed_nodeinfo);
    RUN_TEST(test_A15_strict_rejects_nodeinfo_key_without_identity_binding);
    RUN_TEST(test_A16_compatible_rejects_invalid_first_contact_nodeinfo);
#if WARM_NODE_COUNT > 0
    RUN_TEST(test_A17_strict_verifies_signer_from_warm_key_store);
#endif
    RUN_TEST(test_A18_strict_accepts_unsigned_on_aead_channel);
    RUN_TEST(test_A19_strict_accepts_unverifiable_signature_on_aead_channel);
    RUN_TEST(test_A20_bad_signature_dropped_on_aead_channel);
    RUN_TEST(test_A21_signed_nodeinfo_advertising_another_key_dropped);
    RUN_TEST(test_A22_signed_nodeinfo_with_unbound_stored_key_dropped);
    RUN_TEST(test_A23_consistent_signed_nodeinfo_reply_accepted);
    RUN_TEST(test_A24_strict_accepts_unsigned_ack);
    RUN_TEST(test_A25_strict_accepts_unsigned_traceroute);
    RUN_TEST(test_A26_traceroute_signature_ignored);
    RUN_TEST(test_A27_strict_accepts_unsigned_key_verification);

    printf("\n=== Group B: send-side signing policy ===\n");
    RUN_TEST(test_B1_local_broadcast_is_signed);
    RUN_TEST(test_B2_local_unicast_not_signed);
    RUN_TEST(test_B3_local_oversized_broadcast_not_signed);
    RUN_TEST(test_B4_all_broadcast_sizes_deliverable_no_deadband);
    RUN_TEST(test_B5_preset_signature_on_local_packet_cleared);
    RUN_TEST(test_B6_rich_shape_sweep_no_deadband);
    RUN_TEST(test_B7_infrastructure_port_signing_matrix);
    RUN_TEST(test_B8_licensed_broadcast_and_unicast_are_signed);
    RUN_TEST(test_B9_licensed_unicast_never_uses_pki_encryption);
    RUN_TEST(test_B10_licensed_oversized_unicast_remains_unsigned);
    RUN_TEST(test_B11_normal_unicast_still_uses_pki);
    RUN_TEST(test_B12_licensed_receiver_does_not_decrypt_pki);
    RUN_TEST(test_B13_licensed_port_and_destination_signing_matrix);
    RUN_TEST(test_B14_ack_with_no_usable_channel_falls_back_to_pkc);
    RUN_TEST(test_B15_ack_with_no_channel_and_no_key_still_fails);
    RUN_TEST(test_B16_non_ack_on_unusable_channel_still_fails);
    RUN_TEST(test_B17_ack_on_a_usable_channel_stays_on_the_channel);
    RUN_TEST(test_B18_compatible_does_not_sign);
    RUN_TEST(test_B19_aead_channel_broadcast_not_signed);
    RUN_TEST(test_B20_licensed_compatible_does_not_sign);
    RUN_TEST(test_B21_unicast_nodeinfo_signing_follows_policy);
    RUN_TEST(test_B22_traceroute_never_signed);
    RUN_TEST(test_B23_unicast_position_signing_follows_policy);
    RUN_TEST(test_B24_licensed_ack_carries_proof_not_signature);

    printf("\n=== Group C: routing pipeline authentication ordering ===\n");
    RUN_TEST(test_C1_invalid_first_copy_does_not_poison_valid_same_id);
    RUN_TEST(test_C2_invalid_ordinary_duplicate_has_no_cancel_or_delivery_effects);
    RUN_TEST(test_C3_invalid_repeated_packet_cannot_ack_or_change_retry_state);
    RUN_TEST(test_C4_invalid_fallback_packet_cannot_relay);
    RUN_TEST(test_C5_invalid_upgrade_cannot_remove_pending_valid_send);
    RUN_TEST(test_C6_opaque_unknown_channel_is_relay_only);
    RUN_TEST(test_C7_strict_rejects_unsigned_decoded_simradio_ingress);
    RUN_TEST(test_C8_trusted_local_decoded_delivery_is_not_filtered);
    RUN_TEST(test_C9_known_channel_malformed_plaintext_has_no_pipeline_effects);
    RUN_TEST(test_C10_legacy_channel_dm_failure_has_no_pipeline_effects);
    RUN_TEST(test_C11_malformed_pki_plaintext_has_no_pipeline_effects);
    RUN_TEST(test_C12_exact_authenticated_replay_reuses_verdict_without_collision_bypass);
    RUN_TEST(test_C13_failed_initial_reliable_send_does_not_retry);
    RUN_TEST(test_C14_duty_cycle_limited_reliable_send_remains_pending);
    RUN_TEST(test_C15_reliable_unicast_tracks_five_total_attempts);
    RUN_TEST(test_C16_reliable_broadcast_keeps_three_total_attempts);
    RUN_TEST(test_C17_colliding_channel_hash_foreign_broadcast_is_relay_only);
    RUN_TEST(test_C18_inbound_ack_proof_status_is_cleared_before_modules_and_phone);
    RUN_TEST(test_C19_proven_ack_reaches_phone_as_valid);
    RUN_TEST(test_C20_opaque_pki_dm_is_uplinked_to_mqtt_once);
    RUN_TEST(test_C21_overheard_nodeinfo_reply_marks_sender_heard);
    RUN_TEST(test_C22_skipped_neighborinfo_still_marks_sender_heard);
    RUN_TEST(test_C23_pki_dm_from_unknown_key_is_answered_with_pki_unknown_pubkey);
    RUN_TEST(test_C24_pki_dm_decrypts_once_the_senders_key_is_known);
    RUN_TEST(test_C25_unknown_pubkey_answer_keeps_text_dm_pending_and_retries_it);
    RUN_TEST(test_C26_second_unknown_pubkey_answer_is_final);
    RUN_TEST(test_C27_unknown_pubkey_retry_is_for_text_from_the_addressee_only);
    RUN_TEST(test_C28_unknown_pubkey_answer_is_final_when_no_retry_could_succeed);
    RUN_TEST(test_C29_unanswered_retry_fails_the_send_for_the_clients_id);
    RUN_TEST(test_C30_refused_packet_does_not_count_as_seen);
    RUN_TEST(test_C31_recent_nodeinfo_broadcast_does_not_hold_back_the_one_a_refusal_asks_for);
    RUN_TEST(test_C32_only_the_refusal_that_arms_a_retry_beats_the_nodeinfo_interval);
    RUN_TEST(test_C33_own_max_retransmit_for_a_retried_send_reaches_the_phone);
    RUN_TEST(test_C34_answers_to_a_settled_retry_are_still_its_own);
    RUN_TEST(test_C35_own_nak_under_the_retry_id_is_reported_for_the_clients_id);
    RUN_TEST(test_C36_held_back_nodeinfo_leaves_the_waiting_one_alone);
    RUN_TEST(test_C37_settled_retries_live_their_whole_lifetime_and_are_never_pushed_out);
    RUN_TEST(test_C38_nodeinfo_a_retry_waits_on_takes_the_retrys_priority);
    RUN_TEST(test_C39_implicit_ack_for_a_pending_retry_is_reported_for_the_clients_id);
    RUN_TEST(test_C40_nodeinfo_queued_for_another_node_is_left_alone);
    RUN_TEST(test_C42_retry_waits_while_a_nodeinfo_for_its_addressee_is_still_queued);
    RUN_TEST(test_C43_retry_waits_for_its_own_nodeinfo_among_others);
    RUN_TEST(test_C44_many_sends_for_another_peer_do_not_hide_a_waiting_nodeinfo);
    RUN_TEST(test_C45_as_many_waiting_nodeinfos_as_the_queue_holds);
    printf("\n=== Group N: NodeInfoModule authentication ===\n");
    RUN_TEST(test_N1_unsigned_nodeinfo_from_signer_dropped);
    RUN_TEST(test_N2_signed_nodeinfo_from_signer_not_dropped);
    RUN_TEST(test_N3_unsigned_nodeinfo_from_nonsigner_not_dropped);
    RUN_TEST(test_N12_compatible_unsigned_nodeinfo_from_signer_not_dropped);
    RUN_TEST(test_N13_unsigned_nodeinfo_from_signer_on_aead_channel_not_dropped);
    RUN_TEST(test_N5_unsigned_unicast_nodeinfo_from_signer_does_not_change_name);
    RUN_TEST(test_N6_signed_unicast_nodeinfo_from_signer_changes_name);
    RUN_TEST(test_N7_unsigned_unicast_nodeinfo_from_nonsigner_changes_name);
    RUN_TEST(test_N8_second_request_inside_the_window_is_suppressed);
    RUN_TEST(test_N9_request_after_the_window_is_answered);
    RUN_TEST(test_N10_stale_stamp_does_not_alias_after_a_full_wrap);
    RUN_TEST(test_N11_window_still_applies_across_the_wrap);

    printf("\n=== Group L: licensed identity and plaintext signing ===\n");
    RUN_TEST(test_L1_licensed_nodeinfo_publishes_public_key);
    RUN_TEST(test_L2_licensed_identity_key_is_generated_and_preserved);
    RUN_TEST(test_L3_factory_config_reset_preserves_valid_identity_private_key);
    RUN_TEST(test_L4_licensed_low_entropy_identity_is_regenerated);

    printf("\n=== Group E: decoded-ingress policy ===\n");
    RUN_TEST(test_E1_decoded_unsigned_broadcast_from_signer_accepted);
    RUN_TEST(test_E2_decoded_unsigned_broadcast_from_nonsigner_accepted);
    RUN_TEST(test_E3_decoded_valid_signature_verified_and_learns_signer);
    RUN_TEST(test_E4_decoded_bad_signature_dropped);
    RUN_TEST(test_E6_decoded_unsigned_unicast_from_signer_accepted);
    RUN_TEST(test_E8_decoded_partial_signature_from_signer_dropped);
    RUN_TEST(test_E9_decoded_partial_signature_from_nonsigner_dropped);
    RUN_TEST(test_E14_decoded_signed_reply_retargeted_reply_id_dropped);
    RUN_TEST(test_E15_decoded_signed_response_retargeted_request_id_dropped);
    RUN_TEST(test_E17_decoded_signed_reaction_emoji_flag_flip_dropped);
    RUN_TEST(test_E18_decoded_signed_broadcast_bitfield_tamper_dropped);
    RUN_TEST(test_E19_decoded_signed_broadcast_readdressed_as_dm_dropped);

    const int result = UNITY_END();
    airTime = savedAirTime;
    nodeStatus = savedNodeStatus;
    exit(result);
}

void loop() {}

#else // XEdDSA or PKI excluded

void setUp(void) {}
void tearDown(void) {}
void setup()
{
    initializeTestEnvironment();
    UNITY_BEGIN();
    exit(UNITY_END());
}
void loop() {}

#endif
