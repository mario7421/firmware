#pragma once
#include "ProtobufModule.h"
#include <map>

/**
 * NodeInfo module for sending/receiving NodeInfos into the mesh
 */
class NodeInfoModule : public ProtobufModule<meshtastic_User>, private concurrency::OSThread
{
    /// The id of the last packet we sent, to allow us to cancel it if we make something fresher
    PacketId prevPacketId = 0;
    NodeNum prevPacketDest = NODENUM_BROADCAST; // where prevPacketId was going
    /** The NodeInfos we queued that may still be waiting to go out: isQueuedFor() asks the transmit queue about
     * them. A slot is reused once its NodeInfo has left the queue. */
    struct QueuedNodeInfo {
        NodeNum dest = NODENUM_BROADCAST;
        PacketId id = 0;
    };
    // One per packet the transmit queue can hold (MAX_TX_QUEUE): no more of our NodeInfos can be waiting at once, so
    // a waiting one is never pushed out of the record.
    static constexpr uint8_t QUEUED_NODEINFOS = 16;
    QueuedNodeInfo queuedNodeInfos[QUEUED_NODEINFOS] = {};
    uint8_t queuedNodeInfoNext = 0;

    uint32_t currentGeneration = 0;

  public:
    /** Constructor
     * name is for debugging output
     */
    NodeInfoModule();

    /**
     * Send our NodeInfo into the mesh. True only when a packet was handed to the router.
     */
    bool sendOurNodeInfo(NodeNum dest = NODENUM_BROADCAST, bool wantReplies = false, uint8_t channel = 0,
                         bool _shorterTimeout = false);
    /** Whether our last NodeInfo is for this node and still waiting to go out. */
    bool isQueuedFor(NodeNum dest) const;
    /**
     * Our NodeInfo to one peer that just reported holding no key of ours. Unlike the routine send it is not held
     * back because we announced ourselves a moment ago, which that peer evidently missed. It travels at least at the
     * given priority: that of the send whose retry waits on it.
     */
    bool sendOurNodeInfoToPeerWithoutKey(NodeNum dest, uint8_t channel,
                                         meshtastic_MeshPacket_Priority priority = meshtastic_MeshPacket_Priority_UNSET);

    /**
     * Schedule an immediate NodeInfo periodic check.
     * Used when external conditions change (for example time source quality).
     */
    void triggerImmediateNodeInfoCheck();

#ifdef PIO_UNIT_TESTING
    /// Test-only reads of the routine-broadcast countdown a send re-arms. concurrency::OSThread is a
    /// private base, so only this class can reach it - a test shim cannot.
    unsigned long broadcastCountdownMsForTests() const { return interval; }
    void armBroadcastCountdownForTests(unsigned long ms) { setIntervalFromNow(ms); }
    /// The deadline the scheduler actually reads. interval alone cannot tell a deadline moved to
    /// now from one recomputed off a stale last_run, which is the regression worth catching.
    unsigned long broadcastDeadlineMsForTests() const { return _cached_next_run; }
    /// Pretend the periodic thread last ran ageMs ago, so those two deadlines differ by ageMs.
    void ageLastRunForTests(unsigned long ageMs) { runned(millis() - ageMs); }
#endif

  protected:
    /** Called to handle a particular incoming message

    @return true if you've guaranteed you've handled this message and no other handlers should be considered for it
    */
    virtual bool handleReceivedProtobuf(const meshtastic_MeshPacket &mp, meshtastic_User *p) override;

    /** Messages can be received that have the want_response bit set.  If set, this callback will be invoked
     * so that subclasses can (optionally) send a response back to the original sender.  */
    virtual meshtastic_MeshPacket *allocReply() override;

    /** Does our periodic broadcast */
    virtual int32_t runOnce() override;

  private:
    bool shorterTimeout = false;
    /// Set across the sendOurNodeInfo() call made by sendOurNodeInfoToPeerWithoutKey().
    bool bypassThrottleOnce = false;
    /// Priority of the send whose retry waits on this NodeInfo: it travels no slower than that send.
    meshtastic_MeshPacket_Priority retryPriority = meshtastic_MeshPacket_Priority_UNSET;
    /// Set across sendOurNodeInfo()'s own allocReply(), so the transmit stamp waits for an accepted send.
    bool deferHistoryStamp = false;
    bool suppressReplyForCurrentRequest = false;
    /// Sender -> uptime seconds (Time::getUptimeSecs()) at our last reply. Seconds, not millis:
    /// the suppression window is hours wide. See handleReceivedProtobuf().
    std::map<NodeNum, uint32_t> lastNodeInfoSeen;

    void pruneLastNodeInfoCache();
};

extern NodeInfoModule *nodeInfoModule;
