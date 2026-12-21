---------------------------- MODULE ExpiryRace ----------------------------
\* sdk/pool/engine: New selects Otter's ExpiryAccessing for TTL > 0.
\* PoolEngine.Invalidate combines expiry and physical removal. Here cache
\* means lookup visibility only: maintenance can lag behind getNode's miss.
\* One node, no writes, shutdown or removal before the read's deadline CAS.
EXTENDS MCPoolEngine

CONSTANTS
    \* @type: Str;
    Reader,
    \* @type: Str;
    Caller,
    \* @type: Str;
    K
ASSUME /\ Clients = {Reader, Caller} /\ Reader # Caller
       /\ Keys = {K}

VARIABLE
    \* @type: Str;
    phase

Initial == Init /\ phase = "load"

LoadOne ==
    /\ phase = "load" /\ pc[Reader] # "have"
    /\ Start(Reader, K) \/ ClientStep(Reader)
    /\ pc'[Reader] \notin {"release", "failed"}
    /\ UNCHANGED phase

\* pool.go: GetExisting takes no lifecycleMu. At 119s of a 120s TTL,
\* Otter v2.4.0 cache_impl.go:calcExpiresAtAfterRead has checked the
\* clock and value identity, but has not yet moved the deadline to 239s.
CheckRead ==
    /\ phase = "load" /\ pc[Reader] = "have" /\ K \in cache
    /\ phase' = "checked"
    /\ UNCHANGED vars

\* Neither the clock nor CASExpiresAt changes the physical node's owner.
KeepNode ==
    UNCHANGED <<live, zombie, tickets, reserved, items, pending, rejected, active,
                evState, evErr, pc, key, victim, watch, stale, lastErr, retried, leader, shut, spc>>

\* Crossing 120s hides the node without queuing Pool.eviction.
Expire ==
    /\ phase = "checked" /\ phase' = "expired"
    /\ cache' = cache \ {K}
    /\ KeepNode

\* The CAS can succeed on either side of 120s: the deadline is unchanged.
\* deleteNodeFromMap then keeps the refreshed node, so done stays open.
Refresh ==
    /\ phase \in {"checked", "expired"} /\ phase' = "fresh"
    /\ cache' = cache \cup {K}
    /\ KeepNode

\* acquire.go: Acquire checks GetEntry, then snapshots the ticket before
\* GetIfPresent. Refresh may race either lookup. Stop at a hit or wait.
Acquire ==
    /\ phase \in {"expired", "fresh"}
    /\ \/ Start(Caller, K) \/ Join(Caller) \/ Begin(Caller)
       \/ Snapshot(Caller) \/ Look(Caller)
    /\ UNCHANGED phase

Step == LoadOne \/ CheckRead \/ Expire \/ Refresh \/ Acquire

\* Do not flag a transient wait for maintenance. After refresh a waiter
\* has no eviction to wake it; Go bounds this wait by maxEvictionWait
\* (60s, ErrServerBusy), shorter than the remaining TTL in this example.
FreshWait == phase = "fresh" => WatchedTicketIsLeaving
=============================================================================
