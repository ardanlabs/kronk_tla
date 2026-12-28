--------------------------- MODULE SharedBudget ---------------------------
\* sdk/pool/engine/eviction.go: refine PoolEngine.PickVictim at a cap hit.
\* One active resident fills the local pool. A second pool can reserve RAM
\* through the same resman.Manager, but its entries cannot be evicted here.
\* Start in evictOneIdle after tryReserveSlot fails. No other local loads,
\* new streams, TTL, shutdown or unload failures. The local slot stays full
\* until eviction, so the hasRoom recheck under ticketsMu never returns early.
EXTENDS Integers

CONSTANTS
    \* @type: Int;
    Budget,
    \* @type: Int;
    Resident,
    \* @type: Int;
    Incoming,
    \* @type: Int;
    Foreign

ASSUME /\ Resident > 0 /\ Incoming > 0 /\ Foreign > 0
       /\ Resident + Incoming <= Budget
       /\ Resident + Foreign <= Budget

VARIABLES
    \* @type: Str;
    pc,
    \* @type: Int;
    other,       \* RAM reserved by the second pool
    \* @type: Bool;
    active,
    \* @type: Bool;
    feasibleIdle \* history: was the resident ever idle while eviction could help?

vars == <<pc, other, active, feasibleIdle>>

Init ==
    /\ pc = "scan"
    /\ other = 0
    /\ active = TRUE
    /\ feasibleIdle = FALSE

\* Manager.Reserve holds only the manager's lock across the budget update.
ReserveForeign ==
    /\ pc \notin {"busy", "evicted"}
    /\ other = 0
    /\ other' = Foreign
    /\ UNCHANGED <<pc, active, feasibleIdle>>

\* Last request releases admission. Foreign pressure only increases here,
\* so this is the first and best chance to fit after reclaiming Resident.
ReleaseAdmission ==
    /\ pc \notin {"busy", "evicted"}
    /\ active
    /\ active' = FALSE
    /\ feasibleIdle' = (other + Incoming <= Budget)
    /\ UNCHANGED <<pc, other>>

\* evictOneIdle: the cache.Coldest loop reads ActiveStreams once. A busy
\* resident leaves the idle list empty, and selectEvictionVictim returns
\* ErrServerBusy for an empty list whatever the balances are.
ScanIdle ==
    /\ pc = "scan"
    /\ pc' = IF active THEN "busy" ELSE "probe"
    /\ UNCHANGED <<other, active, feasibleIdle>>

\* evictOneIdle, at the first idle entry: ReclaimCandidate(req, nil) holds
\* only the manager's lock, after the ActiveStreams read. If the load fits
\* beside every reservation the item cap is the sole limit and this entry
\* is the victim. Otherwise it joins the idle list for the selection.
ReclaimCandidate ==
    /\ pc = "probe"
    /\ pc' = IF Resident + other + Incoming <= Budget THEN "victim" ELSE "select"
    /\ UNCHANGED <<other, active, feasibleIdle>>

\* selectEvictionVictim: ReclaimCandidate(req, idle) uses current balances.
\* Releasing the resident must make room, or the caller gets ErrServerBusy.
SelectVictim ==
    /\ pc = "select"
    /\ pc' = IF other + Incoming <= Budget THEN "victim" ELSE "busy"
    /\ UNCHANGED <<other, active, feasibleIdle>>

\* InvalidateSync and the callback's idle recheck through successful unload.
\* After selection no new admission can intervene in this scenario, and
\* the callback does not consult the budget. Stop before the load retries.
Evict ==
    /\ pc = "victim" /\ ~active
    /\ pc' = "evicted"
    /\ UNCHANGED <<other, active, feasibleIdle>>

Next ==
    \/ ReserveForeign \/ ReleaseAdmission \/ ScanIdle \/ ReclaimCandidate \/ SelectVictim \/ Evict
    \/ pc \in {"busy", "evicted"} /\ UNCHANGED vars

\* Manual 20.5.2. Don't blame an eviction for pressure arriving after a
\* valid choice. Fail only if there was never a feasible idle victim.
UsefulEviction == pc = "evicted" => feasibleIdle
=============================================================================
