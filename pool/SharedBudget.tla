--------------------------- MODULE SharedBudget ---------------------------
\* sdk/pool/engine/eviction.go: refine PoolEngine.PickVictim at a cap hit.
\* One active resident fills the local pool. A second pool can reserve RAM
\* through the same resman.Manager, but its entries cannot be evicted here.
\* Start after tryReserveSlot fails. No other local loads, new streams, TTL,
\* shutdown or unload failures. The local slot stays full until eviction.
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
    \* @type: Bool;
    capOnly,
    \* @type: Int;
    other,       \* RAM reserved by the second pool
    \* @type: Bool;
    active,
    \* @type: Bool;
    feasibleIdle \* history: was the resident ever idle while eviction could help?

vars == <<pc, capOnly, other, active, feasibleIdle>>

Init ==
    /\ pc = "cap"
    /\ capOnly = FALSE
    /\ other = 0
    /\ active = TRUE
    /\ feasibleIdle = FALSE

\* Manager.Reserve holds only the manager's lock across the budget update.
ReserveForeign ==
    /\ pc \notin {"busy", "evicted"}
    /\ other = 0
    /\ other' = Foreign
    /\ UNCHANGED <<pc, capOnly, active, feasibleIdle>>

\* Last request releases admission. Foreign pressure only increases here,
\* so this is the first and best chance to fit after reclaiming Resident.
ReleaseAdmission ==
    /\ pc \notin {"busy", "evicted"}
    /\ active
    /\ active' = FALSE
    /\ feasibleIdle' = (other + Incoming <= Budget)
    /\ UNCHANGED <<pc, capOnly, other>>

\* evictOneIdle: ReclaimCandidate(req, nil) unlocks before cache.Coldest.
CheckCapOnly ==
    /\ pc = "cap"
    /\ capOnly' = (Resident + other + Incoming <= Budget)
    /\ pc' = "scan"
    /\ UNCHANGED <<other, active, feasibleIdle>>

\* ActiveStreams is read once during the scan. With no idle entry the
\* selection returns busy. The fast path skips selectEvictionVictim.
ScanIdle ==
    /\ pc = "scan"
    /\ pc' = IF active THEN "busy" ELSE IF capOnly THEN "victim" ELSE "select"
    /\ UNCHANGED <<capOnly, other, active, feasibleIdle>>

\* selectEvictionVictim: ReclaimCandidate(req, idle) uses current balances.
SelectVictim ==
    /\ pc = "select"
    /\ pc' = IF other + Incoming <= Budget THEN "victim" ELSE "busy"
    /\ UNCHANGED <<capOnly, other, active, feasibleIdle>>

\* InvalidateSync and the callback's idle recheck through successful unload.
\* After selection no new admission can intervene in this scenario, and
\* the callback does not consult the budget. Stop before the load retries.
Evict ==
    /\ pc = "victim" /\ ~active
    /\ pc' = "evicted"
    /\ UNCHANGED <<capOnly, other, active, feasibleIdle>>

Next ==
    \/ ReserveForeign \/ ReleaseAdmission \/ CheckCapOnly \/ ScanIdle \/ SelectVictim \/ Evict
    \/ pc \in {"busy", "evicted"} /\ UNCHANGED vars

\* Manual 20.5.2. Don't blame an eviction for pressure arriving after a
\* valid choice. Fail only if there was never a feasible idle victim.
UsefulEviction == pc = "evicted" => feasibleIdle
=============================================================================
