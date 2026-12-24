---------------------------- MODULE CachedMalina ----------------------------
(***************************************************************************)
(* One open Malina pool, one successfully loaded ID, TTL disabled. Check  *)
(* AcquireModel against worker failure and invalidation, including failed *)
(* eviction. Existing callers keep their handle throughout. Stop tracking *)
(* this ID at successful retirement: replacement loads, waiter counts,     *)
(* cancellation of Acquire and reservation accounting belong to pool.     *)
(***************************************************************************)
EXTENDS Malina

VARIABLES
    \* @type: Str;
    entry,    \* one handle's lifecycle, independent of Malina.closed
    \* @type: Str;
    phase,    \* Acquire: fast path, singleflight lookup, result delivery
    \* @type: {hit: Bool, ready: Bool};
    lookup    \* result and handle readiness at the same lookup

CacheTypeOK ==
    /\ entry \in {"new", "cached", "evicting", "retired"}
    /\ phase \in {"fast", "flight", "deliver"}
    /\ lookup \in [hit : BOOLEAN, ready : BOOLEAN]

Begin ==
    /\ Init
    /\ entry = "new"
    /\ phase = "fast"
    /\ lookup = [hit |-> FALSE, ready |-> FALSE]

\* sdk/pool/engine/pool.go: storeLoaded publishes the handle. A second
\* caller can miss before publication and check again inside the flight.
StoreLoaded ==
    /\ entry = "new"
    /\ entry' = "cached"
    /\ UNCHANGED <<vars, phase, lookup>>

\* sdk/pool/engine/acquire.go: handleReady calls Malina.Ready (closedError
\* under m.mu). Observe a hit at that check, not at return. With no new
\* handle, removal between GetEntry and Ready can only turn a ready hit
\* into a miss or leave it valid as of the earlier GetEntry.
HandleReady == ~closed

\* Both fast GetEntry and post-flight GetEntryQuietly check readiness.
\* A delivery miss may retry once. Subsequent attempts stand for new calls.
Lookup ==
    /\ phase \in {"fast", "deliver"}
    /\ IF entry = "cached" /\ HandleReady
       THEN /\ lookup' = [hit |-> TRUE, ready |-> ~closed]
            /\ phase' = "fast"
       ELSE /\ lookup' = [hit |-> FALSE, ready |-> ~closed]
            /\ phase' = "flight"
    /\ UNCHANGED <<vars, entry>>

\* The flight rechecks GetIfPresent. A closed handle triggers InvalidateSync,
\* never delivery. A miss with a live ticket waits for eviction. Once this
\* handle is retired, or retirement fails, another call can start afresh.
Flight ==
    /\ phase = "flight"
    /\ entry = "cached"
    /\ IF HandleReady
       THEN /\ phase' = "deliver"
            /\ UNCHANGED entry
       ELSE /\ entry' = "evicting"
            /\ phase' = "fast"
    /\ UNCHANGED <<vars, lookup>>

\* Explicit invalidation also removes the entry before the callback starts.
Invalidate ==
    /\ entry = "cached"
    /\ entry' = "evicting"
    /\ UNCHANGED <<vars, phase, lookup>>

\* sdk/pool/engine/eviction.go: eviction and restoreAfterFailedEviction.
\* Merge return and restoration: until cache.Set the entry is still absent,
\* and the callback owns this handle's only unload. Worker cleanup can run
\* either side of restoration, even after the five-second timeout.
Evict ==
    /\ entry = "evicting"
    /\ UNCHANGED <<phase, lookup>>
    /\ \/ /\ EvictRead \/ (sawIdle /\ UnloadCall) \/ UnloadDeadline
          /\ UNCHANGED entry
       \/ /\ \/ upc = "idle" /\ ~sawIdle /\ active > 0 /\ UNCHANGED vars
             \/ EvictBusy \/ UnloadTimeout
          /\ entry' = "cached"
       \/ /\ UnloadDone
          /\ entry' = "retired"

Step ==
    \/ StoreLoaded
    \* Neither poison nor worker cleanup notifies the pool.
    \/ entry # "new" /\ HandleStep /\ UNCHANGED <<entry, phase, lookup>>
    \/ Lookup \/ Flight \/ Invalidate \/ Evict

RetireOnlyAfterCleanup == entry = "retired" => doneClosed /\ ures = "ok"

\* A successful hit must not hand out an already unusable handle. It is
\* not a lease (manual 20.5.2): later closure cannot invalidate a prior hit.
NoDeadHit == lookup.hit => lookup.ready
=============================================================================
