----------------------------- MODULE LateJoin -----------------------------
\* sdk/pool/engine: a second Acquire starts after InvalidateSync succeeds
\* for the first load. No admission, shutdown, cancellation or load failures.
\* PoolEngine.Store normally hides the gap between publishing the handle
\* and returning it to singleflight. Keep the flight open across that gap.
EXTENDS MCPoolEngine

CONSTANTS
    \* @type: Str;
    First,
    \* @type: Str;
    Second,
    \* @type: Str;
    K
ASSUME /\ Clients = {First, Second} /\ First # Second
       /\ Keys = {K}
       /\ ~NativeUnloadCanFail

VARIABLE
    \* @type: Str;
    phase

Initial == Init /\ phase = "cold"

\* Take the normal success path up to, but not including, Store.
ColdLoad ==
    /\ phase = "cold" /\ pc[First] # "store"
    /\ Start(First, K) \/ ClientStep(First)
    /\ pc'[First] # "idle"
    /\ UNCHANGED phase

\* acquire.go: Acquire can pause at the cache-set log after storeLoaded
\* releases both locks. First still owns the flight and its return value.
Publish ==
    /\ phase = "cold"
    /\ StoreLoaded(First)
    /\ phase' = "published"
    /\ UNCHANGED <<pc, stale, lastErr, leader, watch>>

\* pool.go: releaseTicket closes done. Let InvalidateSync return as soon
\* as this happens, before Second can even start its cache lookup.
Retire ==
    /\ phase = "published"
    /\ \/ (Invalidate(K) \/ EvictRun(K)) /\ UNCHANGED phase
       \/ EvictRelease(K) /\ phase' = "retired"

\* x/sync v0.25.0 singleflight.Group.DoChan joins until doCall removes
\* the flight. If Broadcast wins, Second can instead load a replacement.
LateAcquire ==
    /\ phase = "retired" /\ pc[Second] # "have"
    /\ Start(Second, K) \/ ClientStep(Second)
    /\ pc'[Second] # "idle"
    /\ UNCHANGED phase

\* doCall removes the flight and sends the original result under g.mu.
\* MarkStale only sees clients already holding a result, so record here
\* if the pending result was unloaded before anyone received it.
Broadcast ==
    /\ phase # "cold" /\ pc[First] = "store"
    /\ Deliver(First, TRUE, "none", live[K] = 0)
    /\ UNCHANGED <<phase, poolVars, active, key, victim, shut, spc>>

Step == ColdLoad \/ Publish \/ Retire \/ LateAcquire \/ Broadcast

\* This is not a lease requirement for First. Only Second started after
\* retirement. With one invalidation and no overlapping same-key loads,
\* only a replacement can be live when Second gets its answer.
NoRetiredResult == pc[Second] = "have" => live[K] > 0
=============================================================================
