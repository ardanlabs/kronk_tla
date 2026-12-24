----------------------------- MODULE LateJoin -----------------------------
\* sdk/pool/engine: a second Acquire starts after InvalidateSync succeeds
\* for the first load. No admission, shutdown, cancellation or load failures.
\* Race completion of the first singleflight against retirement and the
\* second lookup. Both callers may then compete to lead the retry.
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

\* The loader succeeds, including on replacement. Do not filter out
\* results of the item check, singleflight or the caller's cache recheck.
Advance(c) ==
    \/ Join(c) \/ Begin(c) \/ Snapshot(c) \/ Look(c)
    \/ TryReserveSlot(c) \/ Reserve(c) \/ PickVictim(c)
    \/ Load(c) /\ pc'[c] = "store"

ColdLoad ==
    /\ phase = "cold"
    /\ Start(First, K) \/ Advance(First)
    /\ UNCHANGED phase

\* acquire.go: Acquire can pause at the cache-set log after storeLoaded
\* releases both locks. First still owns the flight and its return value.
Publish ==
    /\ phase = "cold"
    /\ Store(First)
    /\ phase' = "published"

\* First may finish before invalidation; in that case its result is not
\* a lease. Otherwise pause its final lookup until InvalidateSync returns.
Retire ==
    \/ /\ phase = "published"
       /\ \/ Recheck(First) /\ UNCHANGED phase
          \/ Invalidate(K) /\ phase' = IF pc[First] = "have" THEN "early" ELSE "pending"
    \/ /\ phase \in {"early", "pending"}
       /\ \/ (EvictRun(K) \/ EvictFinish(K)) /\ UNCHANGED phase
          \/ EvictRelease(K) /\ phase' = IF phase = "early" THEN "delivered" ELSE "retired"

\* x/sync v0.25.0 singleflight.Group.DoChan joins until doCall removes
\* the flight. If Complete wins, Second can instead load a replacement.
LateAcquire ==
    /\ phase \in {"delivered", "retired"}
    /\ \/ Start(Second, K)
       \/ \E c \in Clients : Recheck(c) \/ Advance(c) \/ Store(c)
    /\ UNCHANGED phase

Broadcast ==
    /\ \E c \in Clients : Complete(c)
    /\ UNCHANGED phase

Done == (\A c \in Clients : pc[c] = "have") /\ UNCHANGED <<vars, phase>>

Step == ColdLoad \/ Publish \/ Retire \/ LateAcquire \/ Broadcast \/ Done

\* Check the handle as well as the key: another caller may have loaded a
\* replacement. Even a lone First must recheck after the old flight ends.
NoRetiredResult ==
    /\ pc[Second] = "have" => live[K] > 0 /\ ~stale[Second]
    /\ phase = "retired" /\ pc[First] = "have" => live[K] > 0 /\ ~stale[First]

\* With no second invalidation or load error, the retry must suffice.
NoUnexpectedError == \A c \in Clients : lastErr[c] = "none"
=============================================================================
