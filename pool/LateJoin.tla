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

\* pool.go: releaseTicket closes done. Let InvalidateSync return as soon
\* as this happens, before Second can even start its cache lookup.
Retire ==
    /\ phase = "published"
    /\ \/ (Invalidate(K) \/ EvictRun(K)) /\ UNCHANGED phase
       \/ EvictRelease(K) /\ phase' = "retired"

\* x/sync v0.25.0 singleflight.Group.DoChan joins until doCall removes
\* the flight. If Complete wins, Second can instead load a replacement.
LateAcquire ==
    /\ phase = "retired"
    /\ \/ Start(Second, K)
       \/ \E c \in Clients : Recheck(c) \/ Advance(c) \/ Store(c)
    /\ UNCHANGED phase

Broadcast ==
    /\ \E c \in Clients : Complete(c)
    /\ UNCHANGED phase

Step == ColdLoad \/ Publish \/ Retire \/ LateAcquire \/ Broadcast

\* This is not a lease requirement for First. Only Second started after
\* retirement. First can load a replacement while Second still holds the
\* original result, so check the handle Second returns as well as the key.
NoRetiredResult == pc[Second] = "have" => live[K] > 0 /\ ~stale[Second]

\* With no second invalidation or load error, the retry must suffice.
NoUnexpectedError == \A c \in Clients : lastErr[c] = "none"
=============================================================================
