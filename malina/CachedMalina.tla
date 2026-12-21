---------------------------- MODULE CachedMalina ----------------------------
(***************************************************************************)
(* One open Malina pool, one successfully loaded ID, TTL disabled. No      *)
(* pressure, invalidation, shutdown or explicit Unload. Only a native      *)
(* error can close the handle. Check a later same-ID cache lookup, not     *)
(* singleflight, replacement, status reporting or reservation accounting.  *)
(***************************************************************************)
EXTENDS Malina

VARIABLES
    \* @type: Bool;
    cached,   \* membership in the engine cache, independent of Malina.closed
    \* @type: {hit: Bool, ready: Bool};
    lookup    \* result and handle readiness at the same lookup

CacheTypeOK ==
    /\ cached \in BOOLEAN
    /\ lookup \in [hit : BOOLEAN, ready : BOOLEAN]

Begin ==
    /\ Init
    /\ cached = FALSE
    /\ lookup = [hit |-> FALSE, ready |-> FALSE]

\* sdk/pool/engine/pool.go: storeLoaded publishes the new handle. The first
\* caller can now use it. No other model can displace it in this scenario.
StoreLoaded ==
    /\ ~cached
    /\ cached' = TRUE
    /\ UNCHANGED <<vars, lookup>>

\* sdk/malina/malina.go: poison stops workers, which unload their own
\* backends. Neither the workers nor the close of m.done notify the pool.
HandleStep ==
    \/ \E r \in Requests :
          \/ Call(r) \/ RequestStep(r) \/ Cancel(r)
          \/ \E w \in Workers : Handoff(r, w)
    \/ \E w \in Workers : WorkerStep(w)
    \/ DoneClose

\* sdk/malina/pool/pool.go: AcquireModel delegates to engine.Acquire
\* (sdk/pool/engine/acquire.go). GetEntry decides the fast-path hit. Ready
\* is an observation for the contract, not a check performed by Acquire.
\* Let submit return and, if the handle stopped, all cleanup finish first.
Lookup ==
    /\ \A r \in Requests : pc[r] = "idle"
    /\ ~closed \/ doneClosed
    /\ lookup' = [hit |-> cached, ready |-> ~closed]
    /\ UNCHANGED <<vars, cached>>

Step ==
    \/ StoreLoaded
    \/ cached /\ HandleStep /\ UNCHANGED <<cached, lookup>>
    \/ Lookup

\* A successful hit must not hand out an already unusable handle. It is
\* not a lease (manual 20.5.2): later closure cannot invalidate a prior hit.
NoDeadHit == lookup.hit => lookup.ready
=============================================================================
