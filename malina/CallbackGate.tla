---------------------------- MODULE CallbackGate ----------------------------
(***************************************************************************)
(* One generation worker and a different, already loaded, idle Upscaler.   *)
(* A synchronous progress handler attempts Upscaler.Unload once per run.   *)
(* GenerationProgress (sdk/malina/model/model.go) forbids waiting on       *)
(* native work, even on another handle. Check that this call returns busy *)
(* without freeing the context. An independent caller can race it or retry *)
(* after generation. No other native operations or locks are modelled.     *)
(***************************************************************************)
EXTENDS Malina

ASSUME Cardinality(Workers) = 1

VARIABLES
    \* @type: Bool;
    shared,     \* withGeneration holds one nativeGate unit
    \* @type: Str;
    callback,   \* the inline handler, including its ErrUpscalerBusy return
    \* @type: Str;
    upscaler    \* the other handle's Unload, under its own mutex

gateVars == <<shared, callback, upscaler>>
allVars == <<vars, gateVars>>

\* sdk/malina/model/model.go: nativeGate is process-wide. With a single
\* generator, two represents MaxInt64: one shared unit leaves room for more
\* shared work, but not the all-units acquisition required by withNative.
Units == 2
FreeUnits == Units - (IF shared THEN 1 ELSE 0)
                   - (IF upscaler = "freeing" THEN Units ELSE 0)

GateTypeOK ==
    /\ shared \in BOOLEAN
    /\ callback \in {"idle", "calling", "checking", "busy"}
    /\ upscaler \in {"loaded", "checking", "freeing", "unloaded"}

GateOwnership ==
    /\ FreeUnits >= 0
    /\ shared => Running # {}
    /\ callback # "idle" => shared
    /\ callback = "checking" => upscaler = "checking"

BusyKeepsContext == callback = "busy" => upscaler \in {"loaded", "checking"}
CallbackReturns == callback = "calling" ~> callback = "busy"

Begin ==
    /\ Init
    /\ shared = FALSE
    /\ callback = "idle"
    /\ upscaler = "loaded"

\* Model.runGeneration: enter withGeneration after Malina.start. TryAcquire
\* does not queue an exclusive waiter. Stop cancels the wait for a unit.
Stopping(w) == bstop[w] \/ cancelled[wreq[w]]

EnterGeneration(w) ==
    /\ w \in Running
    /\ ~shared
    /\ ~Stopping(w)
    /\ FreeUnits >= 1
    /\ shared' = TRUE
    /\ UNCHANGED <<vars, callback>>

\* Release(1) on return. Cancellation before acquiring the gate skips the
\* native call. After entry Stop can signal cancellation, but cannot make
\* the native call return while a synchronous callback is still running.
EndGeneration(w) ==
    /\ w \in Running
    /\ callback \in {"idle", "busy"}
    /\ shared \/ Stopping(w)
    /\ WRunEnd(w)
    /\ ~shared => wpc'[w] = "send"
    /\ shared' = FALSE
    /\ callback' = "idle"

\* The worker's own Model.Unload takes and releases the entire gate in
\* WUnload. No other generator can run while this sole worker is exiting.
Work(w) ==
    /\ UNCHANGED upscaler
    /\ \/ EnterGeneration(w)
       \/ EndGeneration(w)
       \/ /\ w \notin Running
          /\ wpc[w] = "unload" => FreeUnits = Units
          /\ WorkerStep(w)
          /\ UNCHANGED <<shared, callback>>

\* runGeneration checks ctx and m.stop before calling progress. The binding
\* (malina v1.3.0, pkg/sd/progress.go: generationProgressTrampoline) invokes
\* the handler inline. Cancellation after this point cannot unwind it.
OnProgress ==
    /\ shared
    /\ callback = "idle"
    /\ upscaler # "unloaded"
    /\ \E w \in Running : ~Stopping(w)
    /\ callback' = "calling"
    /\ UNCHANGED <<vars, shared, upscaler>>

\* sdk/malina/model/upscaler.go: Upscaler.Unload first calls u.mu.TryLock.
\* Another caller holding the mutex means immediate ErrUpscalerBusy.
TryLock ==
    /\ upscaler = "loaded"
    /\ upscaler' = "checking"
    /\ UNCHANGED <<vars, shared>>

CallbackUnload ==
    /\ callback = "calling"
    /\ IF upscaler = "loaded"
       THEN TryLock /\ callback' = "checking"
       ELSE callback' = "busy" /\ UNCHANGED <<vars, shared, upscaler>>

\* nativeGate.TryAcquire(MaxInt64) never waits. Failure releases the mutex
\* without zeroing the context. The handler does not retry in this run.
TryAcquire ==
    /\ upscaler = "checking"
    /\ IF FreeUnits = Units
       THEN upscaler' = "freeing" /\ UNCHANGED callback
       ELSE /\ upscaler' = "loaded"
            /\ callback' = IF callback = "checking" THEN "busy" ELSE callback
    /\ UNCHANGED <<vars, shared>>

\* FreeUpscalerContext, release all units and return to the caller.
FreeOther ==
    /\ upscaler = "freeing"
    /\ upscaler' = "unloaded"
    /\ UNCHANGED <<vars, shared, callback>>

Transition ==
    \/ OnProgress \/ CallbackUnload
    \/ TryLock /\ UNCHANGED callback
    \/ TryAcquire \/ FreeOther
    \/ \E w \in Workers : Work(w)
    \/ /\ UNCHANGED gateVars
       /\ \/ \E r \in Requests :
                \/ Call(r) \/ RequestStep(r) \/ Cancel(r)
                \/ \E w \in Workers : Handoff(r, w)
          \/ DoneClose \/ UnloadCall \/ UnloadDeadline \/ UnloadDone \/ UnloadTimeout

\* As in Malina.Fairness, but progress is owed only for enabled work. Using
\* the base WorkerStep here would assume away a blocked synchronous call.
GateFairness ==
    /\ \A r \in Requests : WF_vars(RequestStep(r))
    /\ \A r \in Requests : SF_vars(\E w \in Workers : Handoff(r, w))
    /\ \A w \in Workers : WF_allVars(Work(w))
    /\ WF_vars(DoneClose)
    /\ WF_vars(UnloadDone \/ UnloadTimeout)
    /\ WF_allVars(CallbackUnload)
    /\ WF_allVars(TryAcquire \/ FreeOther)

Run ==
    /\ Begin
    /\ [][Transition]_allVars
    /\ GateFairness
=============================================================================
