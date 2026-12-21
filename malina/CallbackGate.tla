---------------------------- MODULE CallbackGate ----------------------------
(***************************************************************************)
(* One generation worker and a different, already loaded, idle Upscaler.   *)
(* A request-local SDK progress handler calls Upscaler.Unload once. It     *)
(* does not panic or reenter the generating model (GenerationProgress,     *)
(* sdk/malina/model/model.go). We interpret that restriction as applying   *)
(* to the generating context, not every handle in the process. No server   *)
(* handler, same-context recursion or unrelated locks are assumed.         *)
(***************************************************************************)
EXTENDS Malina

ASSUME Cardinality(Workers) = 1

VARIABLES
    shared,     \* withGeneration holds one nativeGate unit
    callback,   \* native code is waiting for the synchronous handler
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
    /\ callback \in BOOLEAN
    /\ upscaler \in {"loaded", "waiting", "freeing", "unloaded"}

GateOwnership ==
    /\ FreeUnits >= 0
    /\ shared => Running # {}
    /\ callback => shared

Begin ==
    /\ Init
    /\ shared = FALSE
    /\ callback = FALSE
    /\ upscaler = "loaded"

\* Model.runGeneration: enter withGeneration after Malina.start. An older
\* exclusive waiter cannot be bypassed. Stop cancels the wait for a unit.
Stopping(w) == bstop[w] \/ cancelled[wreq[w]]

EnterGeneration(w) ==
    /\ w \in Running
    /\ ~shared
    /\ ~Stopping(w)
    /\ upscaler # "waiting"
    /\ FreeUnits >= 1
    /\ shared' = TRUE
    /\ UNCHANGED vars

\* Release(1) on return. Cancellation before acquiring the gate skips the
\* native call. After entry Stop can signal cancellation, but cannot make
\* the native call return while a synchronous callback is still running.
EndGeneration(w) ==
    /\ w \in Running
    /\ ~callback
    /\ shared \/ Stopping(w)
    /\ WRunEnd(w)
    /\ ~shared => wpc'[w] = "send"
    /\ shared' = FALSE

\* The worker's own Model.Unload takes and releases the entire gate in
\* WUnload. No other generator can run while this sole worker is exiting.
Work(w) ==
    /\ UNCHANGED <<callback, upscaler>>
    /\ \/ EnterGeneration(w)
       \/ EndGeneration(w)
       \/ /\ w \notin Running
          /\ wpc[w] = "unload" => upscaler # "waiting" /\ FreeUnits = Units
          /\ WorkerStep(w)
          /\ UNCHANGED shared

\* sdk/malina/model/upscaler.go: Upscaler.Unload calls withNative with
\* context.Background(). The generation's cancellation cannot end this wait.
StartUnload ==
    /\ upscaler = "loaded"
    /\ upscaler' = "waiting"
    /\ UNCHANGED <<vars, shared>>

\* runGeneration checks ctx and m.stop before calling progress. The binding
\* (malina v1.2.8, pkg/sd/progress.go: generationProgressTrampoline) invokes
\* the handler inline. An ordinary caller can also unload independently.
OnProgress ==
    /\ shared
    /\ \E w \in Running : ~Stopping(w)
    /\ StartUnload
    /\ callback' = TRUE

AcquireExclusive ==
    /\ upscaler = "waiting"
    /\ FreeUnits = Units
    /\ upscaler' = "freeing"
    /\ UNCHANGED <<vars, shared, callback>>

\* FreeUpscalerContext, release all units and return to the caller.
FreeOther ==
    /\ upscaler = "freeing"
    /\ upscaler' = "unloaded"
    /\ callback' = FALSE
    /\ UNCHANGED <<vars, shared>>

Transition ==
    \/ OnProgress
    \/ StartUnload /\ UNCHANGED callback
    \/ AcquireExclusive \/ FreeOther
    \/ \E w \in Workers : Work(w)
    \/ /\ UNCHANGED gateVars
       /\ \/ \E r \in Requests :
                \/ Call(r) \/ RequestStep(r) \/ Cancel(r)
                \/ \E w \in Workers : Handoff(r, w)
          \/ DoneClose \/ UnloadCall \/ UnloadDeadline \/ UnloadDone \/ UnloadTimeout

\* As in Malina.Fairness, but progress is owed only for enabled work. Using
\* the base WorkerStep here would assume away a blocked synchronous call.
Run ==
    /\ Begin /\ [][Transition]_allVars
    /\ \A r \in Requests : WF_vars(RequestStep(r))
    /\ \A r \in Requests : SF_vars(\E w \in Workers : Handoff(r, w))
    /\ \A w \in Workers : WF_allVars(Work(w))
    /\ WF_vars(DoneClose)
    /\ WF_vars(UnloadDone \/ UnloadTimeout)
    /\ WF_allVars(AcquireExclusive \/ FreeOther)
=============================================================================
