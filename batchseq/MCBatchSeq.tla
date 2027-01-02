----------------------------- MODULE MCBatchSeq -----------------------------
(* Definitions that only the model checker needs. *)
EXTENDS BatchSeq, TLC

RECURSIVE Plans(_, _, _, _, _)
Plans(pending, nx, ents, deferred, blocked) ==
    PlanStep(Plans, pending, nx, ents, deferred, blocked)

Next == NextWith(Plans)

\* Code that has started keeps running.  New requests, cancellation, the
\* start of an unload and its timeout are up to the environment and may
\* never happen.
Fairness ==
    /\ \A r \in Requests : WF_vars(CallStep(r))
    \* This includes the native decode: a decode that has started returns.
    /\ WF_vars(EngineStep(Plans))
    /\ WF_vars(UnloadStep)

Spec == Init /\ [][Next]_vars /\ Fairness

\* Check both single-owner schedulers in one run.
BothRuntimes == {"batchseq", "decision"}

\* The sequence-batch engine only.
EngineOnly == {"batchseq"}

\* The decision scheduler only.
DecisionOnly == {"decision"}

\* What evaluateSchedule does: every failed decode is fatal.
FatalOnly == {"fatal"}

\* Both branches of processLoop's error handling.
FatalOrRetryable == {"fatal", "retryable"}

\* A recoverable decision error or a test batchseq evaluator.
RetryableOnly == {"retryable"}

\* Requests are interchangeable. Safety runs only.
Symmetry == Permutations(Requests)
=============================================================================
