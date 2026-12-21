---------------------------- MODULE AAdmission ----------------------------
EXTENDS Admission

\* A request identity cannot be reused until its model stream finishes.
\* Only cancellation can let the wrapper leave a running stream behind
\* when neither the caller nor the processor panics.
StreamLifetime ==
    \A r \in Requests :
        /\ mstream[r] => pc[r] \notin {"enter", "wait", "run"}
        /\ mstream[r] /\ ~cancelled[r] => pc[r] \in {"stream", "blocked"}

\* Check that these facts hold initially and survive every Next step,
\* then check all the configured safety rules from any such state.
IndInv ==
    /\ TypeOK
    /\ PermitsMatchHolders
    /\ CounterMatchesCounted
    /\ ModelCounterMatches
    /\ StreamLifetime
    /\ NoRequestAfterMarked
    /\ UnloadOkMeansFreed
    /\ upc = "model" => flag
    /\ freed => flag /\ mActive = 0
=============================================================================
