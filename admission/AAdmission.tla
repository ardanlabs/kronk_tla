---------------------------- MODULE AAdmission ----------------------------
EXTENDS Admission

\* Even a failed forwarder must drain source before it releases admission.
StreamLifetime ==
    \A r \in Requests : mstream[r] => pc[r] \in {"stream", "blocked", "drain"}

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
    /\ ShutdownConsistent
    /\ freed => mActive = 0
=============================================================================
