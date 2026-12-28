---------------------------- MODULE ADeadEngine ----------------------------
EXTENDS DeadEngine

\* Apalache proof of NoDeadHit and NoHitAfterError.  The engine, the callers
\* and Model.Unload take only BatchSeq steps here, so the BatchSeq proof
\* carries over; FatalMeansClosed is the part of it these rules rest on.
Proof == INSTANCE ABatchSeq

\* A second Acquire belongs to a caller whose call is over and returned the
\* fatal evaluation error.
Retried ==
    \A r \in Requests :
        retry[r] => /\ outcome[r] \in FatalResults
                    /\ apc[r] \in {"fast", "flight", "deliver", "hit", "gone"}

IndInv ==
    /\ Proof!IndInv
    /\ PoolTypeOK
    /\ Retried
    /\ NoDeadHit
    /\ NoHitAfterError
=============================================================================
