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
                    /\ apc[r] \in {"fast", "flight", "look", "act", "wait",
                                    "deliver", "joined", "hit", "gone",
                                    "error"}

\* What a flight knows about its ticket.  An open ticket belongs to a key
\* that is still tracked, and a flight that saw the entry missing holds the
\* ticket of the eviction that took it.  The entry is out of the cache
\* exactly while the callback runs.
Tickets ==
    /\ evpc # "none" <=> entry = "evicting"
    /\ \A r \in Requests :
          /\ tk[r] = "open" => entry # "retired"
          /\ apc[r] = "act" /\ ~ex[r] /\ tk[r] = "open" => entry = "evicting"

IndInv ==
    /\ Proof!IndInv
    /\ PoolTypeOK
    /\ Retried
    /\ NoDeadHit
    /\ NoHitAfterError
    /\ Tickets
    /\ RetireFailsOnlyOnUnloadError
    /\ WaitCanWake
=============================================================================
