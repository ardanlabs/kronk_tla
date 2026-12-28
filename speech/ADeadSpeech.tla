---------------------------- MODULE ADeadSpeech ----------------------------
EXTENDS DeadSpeech

\* The engine's own proof.  Every step here is a step of Speech or leaves
\* its variables alone, so its invariant carries over unchanged.
Engine0 == INSTANCE ASpeech

\* What ties the layers together.  An open handle has not started
\* Model.Unload.  stopErr is written in the section that closes stopCh, and
\* a failure is only sent from that step on.
Layers ==
    /\ kstate = "ready" => upc = "idle"
    /\ stopErr # "none" => ~accepting
    /\ \A c \in Callers : bad[c] => ~accepting

IndInv ==
    /\ Engine0!IndInv
    /\ PoolTypeOK
    /\ Layers
    /\ ClosedByCallback
    /\ AdmittedOnOpenHandle
    /\ RetireOnlyAfterCleanup
    /\ NoDeadHit
    /\ NoHitAfterFailure
=============================================================================
