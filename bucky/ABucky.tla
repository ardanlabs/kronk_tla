------------------------------ MODULE ABucky -------------------------------
EXTENDS Bucky

\* Strengthen the handle rules with the prerequisites of InitFinish,
\* NewLoad and UnloadFree. The ENABLED clause of InitRetryable stays in TLC.
IndInv ==
    \* Give Apalache an assignment for TypeOK's subset constraint.
    /\ avail \in SUBSET States
    /\ TypeOK
    /\ InitExclusive
    /\ initDone => libLoaded /\ ~initLock
    /\ \A i \in Inits : ipc[i] = "loaded" => libLoaded
    /\ NewAfterInit
    /\ npc # "idle" => hstate = "none"
    /\ hstate = "none" => upc = "idle" /\ \A r \in Requests : pc[r] = "idle"
    /\ CapacityRespected
    /\ PermitsMatchHolders
    /\ CounterMatchesCounted
    /\ StatesIsolated
    /\ StateUnderPermit
    /\ QuiescentClean
    /\ PermitCoversNativeWork
    /\ NoRequestAfterMarked
    /\ NoUseAfterFree
    /\ MarkedMeansFreed
    \* Unload sets the flag before its wait and clears it when the wait
    \* times out (Before1377 = FALSE, as in Bucky.cfg).
    /\ (hstate = "freed" \/ upc # "idle") => flag
    /\ hstate = "freed" => upc = "idle"
    /\ UnloadOkMeansFreed
=============================================================================
