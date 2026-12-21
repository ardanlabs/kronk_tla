----------------------------- MODULE APoolEngine ----------------------------
EXTENDS MCPoolEngine

\* ColdLoadCap.cfg: pause the first cold acquisition just before publication
\* and run a second one. Every step is a PoolEngine.Next step.
ColdLoadStep ==
    \E c \in Clients :
        /\ \A other \in Clients \ {c} : pc[other] \in {"idle", "store"}
        /\ \/ \E k \in Keys : Start(c, k)
           \/ Join(c) \/ Begin(c) \/ Snapshot(c) \/ Look(c) \/ Reserve(c) \/ Load(c)
        /\ pc'[c] \notin {"idle", "wait"}

MixedSizes == [k \in Keys |-> IF k = "large" THEN 2 ELSE 1]

\* Check Init => IndInv and IndInv /\ Next => IndInv'. The second check
\* starts from arbitrary well-typed states satisfying the accounting rules.
IndInv ==
    /\ cache \in SUBSET Keys
    /\ zombie \in SUBSET Keys
    /\ tickets \in SUBSET Keys
    /\ reserved \in SUBSET Keys
    /\ TypeOK
    /\ SingleLiveHandle
    /\ MemoryAccounted
    /\ BudgetRespected
    /\ TicketsReserved
    /\ TicketHasOwner
    /\ CounterMatchesTickets
    /\ CounterMatchesCache
    /\ NoOrphanReservation
    /\ CacheHoldsLiveHandles
    /\ CapRespected
    /\ \A k \in Keys :
        LET loads == {c \in Clients : key[c] = k /\ pc[c] \in {"loading", "store"}}
            users == {c \in Clients : key[c] = k /\ pc[c] = "using"}
        IN  /\ active[k] = Cardinality(users)
            \* Exactly one owner: a load before publication, a ticket after.
            /\ Cardinality(loads) + (IF k \in tickets THEN 1 ELSE 0)
                 = (IF k \in reserved THEN 1 ELSE 0)
            /\ (k \in cache \/ evState[k] # "none") => k \in tickets
            \* Load creates the handle; unload destroys it before release.
            /\ live[k] = IF k \in cache \/ evState[k] = "queued"
                            \/ (\E c \in loads : pc[c] = "store")
                         THEN 1 ELSE 0
=============================================================================
