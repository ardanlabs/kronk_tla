----------------------------- MODULE APoolEngine ----------------------------
EXTENDS MCPoolEngine

\* ColdLoadCap.cfg: pause the first cold acquisition just before publication
\* and start a different key. Allow the cap loser to return busy as well
\* as a second load to reach store if the slot check regresses. Every
\* step is a PoolEngine.Next step; TLC uses the unrestricted Spec.
ColdLoadStep ==
    \E c \in Clients :
        /\ \A other \in Clients \ {c} : pc[other] \in {"idle", "store"}
        /\ \/ \E k \in Keys :
                 /\ \A other \in Clients \ {c} : pc[other] = "idle" \/ key[other] # k
                 /\ lastErr[c] = "none" /\ Start(c, k)
           \/ Join(c) \/ Begin(c) \/ Snapshot(c) \/ Look(c)
           \/ TryReserveSlot(c) \/ Reserve(c) \/ PickVictim(c) \/ Complete(c)
           \/ Load(c) /\ pc'[c] = "store"

MixedSizes == [k \in Keys |-> IF k = "large" THEN 2 ELSE 1]

\* Check Init => IndInv and IndInv /\ Next => IndInv'. The second check
\* starts from arbitrary well-typed states satisfying the accounting rules.
IndInv ==
    /\ cache \in SUBSET Keys
    /\ zombie \in SUBSET Keys
    /\ tickets \in SUBSET Keys
    /\ reserved \in SUBSET Keys
    /\ loading \in SUBSET Keys
    /\ rejected \in SUBSET Keys
    /\ retried \in SUBSET Clients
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
    /\ SlotsAccounted
    /\ LoadingAccounted
    /\ NoUseAfterUnload
    /\ ClosedEntryIdle
    /\ \A c \in Clients : pc[c] = "have" /\ ~stale[c] =>
         key[c] \notin zombie /\ (key[c] \in cache \/ evState[key[c]] = "queued")
    /\ \A k \in Keys :
        LET loads == {c \in Clients : key[c] = k /\ pc[c] \in {"loading", "store"}}
            users == {c \in Clients : key[c] = k /\ pc[c] = "using"}
        IN  /\ active[k] = Cardinality(users)
            /\ active[k] > 0 => k \in tickets
            \* Exactly one owner: a load, a rejected handle or a ticket.
            /\ Cardinality(loads) + (IF k \in tickets THEN 1 ELSE 0)
                 + (IF k \in rejected THEN 1 ELSE 0)
                 = (IF k \in reserved THEN 1 ELSE 0)
            /\ (k \in cache \/ evState[k] # "none") => k \in tickets
            \* Load creates the handle; unload destroys it before release.
            /\ live[k] = IF k \in cache \/ k \in rejected \/ evState[k] \in {"queued", "unloading"}
                            \/ (\E c \in loads : pc[c] = "store")
                         THEN 1 ELSE 0
=============================================================================
