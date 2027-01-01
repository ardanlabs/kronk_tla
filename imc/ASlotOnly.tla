----------------------------- MODULE ASlotOnly -----------------------------
EXTENDS SlotOnly

\* What the planner fixed for a request and where it can be.
JobShape ==
    \A j \in Jobs :
        /\ job[j].pc = "idle" => job[j] = IdleJob
        /\ job[j].pc # "idle" => job[j].kind # "none" /\ job[j].tgt \in Targets
        /\ job[j].pc = "queued" => job[j].at = 0 /\ job[j].pos = 0
        /\ job[j].pc \in {"fill", "gen"} => job[j].at \in Slots

Safety ==
    /\ JobShape
    /\ SlotOwned
    /\ OwnPrefixOnly
    /\ ResidentIsNative

\* Check Init => IndInv, then IndInit /\ Next => IndInv'.  The proof holds
\* for any number of requests: `left` only bounds the TLC run.  The slot
\* rule IdleHistoryKept is not part of it; see SlotOnlyKeep.cfg.
IndInv == TypeOK /\ Safety

\* IndInv with TypeOK generated one field at a time.
IndInit ==
    /\ \E seq, rec \in [Slots -> 0..MaxCode], busy \in [Slots -> BOOLEAN] :
          slot = [s \in Slots |-> [seq |-> seq[s], rec |-> rec[s],
                                   busy |-> busy[s]]]
    /\ \E pc \in [Jobs -> PCs], kind \in [Jobs -> Kinds],
          tgt, pos \in [Jobs -> 0..MaxCode], at \in [Jobs -> 0..NSlots],
          cancelled \in [Jobs -> BOOLEAN] :
          job = [j \in Jobs |->
                 [pc |-> pc[j], kind |-> kind[j], tgt |-> tgt[j], at |-> at[j],
                  pos |-> pos[j], cancelled |-> cancelled[j]]]
    /\ rewind \in RewindModes
    /\ left \in 0..MaxPlans
    /\ taken \in BOOLEAN
    /\ Safety
=============================================================================
