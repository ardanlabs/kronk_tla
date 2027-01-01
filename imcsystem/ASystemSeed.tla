---------------------------- MODULE ASystemSeed ----------------------------
EXTENDS SystemSeed

\* What the planner fixed for the request, and where each flag can be set.
\* An append planned from a published session; a System restart or a
\* rebuild planned from an empty one.
JobShape ==
    /\ job.pc = "idle" => job = IdleJob
    /\ job.pc # "idle" => job.kind # "none" /\ job.tgt \in Targets
    /\ job.kind = "append" =>
        /\ job.rp = job.exp /\ job.exp > 0 /\ ~job.bnd
        /\ Prefix(job.exp, job.tgt) /\ job.exp # job.tgt
    /\ job.kind = "seed" => job.rp = Sys /\ job.exp = 0 /\ ~job.bnd
    /\ job.kind = "rebuild" => job.rp = 0 /\ job.exp = 0 /\ job.bnd
    /\ job.kind = "slot" => job.rp = 0 /\ job.exp = 0 /\ ~job.bnd /\ ~ram
    /\ job.pc = "queued" =>
        job.pos = 0 /\ job.cidx = 0 /\ ~job.res /\ ~job.deferred
    /\ job.deferred => job.pc = "gen" /\ ~job.held

\* The session between the plan and publication.  An append leaves the
\* published checkpoint alone until imcCommitSession hides its digest.
SessionStage ==
    /\ job.kind = "append" /\ job.pc \in {"queued", "prep"} =>
        ses.dig /\ ses.meta = job.exp
    /\ job.pc \in {"committed", "pub", "inv"} => ~ses.dig
    /\ job.pc \in {"committed", "pub"} => ses.meta = job.tgt
    /\ job.pc = "pub" => ses.bytes = job.tgt

\* Without an own-KV drafter nothing writes a draft store.
NoDrafter ==
    ~draftKV => ent.draft = 0 /\ ses.draft = 0 /\ slot.dseq = 0

Safety ==
    /\ JobShape
    /\ SessionStage
    /\ NoDrafter
    /\ PinsCounted
    /\ PinScope
    /\ PinnedProtected
    /\ SystemPure
    /\ WorkingConsistent
    /\ ReservationOwned
    /\ LiveMatchesPlan
    /\ DeferredHasFallback
    /\ SlotOnlyUntouched

\* Check Init => IndInv, then IndInit /\ Next => IndInv'.  The proof holds
\* for any number of requests: `left` only bounds the TLC run.
IndInv == TypeOK /\ Safety

\* IndInv with TypeOK generated one field at a time.
IndInit ==
    /\ \E tok \in BOOLEAN, bytes, draft \in 0..MaxCode, pins \in 0..2 :
          ent = [tok |-> tok, bytes |-> bytes, draft |-> draft, pins |-> pins]
    /\ \E meta, bytes, draft \in 0..MaxCode, dig, reserved \in BOOLEAN :
          ses = [meta |-> meta, dig |-> dig, bytes |-> bytes, draft |-> draft,
                 reserved |-> reserved]
    /\ \E seq, dseq \in 0..MaxCode, res \in BOOLEAN :
          slot = [seq |-> seq, dseq |-> dseq, res |-> res]
    /\ \E pc \in PCs, kind \in Kinds,
          tgt, rp, exp, pos, cidx \in 0..MaxCode,
          pinned, held, bnd, res, deferred, cancelled \in BOOLEAN :
          job = [pc |-> pc, kind |-> kind, tgt |-> tgt, rp |-> rp, exp |-> exp,
                 pos |-> pos, cidx |-> cidx, pinned |-> pinned, held |-> held,
                 bnd |-> bnd, res |-> res, deferred |-> deferred,
                 cancelled |-> cancelled]
    /\ other \in BOOLEAN
    /\ draftKV \in DraftModes
    /\ defer \in DeferModes
    /\ ram \in RAMModes
    /\ left \in 0..MaxPlans
    /\ Safety
=============================================================================
