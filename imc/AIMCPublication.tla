-------------------------- MODULE AIMCPublication --------------------------
EXTENDS IMCPublication

\* Strengthen the safety rules for one-step induction over the original Next.
\* A session can be inconsistent only while a planner is replacing it or
\* while its owner has the batch loop to commit, snapshot or invalidate it.
Replacing == {"find", "open", "install", "reset", "resetok", "reseterr"}
Updating == {"committed", "snap", "pub", "invfail", "invfail2", "invcont", "invcont2"}

SessionState(s) ==
    /\ ses[s].key <= keys
    /\ ses[s].replacing <=> \E j \in Owners(s) : job[j].pc \in Replacing
    \* ImportInstall can return its destination and choose a different
    \* victim. Until ResetStores succeeds the old checkpoint is intact.
    /\ (\A j \in Owners(s) : job[j].pc \notin Updating \cup {"resetok"})
       => /\ ses[s].meta = ses[s].dig
          /\ ses[s].meta > 0 => ses[s].bytes = ses[s].meta

JobState(j) ==
    LET r == job[j]
        s == r.sess
    IN  /\ r.pc \in Updating \cup {"fread", "restore", "stage", "advance", "saving"}
           => loop = j
        /\ r.pc = "idle" => ~r.held
        /\ r.held => s \in Sessions
        /\ r.pc \notin {"idle", "gen", "fread"} /\ ~(r.pc = "queued" /\ r.kind = "fork")
           => r.held
        /\ r.pc = "fread" => r.kind = "fork" /\ s \in Sessions /\ ses[s].restoring
        /\ r.pc \in {"find", "open", "install"} => r.kind = "import"
        /\ r.pc = "find" => r.ik = 0
        /\ r.pc = "open" => r.ik \in Keys /\ r.irev > 0
        /\ r.pc = "install" /\ r.ik # 0 => r.ik <= keys /\ r.bor > 0
        /\ r.pc \in {"reset", "resetok", "reseterr"} => r.kind = "rebuild"
        /\ r.pc \in Replacing => r.exp = 0
        /\ r.pc = "restore" => r.kind \in {"exact", "append", "staged"}
        /\ r.pc = "prep" => r.kind \in {"rebuild", "append", "staged"}
        /\ r.pc \in {"stage", "advance"} => r.kind = "staged"
        /\ r.pc \in {"committed", "snap", "pub"} => ses[s].dig = 0
        /\ r.pc = "pub" => ses[s].bytes = ses[s].meta
        /\ r.pc = "saving" => ses[s].key > 0 /\ ses[s].rev > 0 /\ ses[s].bytes > 0
        \* Only a boundary captured by this request can be offered on Publish.
        /\ r.pc \in Replacing \cup {"queued", "restore"} => ~r.rbst
        /\ r.pc \in {"prep", "committed", "snap", "pub"} /\ r.rbst => ses[s].rb = "mine"

Rules ==
    /\ PublishedConsistent
    /\ SingleOwner
    /\ ReservationOwned
    /\ OwnerHoldsReservation
    /\ OwnerSeesPlanned
    /\ BorrowStable
    /\ BorrowExcludesReplace
    /\ ForkNeverOwns
    /\ StagedAdvancePreservesAnchor
    /\ NoUnusableLeftover
    /\ RollbackPaired
    /\ StagedRollbackOwned
    /\ NoDuplicateIdentity
    /\ StoredComplete
    /\ next + Cardinality({j \in Jobs : WillCreate(j)}) <= MaxContent
    /\ \A k \in Keys : store[k].rev > 0 => k <= keys
    /\ \A s \in Sessions : SessionState(s)
    /\ \A j \in Jobs : JobState(j)

IndInv == TypeOK /\ Rules

\* Generate the same function spaces as TypeOK one field at a time.
\* Otherwise Apalache enumerates the Cartesian product of all record fields
\* before choosing a single session or job for the induction step.
IndInit ==
    /\ \E m, d, b \in [Sessions -> 0..MaxContent],
          r, p, t, c, pos \in [Sessions -> BOOLEAN],
          k \in [Sessions -> 0..MaxKeys], v \in [Sessions -> 0..MaxRev],
          rb \in [Sessions -> {"none", "mine", "orphan", "paired"}] :
          ses = [s \in Sessions |->
                 [meta |-> m[s], dig |-> d[s], bytes |-> b[s], reserved |-> r[s],
                  replacing |-> p[s], restoring |-> t[s], key |-> k[s], rev |-> v[s],
                  conflict |-> c[s], rbpos |-> pos[s], rb |-> rb[s]]]
    /\ \E pc \in [Jobs -> PCs], kind \in [Jobs -> Kinds],
          sess \in [Jobs -> Sessions \cup {NoSession}], held, rbst \in [Jobs -> BOOLEAN],
          exp, bor \in [Jobs -> 0..MaxContent], ik \in [Jobs -> 0..MaxKeys],
          irev \in [Jobs -> 0..MaxRev] :
          job = [j \in Jobs |->
                 [pc |-> pc[j], kind |-> kind[j], sess |-> sess[j], held |-> held[j],
                  exp |-> exp[j], bor |-> bor[j], ik |-> ik[j], irev |-> irev[j],
                  rbst |-> rbst[j]]]
    /\ store \in [Keys -> [rev : 0..MaxRev, cont : 0..MaxContent]]
    /\ keys \in 0..MaxKeys
    /\ next \in 0..MaxContent
    /\ loop \in Jobs \cup {NoJob}
    /\ storage \in Persistence
    /\ Rules
=============================================================================
