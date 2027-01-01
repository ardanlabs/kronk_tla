----------------------------- MODULE SystemSeed -----------------------------
(* Manual 20.6.1: a request that finds no working session may restart     *)
(* from a System prefix.  IMCSystemPool.tla stops when the reader leaves  *)
(* the pool and IMCPublication.tla has no pool; this module follows one   *)
(* request across both, together with the slot's resident sequence.       *)
(*                                                                         *)
(* One System entry, one working session, one slot, one request at a      *)
(* time, reused for serial requests.  `other` is a second, queued reader  *)
(* of the same entry, so a pin released twice or never is visible.  The   *)
(* working session is RAM only, with no rollback point; the request is    *)
(* text and has an eligible System prefix shorter than its stable input.  *)
(*                                                                         *)
(* A content is a number.  0 is empty and 1 is the System prefix, shared  *)
(* by every conversation.  For conversation c and turn t, T(c,t) is the   *)
(* stable input and T(c,t)+1 the prompt with its answer, which the next   *)
(* turn extends.  Lvl is the token count: contents of two conversations   *)
(* at the same level have equal length, the worst case for DFlash2,       *)
(* whose RestoreCheckpoint compares only the end position.                *)
(*                                                                         *)
(* Each action is one batch-loop call, or the part of one between two     *)
(* reads of the request context (Cancel runs between them).  Start is all *)
(* of continueStartSlot: only a planner could interleave, and the one     *)
(* planner here (OtherPin, OtherUnpin) commutes with it.  The build at    *)
(* the System boundary is one step for the same reason; IMCSystemPool.tla *)
(* splits it.                                                              *)
(*                                                                         *)
(* Left out on purpose: a second System prefix and the choice of victim   *)
(* (IMCSystemPool.tla); exact hits, stores, rollback forks and concurrent *)
(* writers of the session (IMCPublication.tla); media, whose System       *)
(* restart ends in the same continueStartSlot; MTP hidden state; resident *)
(* recovery points; a resident that shares only part of the System        *)
(* prefix.  ASystemSeed.tla proves the rules by induction, for any number *)
(* of requests.                                                            *)
(*                                                                         *)
(* Slot-only mode (imc-ram-copy false, Config.IMCRAMCopy) is the same     *)
(* request without the pool: initGenerationRuntime allocates no session   *)
(* and no System entry, imcSystemTokens returns nothing, and the planner  *)
(* returns a "resident-only" plan that reserves nothing.  Only the slot's *)
(* resident sequence can save work; a miss prefills the whole prompt.     *)
(* imc/SlotOnly.tla models which slot such a request is given.            *)
EXTENDS Integers

CONSTANTS
    \* @type: Int;
    Convs,       \* conversations that share the System prefix
    \* @type: Int;
    Turns,       \* turns per conversation
    \* @type: Int;
    MaxPlans,    \* bound: requests planned in one run
    \* @type: Set(Bool);
    DraftModes,  \* TRUE: a drafter with its own KV and no hidden state (DFlash2)
    \* @type: Set(Bool);
    DeferModes,  \* TRUE: built with the imcdefer tag (imcDeferredTokens > 0)
    \* @type: Set(Bool);
    RAMModes     \* TRUE: imc-ram-copy (the default); FALSE: slot-only reuse

ASSUME /\ Convs \in Nat \ {0} /\ Turns \in Nat \ {0} /\ MaxPlans \in Nat
       /\ DraftModes \subseteq BOOLEAN /\ DraftModes # {}
       /\ DeferModes \subseteq BOOLEAN /\ DeferModes # {}
       /\ RAMModes \subseteq BOOLEAN /\ RAMModes # {}

VARIABLES
    \* @type: {tok: Bool, bytes: Int, draft: Int, pins: Int};
    ent,      \* the imcSystemCache: cachedTokens set, kvState, draftKVState, activeRestores
    \* @type: {meta: Int, dig: Bool, bytes: Int, draft: Int, reserved: Bool};
    ses,      \* the imcSession: cache.*, prefixLen > 0, kvState, draftKVState, reserved
    \* @type: {seq: Int, dseq: Int, res: Bool};
    slot,     \* the native target sequence, the drafter's coverage, s.resident # nil
    (* @type: {pc: Str, kind: Str, tgt: Int, rp: Int, exp: Int, pos: Int,
               cidx: Int, pinned: Bool, held: Bool, bnd: Bool, res: Bool,
               deferred: Bool, cancelled: Bool}; *)
    job,      \* the request
    \* @type: Bool;
    other,    \* another queued request holds a pin on the entry
    \* @type: Bool;
    draftKV,  \* fixed for a run
    \* @type: Bool;
    defer,    \* fixed for a run
    \* @type: Bool;
    ram,      \* cfg.IMCRAMCopy(); fixed for a run
    \* @type: Int;
    left      \* requests still to plan

vars == <<ent, ses, slot, job, other, draftKV, defer, ram, left>>

Sys == 1
Span == 2 * Turns
MaxCode == 1 + Convs * Span
Targets == {k \in 2..MaxCode : (k - 2) % 2 = 0}
ConvOf(k) == (k - 2) \div Span
Lvl(k) == IF k <= 1 THEN k ELSE 2 + ((k - 2) % Span)

\* commonTokenPrefixLen, as a content.
Common(a, b) ==
    IF a = 0 \/ b = 0 THEN 0
    ELSE IF a = 1 \/ b = 1 THEN 1
    ELSE IF ConvOf(a) = ConvOf(b) THEN (IF a < b THEN a ELSE b)
    ELSE 1

Prefix(a, b) == Common(a, b) = a

EmptyEntry == [tok |-> FALSE, bytes |-> 0, draft |-> 0, pins |-> 0]

EmptySession ==
    [meta |-> 0, dig |-> FALSE, bytes |-> 0, draft |-> 0, reserved |-> FALSE]

EmptySlot == [seq |-> 0, dseq |-> 0, res |-> FALSE]

(* The fields of a job:                                                    *)
(*   kind      "append": the planner matched the working session; "seed":  *)
(*             it reset one and pinned the entry; "rebuild": it reset one, *)
(*             found no entry and set imcSystemBoundaryTokens (bnd);       *)
(*             "slot": a resident-only plan (imcSessionID -1, no session)  *)
(*   tgt       the stable input (imcNewCachedTokens)                       *)
(*   rp, exp   imcRestorePosition and imcExpectedTokens                    *)
(*   cidx, pos, res   imcPreparation.cacheIdx, .position and .resident     *)
(*   pinned    imcSystemCache # nil;  held: imcReservationHeld             *)
(*   deferred  the request released its reservation without a snapshot     *)
IdleJob ==
    [pc |-> "idle", kind |-> "none", tgt |-> 0, rp |-> 0, exp |-> 0,
     pos |-> 0, cidx |-> 0, pinned |-> FALSE, held |-> FALSE, bnd |-> FALSE,
     res |-> FALSE, deferred |-> FALSE, cancelled |-> FALSE]

PCs == {"idle", "queued", "prep", "committed", "pub", "inv", "gen"}

Kinds == {"none", "append", "seed", "rebuild", "slot"}

TypeOK ==
    /\ ent \in [tok : BOOLEAN, bytes : 0..MaxCode, draft : 0..MaxCode,
                pins : 0..2]
    /\ ses \in [meta : 0..MaxCode, dig : BOOLEAN, bytes : 0..MaxCode,
                draft : 0..MaxCode, reserved : BOOLEAN]
    /\ slot \in [seq : 0..MaxCode, dseq : 0..MaxCode, res : BOOLEAN]
    /\ job \in [pc : PCs, kind : Kinds,
                tgt : 0..MaxCode, rp : 0..MaxCode, exp : 0..MaxCode,
                pos : 0..MaxCode, cidx : 0..MaxCode, pinned : BOOLEAN,
                held : BOOLEAN, bnd : BOOLEAN, res : BOOLEAN,
                deferred : BOOLEAN, cancelled : BOOLEAN]
    /\ other \in BOOLEAN /\ draftKV \in BOOLEAN /\ defer \in BOOLEAN
    /\ ram \in BOOLEAN
    /\ left \in 0..MaxPlans

Init ==
    /\ ent = EmptyEntry /\ ses = EmptySession /\ slot = EmptySlot
    /\ job = IdleJob /\ other = FALSE
    /\ draftKV \in DraftModes /\ defer \in DeferModes /\ ram \in RAMModes
    /\ left = MaxPlans

\* imcFindSystemCache's test.
Visible == ent.tok /\ ent.bytes > 0

\* imcFindTextSession and imcTextPrefixMatches, without the tokens.
Matchable == ~ses.reserved /\ ses.dig /\ ses.meta > 0 /\ ses.bytes > 0

\* chatJob.releaseIMCSystemCache and imcReleaseSystemCache.
Unpinned ==
    IF job.pinned THEN [ent EXCEPT !.pins = IF @ > 0 THEN @ - 1 ELSE 0]
    ELSE ent

\* imcInvalidateReservedSession.  The stores refuse a cancelled context and
\* keep their bytes; the metadata is cleared either way.
Invalid(keep) ==
    [ses EXCEPT !.meta = 0, !.dig = FALSE,
                !.bytes = IF keep THEN @ ELSE 0,
                !.draft = IF keep THEN @ ELSE 0]

\* failJob, or finishSlot and releaseSlot: the reservation and the pin go.
\* S is the session and sl the slot the request leaves behind.
\* @type: ({meta: Int, dig: Bool, bytes: Int, draft: Int, reserved: Bool}, {seq: Int, dseq: Int, res: Bool}) => Bool;
Leave(S, sl) ==
    /\ ses' = IF job.held THEN [S EXCEPT !.reserved = FALSE] ELSE S
    /\ ent' = Unpinned
    /\ slot' = sl
    /\ job' = IdleJob

-----------------------------------------------------------------------------
\* processIMCTokenPlan.  A working session whose prefix the input extends
\* wins.  Otherwise imcReserveRebuild resets the session with the request
\* context, which may refuse (kvState is reset before draftKVState), and
\* the same cacheMu section pins the entry or notes the boundary.
\*
\* Slot-only mode returns before any of that: the stable input becomes the
\* bound for resident reuse (imcNewCachedTokens), the whole prompt stays
\* the tail, and the job carries no session.  submitToBatchEngine still
\* sets imcCacheHit, so continueStartSlot takes the IMC branch.
Plan(g, ok) ==
    /\ job.pc = "idle" /\ left > 0 /\ g \in Targets
    /\ ~ses.reserved
    /\ left' = left - 1
    /\ IF ~ram
       THEN /\ ok
            /\ job' = [IdleJob EXCEPT !.pc = "queued", !.kind = "slot",
                                      !.tgt = g]
            /\ UNCHANGED <<ent, ses>>
       ELSE IF Matchable /\ Prefix(ses.meta, g)
       THEN /\ ok /\ ses.meta # g
            /\ ses' = [ses EXCEPT !.reserved = TRUE]
            /\ job' = [IdleJob EXCEPT !.pc = "queued", !.kind = "append",
                                      !.tgt = g, !.rp = ses.meta,
                                      !.exp = ses.meta, !.held = TRUE]
            /\ UNCHANGED ent
       ELSE IF ok
       THEN /\ ses' = [EmptySession EXCEPT !.reserved = TRUE]
            /\ IF Visible
               THEN /\ ent' = [ent EXCEPT !.pins = @ + 1]
                    /\ job' = [IdleJob EXCEPT !.pc = "queued", !.kind = "seed",
                                              !.tgt = g, !.rp = Sys,
                                              !.held = TRUE, !.pinned = TRUE]
               ELSE /\ job' = [IdleJob EXCEPT !.pc = "queued",
                                              !.kind = "rebuild", !.tgt = g,
                                              !.held = TRUE, !.bnd = TRUE]
                    /\ UNCHANGED ent
       ELSE /\ \E keep \in BOOLEAN :
                 ses' = [ses EXCEPT !.meta = 0, !.dig = FALSE,
                                    !.bytes = IF keep THEN @ ELSE 0]
            /\ UNCHANGED <<ent, job>>
    /\ UNCHANGED <<slot, other, draftKV, defer, ram>>

\* chatStreaming's cleanup or failJob: the batch loop never ran the request.
Abandon ==
    /\ job.pc = "queued"
    /\ Leave(ses, slot)
    /\ UNCHANGED <<other, draftKV, defer, ram, left>>

\* startSlot fails before continueStartSlot (sequence or sampler setup, the
\* prompt budget): finishSlot clears the slot and releases both holds.
StartFail ==
    /\ job.pc = "queued"
    /\ Leave(ses, EmptySlot)
    /\ UNCHANGED <<other, draftKV, defer, ram, left>>

\* continueStartSlot.  matchResident: the resident wins when it covers at
\* least the planned restore position, and a drafter forbids a rewind.
\* rw is resumeResidentSequence's validation.  Otherwise the resident is
\* cleared and the target is read from the entry or the session: "refused"
\* is Bytes on a cancelled context, "short" a short StateSeqSetData, which
\* clears the sequence and invalidates the session.  The slot believes it
\* is at rp whatever the bytes held.  restoreDraftCheckpoint keeps a pair
\* that ends at rp and discards any other.  The deferred release drops the
\* pin on every path.
\*
\* A slot-only request has nothing to restore (job.imcSession == nil): it
\* leaves the switch with the resident's position, or with 0 after a miss.
\* A resident that lost is cleared; a slot without one is not cleared here
\* (imcCacheHit skips clearNativeSequence), so the prefill from 0 relies on
\* every earlier request having left the sequence empty.
Start(rw, t, d) ==
    LET cand == IF slot.res THEN Common(slot.seq, job.tgt) ELSE 0
        p    == IF cand = 0 \/ cand < job.rp THEN 0
                ELSE IF cand < slot.seq /\ draftKV THEN 0 ELSE cand
        base == IF slot.res THEN EmptySlot ELSE slot
        src  == IF job.kind = "seed" THEN ent.bytes ELSE ses.bytes
        dsrc == IF job.kind = "seed" THEN ent.draft ELSE ses.draft
        dok  == /\ draftKV /\ d /\ ~job.cancelled
                /\ dsrc > 0 /\ Lvl(dsrc) = Lvl(job.rp)
    IN  /\ job.pc = "queued"
        /\ t \in {"ok", "short", "refused"}
        /\ IF job.kind = "seed" /\ ent.bytes = 0
           THEN Leave(ses, EmptySlot)
           ELSE IF p > 0 /\ rw
           THEN /\ slot' = [slot EXCEPT !.seq = p, !.res = FALSE]
                /\ job' = [job EXCEPT !.pc = "prep", !.pos = p, !.cidx = p,
                                      !.res = TRUE, !.pinned = FALSE]
                /\ ent' = Unpinned
                /\ UNCHANGED ses
           ELSE IF job.kind = "slot"
           THEN /\ slot' = base
                /\ job' = [job EXCEPT !.pc = "prep"]
                /\ UNCHANGED <<ent, ses>>
           ELSE IF job.kind = "rebuild"
           THEN IF job.cancelled
                THEN Leave(ses, EmptySlot)
                ELSE /\ slot' = EmptySlot
                     /\ job' = [job EXCEPT !.pc = "prep"]
                     /\ UNCHANGED <<ent, ses>>
           ELSE IF t = "refused"
           THEN job.cancelled /\ Leave(ses, EmptySlot)
           ELSE IF t = "short"
           THEN /\ ~job.cancelled
                /\ \E keep \in BOOLEAN : Leave(Invalid(keep), EmptySlot)
           ELSE /\ ~job.cancelled
                /\ slot' = [base EXCEPT !.seq = src,
                                        !.dseq = IF dok THEN dsrc ELSE 0]
                /\ job' = [job EXCEPT !.pc = "prep", !.pos = job.rp,
                                      !.cidx = job.rp, !.pinned = FALSE]
                /\ ent' = Unpinned
                /\ UNCHANGED ses
        /\ UNCHANGED <<other, draftKV, defer, ram, left>>

\* DFlash2 SynchronizeTarget: rows extend the drafter's coverage only when
\* it already reaches the target's position.
Follow(n) == IF draftKV /\ slot.dseq = slot.seq THEN n ELSE 0

\* advanceIMCPreparation, one chunk.  A cancelled request ends here.
\* capAtCheckpoints stops a prefill that began below the System boundary
\* exactly at it, and snapshotSystemCache captures the live sequence there:
\* b = "skip" (cancelled, already published, or pinned), "abort" (a failed
\* target snapshot; imcAbortSystemCache resets both stores whatever the
\* context) or "ok".  The draft snapshot runs without cancellation and
\* leaves the drafter's bytes or none.  The last chunk reaches the stable
\* input; then the request commits its metadata (imcCommitSession hides
\* the digest), or, in an imcdefer build, a resident request whose session
\* already has a checkpoint releases the reservation and keeps generating.
\*
\* For a slot-only request "prep" is the ordinary prefill of the tail
\* (startSlotText): it commits and publishes nothing and goes on to
\* generate.
Chunk(b, dr, ds) ==
    /\ job.pc = "prep" /\ ~job.cancelled
    /\ b \in {"skip", "abort", "ok"}
    /\ IF job.bnd /\ Sys > job.cidx /\ job.pos < Sys
       THEN LET dn == IF dr THEN Follow(Sys) ELSE 0
                free == ~Visible /\ ent.pins = 0
            IN  /\ slot' = [slot EXCEPT !.seq = Sys, !.dseq = dn]
                /\ job' = [job EXCEPT !.pos = Sys]
                /\ b # "skip" => free
                /\ ent' = IF b = "ok"
                          THEN [tok |-> TRUE, bytes |-> Sys,
                                draft |-> IF draftKV /\ ds /\ dn = Sys
                                          THEN dn ELSE 0,
                                pins |-> ent.pins]
                          ELSE IF b = "abort" THEN EmptyEntry ELSE ent
                /\ UNCHANGED ses
       ELSE /\ slot' = [slot EXCEPT !.seq = job.tgt,
                                    !.dseq = IF dr THEN Follow(job.tgt) ELSE 0]
            /\ IF job.kind = "slot"
               THEN /\ job' = [job EXCEPT !.pc = "gen", !.pos = job.tgt]
                    /\ UNCHANGED ses
               ELSE IF defer /\ ~draftKV /\ job.res /\ job.exp > 0
               THEN /\ ses' = [ses EXCEPT !.reserved = FALSE]
                    /\ job' = [job EXCEPT !.pc = "gen", !.pos = job.tgt,
                                          !.held = FALSE, !.deferred = TRUE]
               ELSE /\ ses' = [ses EXCEPT !.meta = job.tgt, !.dig = FALSE]
                    /\ job' = [job EXCEPT !.pc = "committed",
                                          !.pos = job.tgt]
            /\ UNCHANGED ent
    /\ UNCHANGED <<other, draftKV, defer, ram, left>>

\* advanceIMCPreparation sees the cancelled context, or the decode fails
\* (clearFailedIMCPreparation); finishSlot.
PrepEnd ==
    /\ job.pc = "prep"
    /\ Leave(ses, EmptySlot)
    /\ UNCHANGED <<other, draftKV, defer, ram, left>>

\* finishStartSlot, the target snapshot with the request context.  "ok"
\* commits the live sequence.  "zero" is a short extract or a refused
\* Commit; "kept" a refused Prepare, whose Reset is refused too.
Snapshot(o) ==
    /\ job.pc = "committed"
    /\ o \in {"ok", "zero", "kept"}
    /\ o = "ok" => ~job.cancelled
    /\ o = "kept" => job.cancelled
    /\ ses' = IF o = "ok" THEN [ses EXCEPT !.bytes = slot.seq]
              ELSE IF o = "zero" THEN [ses EXCEPT !.bytes = 0]
              ELSE ses
    /\ job' = [job EXCEPT !.pc = IF o = "ok" THEN "pub" ELSE "inv"]
    /\ UNCHANGED <<ent, slot, other, draftKV, defer, ram, left>>

\* finishStartSlot: waitForPendingDecode or imcSnapshotSize fails.  The
\* committed session is invalidated and the request ends.
SnapshotEnd ==
    /\ job.pc = "committed"
    /\ \E keep \in BOOLEAN :
         /\ job.cancelled => keep
         /\ Leave(Invalid(keep), EmptySlot)
    /\ UNCHANGED <<other, draftKV, defer, ram, left>>

\* finishStartSlot after the target Commit: snapshotDraftCheckpoint with
\* context.WithoutCancel stores the drafter's bytes when its coverage ends
\* at the stable input and clears the store otherwise; imcPublishSession.
Publish(ds) ==
    /\ job.pc = "pub"
    /\ ses' = [ses EXCEPT
                 !.draft = IF ~draftKV THEN @
                           ELSE IF ds /\ slot.dseq = slot.seq THEN slot.dseq
                           ELSE 0,
                 !.dig = TRUE, !.reserved = FALSE]
    /\ job' = [job EXCEPT !.pc = "gen", !.held = FALSE]
    /\ UNCHANGED <<ent, slot, other, draftKV, defer, ram, left>>

\* finishStartSlot after a failed target snapshot.  Generation goes on.
Invalidate(keep) ==
    /\ job.pc = "inv"
    /\ job.cancelled => keep
    /\ ses' = Invalid(keep)
    /\ job' = [job EXCEPT !.pc = "gen", !.cancelled = keep]
    /\ UNCHANGED <<ent, slot, other, draftKV, defer, ram, left>>

\* finishSlot.  finishResidentSequence keeps the sequence only for a
\* delivered, uncancelled request whose drafter kept up.
Finish(retain) ==
    LET kept == retain /\ ~job.cancelled /\ (draftKV => slot.dseq = slot.seq)
    IN  /\ job.pc = "gen"
        /\ Leave(ses, IF kept
                      THEN [seq |-> job.tgt + 1,
                            dseq |-> IF draftKV THEN job.tgt + 1 ELSE 0,
                            res |-> TRUE]
                      ELSE EmptySlot)
        /\ UNCHANGED <<other, draftKV, defer, ram, left>>

\* The client goes away or the deadline passes.
Cancel ==
    /\ job.pc # "idle" /\ ~job.cancelled
    /\ job' = [job EXCEPT !.cancelled = TRUE]
    /\ UNCHANGED <<ent, ses, slot, other, draftKV, defer, ram, left>>

\* Another request's planner pins the entry, and that request ends.
OtherPin ==
    /\ ~other /\ Visible
    /\ ent' = [ent EXCEPT !.pins = @ + 1]
    /\ other' = TRUE
    /\ UNCHANGED <<ses, slot, job, draftKV, defer, ram, left>>

OtherUnpin ==
    /\ other
    /\ ent' = [ent EXCEPT !.pins = IF @ > 0 THEN @ - 1 ELSE 0]
    /\ other' = FALSE
    /\ UNCHANGED <<ses, slot, job, draftKV, defer, ram, left>>

Next ==
    \/ \E g \in Targets, ok \in BOOLEAN : Plan(g, ok)
    \/ Abandon \/ StartFail
    \/ \E rw \in BOOLEAN, t \in {"ok", "short", "refused"}, d \in BOOLEAN :
         Start(rw, t, d)
    \/ \E b \in {"skip", "abort", "ok"}, dr \in BOOLEAN, ds \in BOOLEAN :
         Chunk(b, dr, ds)
    \/ PrepEnd
    \/ \E o \in {"ok", "zero", "kept"} : Snapshot(o)
    \/ SnapshotEnd
    \/ \E ds \in BOOLEAN : Publish(ds)
    \/ \E keep \in BOOLEAN : Invalidate(keep)
    \/ \E retain \in BOOLEAN : Finish(retain)
    \/ Cancel \/ OtherPin \/ OtherUnpin

-----------------------------------------------------------------------------
\* "Concurrent readers can seed separate working sessions from the same
\* source."  A pin is a count: every reader releases its own, once.
PinsCounted ==
    ent.pins = (IF job.pinned THEN 1 ELSE 0) + (IF other THEN 1 ELSE 0)

\* "A restore borrows committed bytes read-only until the restore
\* finishes."  The request holds its pin from the plan to the end of
\* continueStartSlot, also when a resident sequence wins, and no longer.
PinScope == job.pinned <=> (job.kind = "seed" /\ job.pc = "queued")

\* "Protect it while restoring".
PinnedProtected == ent.pins > 0 => Visible

\* "never advance it with user content."  The entry holds exactly the
\* System prefix or nothing, and its draft bytes are that prefix's.
SystemPure ==
    /\ ent.tok <=> ent.bytes # 0
    /\ ent.bytes \in {0, Sys}
    /\ ent.draft \in {0, ent.bytes}

\* "Keep a checkpoint hidden while metadata and bytes disagree."  The
\* digest is what a planner or a read-only borrower matches on.  A request
\* that restarted from the entry and failed, was cancelled or read short
\* leaves no digest behind.
WorkingConsistent ==
    ses.dig => /\ ses.meta > 0 /\ ses.bytes = ses.meta
               /\ ses.draft \in {0, ses.meta}

\* "A writer reserves the session across queueing, restore and
\* publication."  No request ends holding it and nobody else frees it.
ReservationOwned == ses.reserved <=> job.held

\* "Only use an independently rendered, nonempty, eligible System prefix
\* if it exactly prefixes the stable input."  Whatever seeded the slot
\* (the entry, the session or a resident), the sequence is the prefix the
\* request believes it is, and the drafter's coverage is that or nothing.
LiveMatchesPlan ==
    /\ job.pc = "prep" => slot.seq = job.pos /\ Prefix(job.pos, job.tgt)
    /\ job.pc \in {"committed", "pub", "inv", "gen"} => slot.seq = job.tgt
    /\ slot.dseq \in {0, slot.seq}
    /\ job.pc \in {"idle", "queued"} /\ ~slot.res => slot = EmptySlot

\* An imcdefer build may skip the snapshot only when "the runtime can
\* recover the earlier state": the session still publishes the checkpoint
\* the request planned to fall back on.  A System restart has a restore
\* position but an empty session, so it must not defer.
DeferredHasFallback ==
    job.deferred => /\ job.exp > 0 /\ ses.dig
                    /\ ses.meta = job.exp /\ ses.bytes = job.exp

\* Manual 5.7, "Slot-only reuse": "Slot-only mode keeps no portable
\* sessions, separate System entries or rollback points."  With
\* imc-ram-copy false no request reserves, pins, builds, commits, snapshots
\* or publishes: there is no session or entry to do it to.
SlotOnlyUntouched ==
    ~ram => /\ ent = EmptyEntry /\ ses = EmptySession /\ ~other
            /\ job.kind \in {"none", "slot"}
            /\ ~job.held /\ ~job.pinned /\ ~job.bnd /\ ~job.deferred
            /\ job.pc \notin {"committed", "pub", "inv"}
=============================================================================
