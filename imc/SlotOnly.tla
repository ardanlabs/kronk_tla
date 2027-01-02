------------------------------ MODULE SlotOnly ------------------------------
(* Slot-only IMC reuse in sdk/kronk/model (imc-ram-copy false,             *)
(* Config.IMCRAMCopy): which idle slot a request is given, what it reuses  *)
(* there and what it leaves behind.  Manual 5.7, "Slot-only reuse", and    *)
(* 20.5.4 state the rules; the invariants at the end are those rules.      *)
(*                                                                         *)
(* In this mode initGenerationRuntime allocates no session and no System   *)
(* entry.  processIMCTokenPlan returns a "resident-only" plan: the stable  *)
(* input bounds what may be reused, the whole prompt stays the tail and    *)
(* the job carries no session (imcSessionID -1).  The only reusable state  *)
(* is the resident sequence a delivered text request leaves on its slot.   *)
(* imcsystem/SystemSeed.tla follows one such request on one slot, with a   *)
(* drafter; this module has several slots and concurrent requests, and     *)
(* adds the choice of slot.                                                *)
(*                                                                         *)
(* A content is a number, as in SystemSeed.tla.  0 is empty and 1 is the   *)
(* prefix every prompt shares (a System prompt, or only the template's     *)
(* first tokens).  For conversation c and turn t, T(c,t) is the stable     *)
(* input and T(c,t)+1 the prompt with its answer, which the next turn      *)
(* extends.  Lvl is the token count.                                       *)
(*                                                                         *)
(* One batch-loop goroutine runs every step below except Plan, Cancel and  *)
(* Abandon.  Each action is one batch-loop call, or the part of one        *)
(* between two reads of the request context.  Assign is fillSlots for one  *)
(* job: selectIdleSlot, startSlot and continueStartSlot.                   *)
(*                                                                         *)
(* selectIdleSlot changed in Kronk 581c33c3 (issue 1366).  EmptyFirst      *)
(* TRUE is that rule: while an empty slot is idle, a slot that holds a     *)
(* history is taken only by a request that matches the whole stable input  *)
(* of that history.  EmptyFirst FALSE is the rule of Kronk 033df590, kept  *)
(* for the recorded trace in SlotOnlyKnown.cfg.                            *)
(*                                                                         *)
(* Left out on purpose: drafters and the reasoning recovery point          *)
(* (rewind is off with either, and SystemSeed.tla has the drafter); the    *)
(* queue bound and the order of pending jobs; parked deliveries and the    *)
(* batch-assembly quarantine (batch/ and media/ model them; a slot they    *)
(* hold is busy here); native removal that fails (clearResidentSequence    *)
(* drops the record first and reports the error; a slot-only start on a    *)
(* slot without a record does not clear again); model unload.              *)
(*                                                                         *)
(* Run:  the command is at the top of each .cfg file                       *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS
    \* @type: Int;
    NSlots,       \* batchEngine.slots
    \* @type: Set(Str);
    Jobs,         \* concurrent requests
    \* @type: Int;
    Convs,        \* conversations that share the first tokens
    \* @type: Int;
    Turns,        \* turns per conversation
    \* @type: Int;
    MaxPlans,     \* bound: requests planned in one run
    \* @type: Set(Bool);
    RewindModes,  \* TRUE: canRewindResident (full attention, no drafter)
    \* @type: Bool;
    EmptyFirst    \* TRUE: selectIdleSlot of Kronk 581c33c3; FALSE: 033df590

ASSUME /\ NSlots \in Nat \ {0}
       /\ Convs \in Nat \ {0} /\ Turns \in Nat \ {0} /\ MaxPlans \in Nat
       /\ RewindModes \subseteq BOOLEAN /\ RewindModes # {}
       /\ EmptyFirst \in BOOLEAN

VARIABLES
    \* @type: Int -> {seq: Int, rec: Int, busy: Bool};
    slot,     \* slot[s]: the native sequence, resident.tokens (0 if nil), in use
    (* @type: Str -> {pc: Str, kind: Str, tgt: Int, at: Int, pos: Int,
                      cancelled: Bool}; *)
    job,      \* job[j]: one request
    \* @type: Bool;
    rewind,   \* fixed for a run
    \* @type: Int;
    left,     \* requests still to plan
    \* @type: Int;
    newest,   \* the idle slot whose history was stored last, 0 if none
    \* @type: Bool;
    taken,    \* history: see IdleHistoryKept
    \* @type: Bool;
    skipped,  \* history: see OwnHistoryUsed
    \* @type: Bool;
    dropped   \* history: see NewestHistoryKept

vars == <<slot, job, rewind, left, newest, taken, skipped, dropped>>

\* The history variables, for the steps that leave them alone.
\* @type: <<Bool, Bool, Bool>>;
hist == <<taken, skipped, dropped>>

Slots == 1..NSlots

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

EmptySlot == [seq |-> 0, rec |-> 0, busy |-> FALSE]

(* The fields of a job:                                                    *)
(*   kind   "text": a resident-only plan (residentTextEligible);           *)
(*          "plain": a request that cannot use a resident (below           *)
(*          cache-min-tokens, imc_ignore, imc_readonly, media)             *)
(*   tgt    the stable input (imcNewCachedTokens), which ends one token    *)
(*          before the prompt does                                         *)
(*   at     the slot it runs on, 0 before startSlot                        *)
(*   pos    where its prefill started (cacheIdx)                           *)
IdleJob ==
    [pc |-> "idle", kind |-> "none", tgt |-> 0, at |-> 0, pos |-> 0,
     cancelled |-> FALSE]

PCs == {"idle", "queued", "fill", "gen"}

Kinds == {"none", "text", "plain"}

TypeOK ==
    /\ slot \in [Slots -> [seq : 0..MaxCode, rec : 0..MaxCode, busy : BOOLEAN]]
    /\ job \in [Jobs -> [pc : PCs, kind : Kinds, tgt : 0..MaxCode,
                         at : 0..NSlots, pos : 0..MaxCode,
                         cancelled : BOOLEAN]]
    /\ rewind \in BOOLEAN
    /\ left \in 0..MaxPlans
    /\ newest \in 0..NSlots
    /\ taken \in BOOLEAN /\ skipped \in BOOLEAN /\ dropped \in BOOLEAN

Init ==
    /\ slot = [s \in Slots |-> EmptySlot]
    /\ job = [j \in Jobs |-> IdleJob]
    /\ rewind \in RewindModes
    /\ left = MaxPlans
    /\ newest = 0
    /\ taken = FALSE /\ skipped = FALSE /\ dropped = FALSE

-----------------------------------------------------------------------------
\* prepareCacheAndPrompt and submitToBatchEngine.  The planner touches no
\* shared state in this mode.
Plan(j, k, g) ==
    /\ job[j].pc = "idle" /\ left > 0
    /\ k \in {"text", "plain"} /\ g \in Targets
    /\ job' = [job EXCEPT ![j] = [IdleJob EXCEPT !.pc = "queued", !.kind = k,
                                                 !.tgt = g]]
    /\ left' = left - 1
    /\ UNCHANGED <<slot, rewind, newest, hist>>

\* failJob: cancelled in the queue, or the engine is stopping.
Abandon(j) ==
    /\ job[j].pc = "queued"
    /\ job' = [job EXCEPT ![j] = IdleJob]
    /\ UNCHANGED <<slot, rewind, left, newest, hist>>

\* slotAvailable.
Idle == {s \in Slots : ~slot[s].busy}

\* matchResident, the boundary the backend can use: the common prefix of the
\* resident and the prompt, within the stable input.  Without rewind only a
\* resident that is wholly a prefix counts.  imcRestorePosition is 0 in
\* this mode, so nothing else outranks a match.
Match(j, s) ==
    LET c == Common(slot[s].rec, job[j].tgt)
    IN  IF job[j].kind # "text" \/ c = 0 THEN 0
        ELSE IF c # slot[s].rec /\ ~rewind THEN 0
        ELSE c

\* residentSequence.stableTokens: the stable input of the request that left
\* the history, which ends one token before its prompt did.
Stable(k) == IF k <= 1 THEN k ELSE k - 1

\* The 581c33c3 test for keeping a request on a populated slot while an
\* empty one is idle: the usable match reaches the resident's whole stable
\* input (match.position >= resident.stableTokens).  The next turn of the
\* conversation and a repeat of its last request pass.  A request that
\* shares less does not: another conversation, or the same conversation
\* after a change before the end of its previous input.
Continues(j, s) ==
    /\ Match(j, s) > 0
    /\ Lvl(Match(j, s)) >= Lvl(Stable(slot[s].rec))

\* selectIdleSlot.  Each candidate is the first slot with the longest
\* usable prefix of its kind.  033df590: cmp.Or(reusable, continuation,
\* empty, first).  581c33c3: while an empty slot is idle, cmp.Or(
\* continuation, empty); with none, the old order.  The session
\* continuation needs a planned restore position, which a resident-only
\* plan never has.
Choice(j) ==
    LET len(s)   == Lvl(Match(j, s))
        longest(S) ==
            {s \in S : \A t \in S :
                 len(t) < len(s) \/ (len(t) = len(s) /\ s <= t)}
        reusable == longest({s \in Idle : len(s) > 0})
        cont     == longest({s \in Idle : Continues(j, s)})
        empty    == {s \in Idle : /\ slot[s].rec = 0
                                  /\ \A t \in Idle : slot[t].rec = 0 => s <= t}
        first    == {s \in Idle : \A t \in Idle : s <= t}
    IN  IF EmptyFirst /\ empty # {}
        THEN (IF cont # {} THEN cont ELSE empty)
        ELSE IF reusable # {} THEN reusable
        ELSE IF empty # {} THEN empty
        ELSE first

\* Slot s holds the history of a conversation other than the one asking.
Foreign(j, s) ==
    slot[s].rec > Sys /\ ConvOf(slot[s].rec) # ConvOf(job[j].tgt)

\* fillSlots gives the job a slot, then startSlot and continueStartSlot.
\* prepareSlotSequence clears a resident the job cannot use.  rw is
\* resumeResidentSequence's validation of a match: on success the record is
\* consumed and the sequence cut to the match.  Otherwise a resident that
\* lost is cleared (clearResidentSequence); a slot with no record is left
\* as it is, because imcCacheHit skips clearNativeSequence.  A plain job
\* always clears.  The prefill then starts at the match, or at 0.
Assign(j, rw) ==
    /\ job[j].pc = "queued"
    /\ \E s \in Choice(j) :
         LET p == Match(j, s)
         IN  /\ taken' = (taken \/ (/\ Foreign(j, s)
                                    /\ \E t \in Idle : slot[t].rec = 0))
             /\ skipped' = (skipped \/ \E t \in Idle :
                                          /\ Match(j, t) > Sys
                                          /\ Lvl(Match(j, t)) > Lvl(p))
             /\ dropped' = (dropped \/
                   (/\ job[j].kind = "text" /\ Foreign(j, s) /\ newest = s
                    /\ \E t \in Idle : /\ Foreign(j, t)
                                       /\ ConvOf(slot[t].rec) # ConvOf(slot[s].rec)))
             /\ newest' = (IF newest = s THEN 0 ELSE newest)
             /\ IF p > 0 /\ rw
                THEN /\ slot' = [slot EXCEPT ![s] = [seq |-> p, rec |-> 0,
                                                     busy |-> TRUE]]
                     /\ job' = [job EXCEPT ![j].pc = "fill", ![j].at = s,
                                           ![j].pos = p]
                ELSE /\ slot' = [slot EXCEPT ![s] =
                                   [seq |-> IF slot[s].rec # 0
                                               \/ job[j].kind = "plain"
                                            THEN 0 ELSE slot[s].seq,
                                    rec |-> 0, busy |-> TRUE]]
                     /\ job' = [job EXCEPT ![j].pc = "fill", ![j].at = s,
                                           ![j].pos = 0]
    /\ UNCHANGED <<rewind, left>>

\* processBatch: the prompt from pos on is decoded (several chunks in the
\* code; nothing else can use the slot between them).
Fill(j) ==
    /\ job[j].pc = "fill" /\ ~job[j].cancelled
    /\ slot' = [slot EXCEPT ![job[j].at].seq = job[j].tgt]
    /\ job' = [job EXCEPT ![j].pc = "gen"]
    /\ UNCHANGED <<rewind, left, newest, hist>>

\* A start that fails after the slot was chosen, a failed decode or a
\* cancelled prefill: finishSlot, and finishResidentSequence clears.
FillEnd(j) ==
    /\ job[j].pc = "fill"
    /\ slot' = [slot EXCEPT ![job[j].at] = EmptySlot]
    /\ job' = [job EXCEPT ![j] = IdleJob]
    /\ UNCHANGED <<rewind, left, newest, hist>>

\* finishSlot.  finishResidentSequence keeps the sequence only for a
\* delivered, uncancelled text request whose decoded history reaches the
\* native position; every other request leaves the slot empty.
Finish(j, retain) ==
    LET kept == retain /\ ~job[j].cancelled /\ job[j].kind = "text"
    IN  /\ job[j].pc = "gen"
        /\ slot' = [slot EXCEPT ![job[j].at] =
                      IF kept THEN [seq |-> job[j].tgt + 1,
                                    rec |-> job[j].tgt + 1, busy |-> FALSE]
                      ELSE EmptySlot]
        /\ newest' = (IF kept THEN job[j].at ELSE newest)
        /\ job' = [job EXCEPT ![j] = IdleJob]
        /\ UNCHANGED <<rewind, left, hist>>

\* The client goes away or the deadline passes.
Cancel(j) ==
    /\ job[j].pc # "idle" /\ ~job[j].cancelled
    /\ job' = [job EXCEPT ![j].cancelled = TRUE]
    /\ UNCHANGED <<slot, rewind, left, newest, hist>>

Next ==
    \E j \in Jobs :
        \/ \E k \in {"text", "plain"}, g \in Targets : Plan(j, k, g)
        \/ Abandon(j)
        \/ \E rw \in BOOLEAN : Assign(j, rw)
        \/ Fill(j) \/ FillEnd(j)
        \/ \E retain \in BOOLEAN : Finish(j, retain)
        \/ Cancel(j)

-----------------------------------------------------------------------------
Running(s) == {j \in Jobs : job[j].pc \in {"fill", "gen"} /\ job[j].at = s}

\* A slot runs one request at a time, and a request in a slot owns it.
SlotOwned ==
    /\ \A s \in Slots : slot[s].busy <=> Running(s) # {}
    /\ \A i, j \in Jobs : i # j /\ job[i].pc \in {"fill", "gen"}
                          /\ job[j].pc \in {"fill", "gen"}
                          => job[i].at # job[j].at

\* 20.5.4: "Reuse requires an exact token prefix".  Whatever the request
\* kept of the slot's sequence is a prefix of its own prompt, and after
\* prefill the sequence is its prompt.
OwnPrefixOnly ==
    \A j \in Jobs :
        /\ job[j].pc = "fill" => /\ slot[job[j].at].seq = job[j].pos
                                 /\ Prefix(job[j].pos, job[j].tgt)
        /\ job[j].pc = "gen" => slot[job[j].at].seq = job[j].tgt

\* 20.5.4: "Cancellation and errors clear the affected state".  An idle
\* slot's native sequence is exactly what its record says, and empty when
\* it has none.  The slot-only start of a request on a slot without a
\* record depends on this: it does not clear the sequence itself.
ResidentIsNative ==
    \A s \in Slots : /\ ~slot[s].busy => slot[s].seq = slot[s].rec
                     /\ slot[s].busy => slot[s].rec = 0

\* Manual 5.7: slot-only reuse is "for a text conversation that normally
\* stays on one slot", and a resident is the only copy of its history.  A
\* request is not given a slot that holds another conversation's history
\* while an empty slot is idle.
\*
\* Holds with EmptyFirst (Kronk 581c33c3).  Violated with the rule of
\* 033df590 when the model can rewind (RewindModes has TRUE): two prompts
\* always share their first tokens, so selectIdleSlot counted the other
\* conversation's slot as reusable and preferred it to the empty one
\* (Kronk issue 1366; SlotOnlyKnown.cfg).
IdleHistoryKept == ~taken

\* fillSlots: "Prefer the idle slot with the longest usable resident
\* prefix", and manual 5.7: "When no available slot can resume the prompt,
\* Kronk processes it from the beginning."  A request is not started on a
\* slot where it reuses less than an idle slot holds of its own
\* conversation.  More than the shared prefix is its own history here.
\*
\* Holds with the rule of 033df590.  Violated with EmptyFirst when the
\* model can rewind: a request shares most of its conversation's history
\* but not the whole previous input (in the Go code, the last message was
\* edited, an earlier turn is asked again, or the template renders the
\* previous input differently once a message follows it).  Its own slot
\* could be cut back to the shared part, but the match is below
\* stableTokens, so the request goes to the empty slot and is processed
\* from the first token.  The old history stays on its slot.
OwnHistoryUsed == ~skipped

\* No Kronk document states this one; it records what the unchanged order
\* costs once no slot is empty.  Of two idle slots that hold the histories
\* of two other conversations, a text request is not given the one stored
\* last.
\*
\* Violated under both rules.  Every foreign history matches the shared
\* first tokens, and the first slot with the longest match wins, whatever
\* its age; when the model cannot rewind nothing matches and the first
\* slot wins.  Conversations A and B finish on slots 1 and 2, A last.  C
\* starts and takes slot 1.  A's next turn takes slot 1 back from C, and
\* C's next turn does the same to A: A and C process their whole prompts
\* every turn while B's history, which nobody asks for, stays on slot 2.
\* A slot is empty again only after a request that fails, is cancelled or
\* cannot leave a resident.
NewestHistoryKept == ~dropped
=============================================================================
