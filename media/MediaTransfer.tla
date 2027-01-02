---------------------------- MODULE MediaTransfer ----------------------------
(***************************************************************************)
(* A focused scenario for the direct media transfer of the generation     *)
(* engine: what one native batch holds when llama.Process decodes it, and  *)
(* how long the projector output behind it lives.  It covers              *)
(* sdk/kronk/model/batchgen_media_transfer.go (encodeMedia, stage,         *)
(* stageHost, close), batch_ext.go (mediaRows, clear, truncate,            *)
(* addOwnedEntry, render, process), batchgen_prefill_media.go              *)
(* (planMediaSlot, stageMediaSlot, processIsolatedMediaSlot,               *)
(* processIsolatedMediaChunk), batchgen_decode.go (decodeMediaEmbeddings,  *)
(* processPrefillBatch, processTargetBatch, stageMRoPEText),               *)
(* caching_imc_media.go (advanceIMCMediaChunk), batchgen_imc_prepare.go    *)
(* (decodeTokensIntoCache, decodeIMCText, the error path of                *)
(* advanceIMCMediaPreparation) and the order of                            *)
(* processBatch in batchgen_engine.go (beginBatch, admitBatch,             *)
(* stageGeneration, stageTextPrefill, stageMediaPrefill, decodeBatch,      *)
(* commitBatch, then the isolated media slot).                             *)
(*                                                                         *)
(* The contract in one paragraph.  encodeMedia runs the projector once     *)
(* per image or audio chunk into an mtmd.Batch that the caller must free   *)
(* exactly once (close), while the slot's input chunks are still alive.    *)
(* stage puts rows of that chunk into an extendedBatch.  The host path     *)
(* copies them into Go entries.  The direct path renders the entries that  *)
(* are already there into the native batch, lets                           *)
(* mtmd.BatchTransferOutput append the media rows natively, and records    *)
(* them in mediaRows; from then on render does nothing and addOwnedEntry   *)
(* fails, so direct media must be the last contribution of a tray.  The    *)
(* shared tray (e.batch) closes the projection when stageMediaSlot         *)
(* returns, before the tray is decoded; the isolated tray (e.mropeBatch)   *)
(* decodes a chunk in ranges of at most NBatch rows and closes after the   *)
(* last one.  A rejected transfer falls back to the host path with the     *)
(* same projection.                                                        *)
(*                                                                         *)
(* A tray is a list of blocks, one per contribution: the owning slot, the  *)
(* row index it starts at, its first position, its row count, whether its  *)
(* last row asks for logits, and whether the rows are a copy.  entries is  *)
(* the Go list, native the llama BatchExt.  Only render and the transfer   *)
(* change native; clear and truncate do not.                               *)
(*                                                                         *)
(* Every step runs on the engine goroutine.  The only other participant    *)
(* is a client that cancels, which the engine reads at fixed points, so    *)
(* an action is one Go function (or one loop pass) with its outcome        *)
(* chosen: a failed encode, a rejected transfer, a failure after the       *)
(* transfer changed the native batch, a failed render, a failed host       *)
(* copy, a failed decode.  Where a function is two actions, a rule looks   *)
(* at the state between them: StageMedia and ReturnMedia (the projection   *)
(* is closed by the defer, then a failed slot is finished), RunRange and   *)
(* CloseRun (the decode loop, then media.close and the slot's fate).       *)
(*                                                                         *)
(* Assumption, as a constant: TransferCopies.  TRUE says                   *)
(* mtmd_batch_transfer_output copies the rows into the destination batch   *)
(* (the b13753 libmtmd does: llama_batch_ext_add_embd_tensor allocates a   *)
(* buffer in the batch and copies the rows; the b13875 sources Kronk       *)
(* 033df590 pins were not read).  With FALSE the destination               *)
(* would borrow projector memory and NoDanglingRows fails on the shared    *)
(* tray, which closes the projection before it decodes.                    *)
(*                                                                         *)
(* Every tray goes through render and llama.Process (processTargetBatch).  *)
(* That includes the text of a text-only IMC preparation                   *)
(* (decodeTokensIntoCache), which stages on e.mropeBatch like the text     *)
(* chunk of a media preparation: a Prep slot of shape "tt" is such a       *)
(* prompt, decoded in two chunks.                                          *)
(*                                                                         *)
(* Left out on purpose: token values and embedding contents; M-RoPE        *)
(* position planes (one position per row; MTMD and the host path agree on  *)
(* the chunk base plus the row offset); non-causal chunks, which are       *)
(* always isolated and fit one range (validateMediaBatchCapacity);         *)
(* requests with more than one sequence ID and requests with a draft or    *)
(* MTP model (both use the host path, Direct = FALSE here); a text chunk   *)
(* longer than one row (chunkTokIdx); a text slot stands for a text        *)
(* prefill and, with TextChunk = 1, for a generating slot's one row per    *)
(* tray, so there is one of them; which media slot the cursor picks (any); *)
(* why a chunk that fits is isolated (input mixing, the prefill limit:     *)
(* any fitting chunk may be either); rows of a slot finished during        *)
(* assembly (batchReleased); decodes still in flight: processTargetBatch   *)
(* may leave an output-free text tray, or a text-only IMC chunk, to        *)
(* complete at the next state boundary (waitForPendingDecode), and the     *)
(* next render clears the native batch meanwhile.  The model takes         *)
(* llama.Process to have read the batch when it returns (b13753 copies     *)
(* the inputs before it computes the graph); a tray with embedding rows    *)
(* or a logits request is never deferred.  Also left out: the media        *)
(* worker and shutdown                                                     *)
(* (MediaPrepare); the IMC prefix cursor, which can skip a cached chunk;   *)
(* generation after the prompt (a request ends when its prompt is          *)
(* decoded).                                                               *)
(*                                                                         *)
(* Run:  the command is at the top of MediaTransfer.cfg (two media         *)
(* requests) and MediaTransferPrep.cfg (a media request and an IMC         *)
(* preparation).  AMediaTransfer.cfg is the smaller scenario Apalache      *)
(* checks to its full depth.                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    \* @type: Set(Str);
    Text,              \* slots with a text prompt (or one generated row a tray)
    \* @type: Set(Str);
    Media,             \* slots whose prompt has an image, prefilled by the engine
    \* @type: Set(Str);
    Prep,              \* slots whose prompt IMC preparation decodes
    \* @type: Str;
    NoSlot,
    \* @type: Int;
    Capacity,          \* llama.NBatch: rows of e.batch and of e.mropeBatch
    \* @type: Int;
    TextRows,          \* rows of a text slot's prompt
    \* @type: Int;
    TextChunk,         \* rows a text slot may add to one tray
    \* @type: Set(Int);
    ImageRows,         \* rows an image chunk may have
    \* @type: Set(Str);
    Shapes,            \* "i" image; "ti" text, image; "it" image, text;
                       \* "tt" two text chunks, no image (Prep only)
    \* @type: Set(Bool);
    Direct,            \* encodedMedia.direct: no draft and mtmd.HasBatchTransfer
    \* @type: Bool;
    TransferCopies,    \* assumption: the transfer copies rows into the batch
    \* @type: Bool;
    TransferCanReject, \* TRUE: mtmd.BatchTransferOutput may return an error
    \* @type: Bool;
    StageCanFail,      \* TRUE: render, set-logits or the host copy may fail
    \* @type: Bool;
    EncodeCanFail,     \* TRUE: encodeMedia may fail
    \* @type: Bool;
    DecodeCanFail,     \* TRUE: llama.Process may fail
    \* @type: Int;
    MaxCancels         \* how many clients may cancel in one run

\* For a config without slots of one kind: Prep <- NoSlots.
\* @type: Set(Str);
NoSlots == {}

Slots == Text \cup Media \cup Prep
Imaged == Media \cup Prep

ASSUME /\ Text \cap Media = {} /\ Text \cap Prep = {} /\ Media \cap Prep = {}
       /\ Cardinality(Text) <= 1 /\ NoSlot \notin Slots
       /\ Capacity > 0 /\ TextRows > 0 /\ TextChunk > 0
       /\ \A n \in ImageRows : n > 0
       /\ Shapes \subseteq {"i", "ti", "it", "tt"}

VARIABLES
    \* @type: Str;
    pc,         \* where the engine goroutine is in processBatch
    (* @typeAlias: req = {active: Bool, err: Str, left: Int, chunk: Int,
                          past: Int, chunks: Str};
       @type: Str -> $req; *)
    slot,       \* left: text rows to stage; chunk: chunkIdx + 1; past: nPast
    \* @type: Str -> Str;
    shape,      \* the chunks of a media prompt
    \* @type: Str -> Int;
    size,       \* rows of its image chunk
    \* @type: Bool;
    xfer,       \* what encodeMedia sets direct to
    (* @typeAlias: block = {slot: Str, start: Int, base: Int, n: Int,
                            out: Bool, own: Bool};
       @typeAlias: batch = {entries: Seq($block), native: Seq($block),
                            rows: Int, nrows: Int, mrows: Int};
       @type: $batch; *)
    tray,       \* e.batch
    \* @type: $batch;
    iso,        \* e.mropeBatch
    \* @type: Seq($block);
    promised,   \* the rows the scheduler staged in the tray, by contribution
    \* @type: Str -> {n: Int, idx: Int};
    staged,     \* progress to commit: rows and the output index or -1
    \* @type: Str;
    isolated,   \* batchPrefill.isolated
    \* @type: {slot: Str, st: Str, direct: Bool};
    media,      \* the encodedMedia in use: none, live, freed or leak
    \* @type: {slot: Str, first: Int, err: Str, ret: Str};
    run,        \* decodeMediaEmbeddings: the next row and the first error
    \* @type: {slot: Str, err: Str};
    pend,       \* what stageMediaSlot returns
    (* @type: {rows: Seq($block), want: Seq($block), live: Bool,
               outs: Set({slot: Str, idx: Int})}; *)
    last,       \* the last successful llama.Process, for the rules
    \* @type: Str -> Int;
    kv,         \* rows of the slot's sequence in the context
    \* @type: Set(Str);
    torn,       \* slots that had a row decoded at the wrong position
    \* @type: Set(Str);
    cancelled   \* slots whose job.ctx is done

vars == <<pc, slot, shape, size, xfer, tray, iso, promised, staged, isolated,
          media, run, pend, last, kv, torn, cancelled>>

\* @type: (Int, Int) => Int;
Min(a, b) == IF a < b THEN a ELSE b

(***************************************************************************)
(* batch_ext.go                                                            *)
(***************************************************************************)
\* @type: $batch;
EmptyBatch == [entries |-> <<>>, native |-> <<>>, rows |-> 0, nrows |-> 0, mrows |-> 0]

\* @type: (Str, Int, Int, Int, Bool) => $block;
Block(s, start, base, n, out) ==
    [slot |-> s, start |-> start, base |-> base, n |-> n, out |-> out, own |-> TRUE]

\* len: Go entries plus transferred rows.
\* @type: ($batch) => Int;
BLen(b) == b.rows + b.mrows

\* clear and truncate reset the Go side only. The native batch keeps its
\* rows until the next render clears it.
\* @type: ($batch) => $batch;
Clear(b) == [b EXCEPT !.entries = <<>>, !.rows = 0, !.mrows = 0]

\* truncate(batchStart) back to k entries holding r rows: "A staged media
\* contribution rolls back as a whole." A length past the Go entries is an
\* error that changes nothing.
\* @type: ($batch, Int, Int) => $batch;
Truncate(b, k, r) ==
    IF r > b.rows THEN b
    ELSE [b EXCEPT !.entries = SubSeq(@, 1, k), !.rows = r, !.mrows = 0]

\* addOwnedEntry, once per row of the block. The caller has checked
\* mediaRows and the capacity.
\* @type: ($batch, $block) => $batch;
AddEntry(b, blk) == [b EXCEPT !.entries = Append(@, blk), !.rows = @ + blk.n]

\* render: nothing after a direct transfer; otherwise BatchExtClear and one
\* native row per entry, at the entry's own index.
\* @type: ($batch) => $batch;
Render(b) == IF b.mrows # 0 THEN b ELSE [b EXCEPT !.native = b.entries, !.nrows = b.rows]

\* mtmd.BatchTransferOutput: the rows go after whatever the native batch
\* holds, and the first index is returned.
\* @type: ($batch, $block) => $batch;
Transfer(b, blk) ==
    [b EXCEPT !.native = Append(@, [blk EXCEPT !.start = b.nrows]), !.nrows = @ + blk.n]

(***************************************************************************)
(* batchgen_media_transfer.go                                              *)
(***************************************************************************)
\* The outcomes of one stage call.
\* @type: (Bool, Bool) => Set(Str);
Hows(direct, out) ==
    IF direct
    THEN {"ok"} \cup (IF TransferCanReject THEN {"reject"} ELSE {})
                \cup (IF TransferCanReject /\ StageCanFail THEN {"rejectfail"} ELSE {})
                \cup (IF StageCanFail THEN {"render"} ELSE {})
                \cup (IF StageCanFail /\ out THEN {"after"} ELSE {})
    ELSE {"ok"} \cup (IF StageCanFail THEN {"hostfail"} ELSE {})

\* encodedMedia.stage(b, first, end, seqIDs, output) for a chunk based at
\* base. err is "" on success; direct is the flag after the call.
\* "order" is "media already transferred" or "batch already has
\* transferred rows", "range" the invalid range, "index" a native index
\* that is not the Go length.
\* @type: ($batch, Str, Int, Int, Bool, Int, Bool, Str) => {b: $batch, err: Str, direct: Bool};
Stage(b, s, first, end, out, base, direct, how) ==
    LET n == end - first
        \* MTMD takes the chunk's base and adds the offset; linearPositions
        \* indexes the whole chunk's positions with the same offset.
        blk == Block(s, BLen(b), base + first, n, out)
        fits == n <= Capacity - BLen(b)
        \* stageHost and appendEmbeddingRange on h.
        Host(h, tag) ==
            IF tag = "hostfail" THEN [b |-> h, err |-> "stage", direct |-> FALSE]
            ELSE IF ~fits THEN [b |-> h, err |-> "range", direct |-> FALSE]
            ELSE IF h.mrows # 0 THEN [b |-> h, err |-> "order", direct |-> FALSE]
            ELSE [b |-> AddEntry(h, blk), err |-> "", direct |-> FALSE]
    IN  IF ~direct THEN Host(b, how)
        ELSE IF b.mrows # 0 THEN [b |-> b, err |-> "order", direct |-> TRUE]
        ELSE IF ~fits THEN [b |-> b, err |-> "range", direct |-> TRUE]
        ELSE IF how = "render"
        THEN \* a failed render leaves the native batch cleared
             [b |-> [b EXCEPT !.native = <<>>, !.nrows = 0], err |-> "stage", direct |-> TRUE]
        ELSE LET r == Render(b)
                 t == Transfer(r, [blk EXCEPT !.own = TransferCopies])
             IN  IF how = "reject" THEN Host(r, "ok")
                 ELSE IF how = "rejectfail" THEN Host(r, "hostfail")
                 ELSE IF r.nrows # BLen(r) THEN [b |-> t, err |-> "index", direct |-> TRUE]
                 ELSE IF how = "after"
                 THEN \* BatchExtSetOutputLogits failed: the rows are in the
                      \* native batch but mediaRows is still 0
                      [b |-> t, err |-> "stage", direct |-> TRUE]
                 ELSE [b |-> [t EXCEPT !.mrows = n], err |-> "", direct |-> TRUE]

\* encodeMedia: one projection. A second one while the first is live would
\* lose the first handle.
Encode(s, direct) ==
    media' = [slot |-> s, st |-> IF media.st = "live" THEN "leak" ELSE "live", direct |-> direct]

\* close: mtmd.BatchFree, then the handle is zeroed. BatchFree(0) does
\* nothing, so a second close of the same encodedMedia is harmless.
Closed == [media EXCEPT !.st = IF @ = "live" THEN "freed" ELSE @]

(***************************************************************************)
(* Requests                                                                *)
(***************************************************************************)
NumChunks(s) == IF shape[s] = "i" THEN 1 ELSE 2
IsImage(s, c) == shape[s] = "i" \/ (shape[s] = "ti" /\ c = 2) \/ (shape[s] = "it" /\ c = 1)
ChunkRows(s, c) == IF IsImage(s, c) THEN size[s] ELSE 1
Total(s) == IF s \in Text THEN TextRows
            ELSE IF shape[s] = "i" THEN size[s]
            ELSE IF shape[s] = "tt" THEN 2 ELSE size[s] + 1

\* finishSlot: freeSlotResources frees the input chunks.
\* @type: ($req, Str) => $req;
Fin(r, e) == [r EXCEPT !.active = FALSE, !.err = e,
                       !.chunks = IF @ = "alive" THEN "freed" ELSE @]

\* commit of n decoded rows. The request ends when its prompt is in.
\* @type: ($req, Str, Int) => $req;
Advance(r, s, n) ==
    IF s \in Text
    THEN LET q == [r EXCEPT !.left = @ - n, !.past = @ + n]
         IN  IF q.left = 0 THEN Fin(q, "") ELSE q
    ELSE LET q == [r EXCEPT !.chunk = @ + 1, !.past = @ + n]
         IN  IF q.chunk > NumChunks(s) THEN Fin(q, "") ELSE q

\* What a successful llama.Process of these native rows does.
\* @type: (Seq($block), Str) => Set(Int);
Touched(nat, s) == {i \in DOMAIN nat : nat[i].slot = s}

\* @type: (Seq($block)) => Str -> Int;
KVAfter(nat) ==
    [s \in Slots |->
        LET I == Touched(nat, s)
        IN  IF I = {} THEN kv[s] ELSE kv[s] + nat[CHOOSE i \in I : TRUE].n]

\* @type: (Seq($block)) => Set(Str);
TornAfter(nat) ==
    torn \cup {s \in Slots : \/ Cardinality(Touched(nat, s)) > 1
                             \/ \E i \in Touched(nat, s) : nat[i].base # kv[s]}

\* Every row is a copy, or its projection has not been freed.
\* @type: (Seq($block)) => Bool;
Backed(nat) ==
    \A i \in DOMAIN nat : nat[i].own \/ (media.st = "live" /\ media.slot = nat[i].slot)

(***************************************************************************)
(* processBatch                                                            *)
(***************************************************************************)
\* Where the loop goes next: a stage with nothing to do is skipped, an
\* empty tray is not decoded, and the isolated slot comes last.
\* @type: (Str) => Str;
AfterDecode(isoSlot) == IF isoSlot # NoSlot THEN "iso" ELSE "begin"
\* @type: ($batch, Str) => Str;
AfterMedia(b, isoSlot) == IF BLen(b) > 0 THEN "decode" ELSE AfterDecode(isoSlot)
\* @type: (Str -> $req, $batch) => Str;
AfterText(sl, b) ==
    IF \E m \in Media : sl[m].active THEN "media" ELSE AfterMedia(b, NoSlot)
\* @type: (Str -> $req, $batch) => Str;
AfterAdmit(sl, b) ==
    IF \E t \in Text : sl[t].active THEN "text" ELSE AfterText(sl, b)

NoStage == [n |-> 0, idx |-> -1]

Init ==
    /\ pc = "begin"
    /\ slot = [s \in Slots |->
                 [active |-> TRUE, err |-> "", left |-> IF s \in Text THEN TextRows ELSE 0,
                  chunk |-> 1, past |-> 0,
                  chunks |-> IF s \in Text THEN "none" ELSE "alive"]]
    /\ shape \in [Imaged -> Shapes]
    \* A media request has an image; only IMC preparation replays plain text.
    /\ \A m \in Media : shape[m] # "tt"
    /\ size \in [Imaged -> ImageRows]
    /\ xfer \in Direct
    /\ tray = EmptyBatch /\ iso = EmptyBatch
    /\ promised = <<>>
    /\ staged = [s \in Slots |-> NoStage]
    /\ isolated = NoSlot
    /\ media = [slot |-> NoSlot, st |-> "none", direct |-> FALSE]
    /\ run = [slot |-> NoSlot, first |-> 0, err |-> "", ret |-> "begin"]
    /\ pend = [slot |-> NoSlot, err |-> ""]
    /\ last = [rows |-> <<>>, want |-> <<>>, live |-> TRUE, outs |-> {}]
    /\ kv = [s \in Slots |-> 0]
    /\ torn = {}
    /\ cancelled = {}

\* beginBatch: e.batch.clear() and releaseCanceledSlots. With nothing
\* active the loop goes idle.
Assemble ==
    /\ pc = "begin"
    /\ IF \A s \in Slots : ~slot[s].active
       THEN /\ pc' = "done"
            /\ UNCHANGED <<slot, tray, promised, staged, isolated>>
       ELSE LET sl == [s \in Slots |->
                         IF slot[s].active /\ s \in cancelled
                         THEN Fin(slot[s], "cancel") ELSE slot[s]]
                b == Clear(tray)
            IN  /\ slot' = sl
                /\ tray' = b
                /\ promised' = <<>>
                /\ staged' = [s \in Slots |-> NoStage]
                /\ isolated' = NoSlot
                /\ pc' = IF \E p \in Prep : sl[p].active THEN "admit" ELSE AfterAdmit(sl, b)
    /\ UNCHANGED <<shape, size, xfer, iso, media, run, pend, last, kv, torn, cancelled>>

\* admitBatch: advanceIMCPreparation runs while the tray is empty, one
\* chunk of one preparing slot. A text chunk is decodeIMCText, for a media
\* preparation (advanceIMCMediaChunk) and for a text-only one
\* (decodeTokensIntoCache) alike: stageMRoPEText clears e.mropeBatch, adds
\* the rows and processTargetBatch renders and processes it. An image
\* chunk is advanceIMCMediaChunk up to the decode loop.
Admit ==
    /\ pc = "admit"
    /\ \E p \in Prep :
        /\ slot[p].active
        /\ LET c == slot[p].chunk
               b0 == Clear(iso)
               blk == Block(p, 0, slot[p].past, 1, FALSE)
               b1 == Render(AddEntry(b0, blk))
           IN  \/ /\ p \in cancelled
                  /\ slot' = [slot EXCEPT ![p] = Fin(@, "cancel")]
                  /\ pc' = AfterAdmit(slot', tray)
                  /\ UNCHANGED <<iso, media, run, last, kv, torn>>
               \/ /\ p \notin cancelled /\ ~IsImage(p, c)
                  /\ IF b0.mrows # 0
                     THEN /\ slot' = [slot EXCEPT ![p] = Fin(@, "order")]
                          /\ iso' = b0
                          /\ UNCHANGED <<last, kv, torn>>
                     ELSE \/ /\ DecodeCanFail
                             /\ slot' = [slot EXCEPT ![p] = Fin(@, "decode")]
                             /\ iso' = b1
                             /\ UNCHANGED <<last, kv, torn>>
                          \/ /\ slot' = [slot EXCEPT ![p] = Advance(@, p, 1)]
                             /\ iso' = b1
                             /\ last' = [rows |-> b1.native, want |-> <<blk>>,
                                         live |-> Backed(b1.native), outs |-> {}]
                             /\ kv' = KVAfter(b1.native)
                             /\ torn' = TornAfter(b1.native)
                  /\ pc' = AfterAdmit(slot', tray)
                  /\ UNCHANGED <<media, run>>
               \/ /\ p \notin cancelled /\ IsImage(p, c)
                  /\ \/ /\ EncodeCanFail
                        /\ slot' = [slot EXCEPT ![p] = Fin(@, "encode")]
                        /\ pc' = AfterAdmit(slot', tray)
                        /\ UNCHANGED <<media, run>>
                     \/ /\ Encode(p, xfer)
                        /\ run' = [slot |-> p, first |-> 0, err |-> "", ret |-> "admit"]
                        /\ pc' = "run"
                        /\ UNCHANGED slot
                  /\ UNCHANGED <<iso, last, kv, torn>>
    /\ UNCHANGED <<shape, size, xfer, tray, promised, staged, isolated, pend, cancelled>>

\* stageGeneration and stageTextPrefill: token rows, staged before media.
\* addToken fails once media rows were transferred, and the slot is
\* finished with that error.
StageText ==
    /\ pc = "text"
    /\ \E t \in Text :
        /\ slot[t].active
        /\ LET n == Min(Min(slot[t].left, Capacity - BLen(tray)), TextChunk)
               blk == Block(t, BLen(tray), slot[t].past, n, n = slot[t].left)
           IN  IF t \in cancelled
               THEN /\ slot' = [slot EXCEPT ![t] = Fin(@, "cancel")]
                    /\ UNCHANGED <<tray, promised, staged>>
               ELSE IF n <= 0
               THEN UNCHANGED <<slot, tray, promised, staged>>
               ELSE IF tray.mrows # 0
               THEN /\ slot' = [slot EXCEPT ![t] = Fin(@, "order")]
                    /\ UNCHANGED <<tray, promised, staged>>
               ELSE /\ tray' = AddEntry(tray, blk)
                    /\ promised' = Append(promised, blk)
                    /\ staged' = [staged EXCEPT ![t] =
                                    [n |-> n, idx |-> IF blk.out THEN BLen(tray) + n - 1 ELSE -1]]
                    /\ UNCHANGED slot
    /\ pc' = AfterText(slot', tray')
    /\ UNCHANGED <<shape, size, xfer, iso, isolated, media, run, pend, last, kv, torn, cancelled>>

\* stageMediaPrefill: at most one media contribution a tray, after every
\* token row. planMediaSlot shares a text chunk when a row is free and
\* defers it otherwise; an image chunk is shared only when all of it fits,
\* and is isolated otherwise. stageMediaSlot runs up to its return.
StageMedia ==
    /\ pc = "media"
    /\ \E s \in Media :
        /\ slot[s].active
        /\ LET c == slot[s].chunk
               n == ChunkRows(s, c)
               avail == Capacity - BLen(tray)
               out == c = NumChunks(s)
               blk == Block(s, BLen(tray), slot[s].past, n, out)
           IN  \/ /\ ~IsImage(s, c)
                  /\ IF avail <= 0
                     THEN UNCHANGED <<slot, tray, promised, staged>>
                     ELSE IF s \in cancelled
                     THEN /\ slot' = [slot EXCEPT ![s] = Fin(@, "cancel")]
                          /\ UNCHANGED <<tray, promised, staged>>
                     ELSE IF tray.mrows # 0
                     THEN /\ slot' = [slot EXCEPT ![s] = Fin(@, "order")]
                          /\ UNCHANGED <<tray, promised, staged>>
                     ELSE /\ tray' = AddEntry(tray, blk)
                          /\ promised' = Append(promised, blk)
                          /\ staged' = [staged EXCEPT ![s] =
                                          [n |-> n, idx |-> IF out THEN BLen(tray) + n - 1 ELSE -1]]
                          /\ UNCHANGED slot
                  /\ pc' = AfterMedia(tray', NoSlot)
                  /\ UNCHANGED <<isolated, media, pend>>
               \/ /\ IsImage(s, c) /\ n <= avail
                  /\ \/ /\ s \in cancelled
                        /\ slot' = [slot EXCEPT ![s] = Fin(@, "cancel")]
                        /\ pc' = AfterMedia(tray, NoSlot)
                        /\ UNCHANGED <<tray, promised, staged, media, pend>>
                     \/ /\ s \notin cancelled /\ EncodeCanFail
                        /\ slot' = [slot EXCEPT ![s] = Fin(@, "encode")]
                        /\ pc' = AfterMedia(tray, NoSlot)
                        /\ UNCHANGED <<tray, promised, staged, media, pend>>
                     \/ /\ s \notin cancelled
                        /\ \E how \in Hows(xfer, out) :
                             LET res == Stage(tray, s, 0, n, out, slot[s].past, xfer, how)
                             IN  /\ Encode(s, res.direct)
                                 /\ pend' = [slot |-> s, err |-> res.err]
                                 /\ IF res.err = ""
                                    THEN /\ tray' = res.b
                                         /\ promised' = Append(promised, blk)
                                         /\ staged' = [staged EXCEPT ![s] =
                                                [n |-> n, idx |-> IF out THEN BLen(res.b) - 1 ELSE -1]]
                                    ELSE \* errors.Join(err, e.batch.truncate(batchStart))
                                         /\ tray' = Truncate(res.b, Len(tray.entries), BLen(tray))
                                         /\ UNCHANGED <<promised, staged>>
                        /\ pc' = "ret"
                        /\ UNCHANGED slot
                  /\ UNCHANGED isolated
               \/ /\ IsImage(s, c)
                  /\ isolated' = s
                  /\ pc' = AfterMedia(tray, s)
                  /\ UNCHANGED <<slot, tray, promised, staged, media, pend>>
    /\ UNCHANGED <<shape, size, xfer, iso, run, last, kv, torn, cancelled>>

\* The return of stageMediaSlot: the deferred media.close(), then
\* stageMediaPrefill finishes a slot whose stage failed.
ReturnMedia ==
    /\ pc = "ret"
    /\ media' = Closed
    /\ slot' = IF pend.err = "" THEN slot
               ELSE [slot EXCEPT ![pend.slot] = Fin(@, pend.err)]
    /\ pc' = AfterMedia(tray, NoSlot)
    /\ UNCHANGED <<shape, size, xfer, tray, iso, promised, staged, isolated, run,
                   pend, last, kv, torn, cancelled>>

\* decodeBatch, commitBatch and consumeTargetOutputs. A failed decode
\* skips the isolated slot. failBatch finishes the slots with rows in a
\* batch llama rejected (ret -1 or 1; the owner of a media contribution
\* counts even when its rows are only in the native batch), and every
\* active slot after any other failure. The isolated slot has no rows in
\* the tray, so a rejected batch leaves it for the next one.
Decode ==
    /\ pc = "decode"
    /\ LET b == Render(tray)
       IN  /\ tray' = b
           /\ \/ /\ DecodeCanFail
                 /\ \E all \in BOOLEAN :
                      slot' = [s \in Slots |->
                                 IF slot[s].active /\ (all \/ staged[s].n > 0)
                                 THEN Fin(slot[s], "decode") ELSE slot[s]]
                 /\ pc' = "begin"
                 /\ UNCHANGED <<last, kv, torn>>
              \/ /\ last' = [rows |-> b.native, want |-> promised, live |-> Backed(b.native),
                             outs |-> {[slot |-> s, idx |-> staged[s].idx] :
                                         s \in {x \in Slots : slot[x].active /\ staged[x].idx >= 0}}]
                 /\ kv' = KVAfter(b.native)
                 /\ torn' = TornAfter(b.native)
                 /\ slot' = [s \in Slots |->
                               IF slot[s].active /\ staged[s].n > 0
                               THEN Advance(slot[s], s, staged[s].n) ELSE slot[s]]
                 /\ pc' = AfterDecode(isolated)
    /\ UNCHANGED <<shape, size, xfer, iso, promised, staged, isolated, media, run,
                   pend, cancelled>>

\* processIsolatedMediaSlot and processIsolatedMediaChunk up to the decode
\* loop.
Isolated ==
    /\ pc = "iso"
    /\ LET s == isolated
       IN  \/ /\ ~slot[s].active
              /\ pc' = "begin"
              /\ UNCHANGED <<slot, media, run>>
           \/ /\ slot[s].active /\ s \in cancelled
              /\ slot' = [slot EXCEPT ![s] = Fin(@, "cancel")]
              /\ pc' = "begin"
              /\ UNCHANGED <<media, run>>
           \/ /\ slot[s].active /\ s \notin cancelled /\ EncodeCanFail
              /\ slot' = [slot EXCEPT ![s] = Fin(@, "encode")]
              /\ pc' = "begin"
              /\ UNCHANGED <<media, run>>
           \/ /\ slot[s].active /\ s \notin cancelled
              /\ Encode(s, xfer)
              /\ run' = [slot |-> s, first |-> 0, err |-> "", ret |-> "begin"]
              /\ pc' = "run"
              /\ UNCHANGED slot
    /\ UNCHANGED <<shape, size, xfer, tray, iso, promised, staged, isolated, pend,
                   last, kv, torn, cancelled>>

\* One pass of the loop in decodeMediaEmbeddings, under decodeMu:
\* batch.clear(), media.stage for the next range, processPrefillBatch. The
\* deferred batch.clear() runs when the loop ends for any reason. Only the
\* final range of an isolated chunk asks for logits; IMC asks for none.
RunRange ==
    /\ pc = "run"
    /\ LET s == run.slot
           n == ChunkRows(s, slot[s].chunk)
           first == run.first
           end == Min(first + Capacity, n)
           out == end = n /\ s \in Media
           want == Block(s, 0, slot[s].past + first, end - first, out)
       IN  \E how \in Hows(media.direct, out) :
             LET res == IF media.st = "live"
                        THEN Stage(Clear(iso), s, first, end, out, slot[s].past, media.direct, how)
                        ELSE [b |-> Clear(iso), err |-> "closed", direct |-> media.direct]
                 b == Render(res.b)
             IN  /\ media' = [media EXCEPT !.direct = res.direct]
                 /\ IF res.err # ""
                    THEN /\ iso' = Clear(res.b)
                         /\ run' = [run EXCEPT !.err = res.err]
                         /\ pc' = "close"
                         /\ UNCHANGED <<last, kv, torn>>
                    ELSE \/ /\ DecodeCanFail
                            /\ iso' = Clear(b)
                            /\ run' = [run EXCEPT !.err = "decode"]
                            /\ pc' = "close"
                            /\ UNCHANGED <<last, kv, torn>>
                         \/ /\ last' = [rows |-> b.native, want |-> <<want>>,
                                        live |-> Backed(b.native),
                                        outs |-> IF out THEN {[slot |-> s, idx |-> end - first - 1]}
                                                 ELSE {}]
                            /\ kv' = KVAfter(b.native)
                            /\ torn' = TornAfter(b.native)
                            /\ IF end = n
                               THEN /\ iso' = Clear(b)
                                    /\ pc' = "close"
                                    /\ UNCHANGED run
                               ELSE /\ iso' = b
                                    /\ run' = [run EXCEPT !.first = end]
                                    /\ pc' = "run"
    /\ UNCHANGED <<slot, shape, size, xfer, tray, promised, staged, isolated, pend, cancelled>>

\* After the loop: media.close() (explicit in processIsolatedMediaChunk,
\* deferred in advanceIMCMediaChunk), then the caller finishes a failed
\* slot or moves to the next chunk.
CloseRun ==
    /\ pc = "close"
    /\ LET s == run.slot
       IN  /\ media' = Closed
           /\ slot' = [slot EXCEPT ![s] =
                         IF run.err # "" THEN Fin(@, run.err)
                         ELSE Advance(@, s, ChunkRows(s, slot[s].chunk))]
           /\ pc' = IF run.ret = "admit" THEN AfterAdmit(slot', tray) ELSE "begin"
    /\ UNCHANGED <<shape, size, xfer, tray, iso, promised, staged, isolated, run,
                   pend, last, kv, torn, cancelled>>

\* A client gives up. The engine sees it where it reads job.ctx.
Cancel(s) ==
    /\ pc # "done"
    /\ slot[s].active /\ s \notin cancelled
    /\ Cardinality(cancelled) < MaxCancels
    /\ cancelled' = cancelled \cup {s}
    /\ UNCHANGED <<pc, slot, shape, size, xfer, tray, iso, promised, staged, isolated,
                   media, run, pend, last, kv, torn>>

\* Every request has ended; the loop waits for work.
Idle == pc = "done" /\ UNCHANGED vars

Engine ==
    \/ Assemble \/ Admit \/ StageText \/ StageMedia \/ ReturnMedia
    \/ Decode \/ Isolated \/ RunRange \/ CloseRun

Next == Engine \/ (\E s \in Slots : Cancel(s)) \/ Idle

Spec == Init /\ [][Next]_vars /\ WF_vars(Engine)

(***************************************************************************)
(* Rules                                                                   *)
(***************************************************************************)
PCs == {"begin", "admit", "text", "media", "ret", "decode", "iso", "run", "close", "done"}
Errors == {"", "cancel", "encode", "stage", "decode", "order", "range", "index", "closed"}

\* @type: ($block) => Bool;
BlockOK(b) ==
    /\ b.slot \in Slots /\ b.start \in Nat /\ b.base \in Nat /\ b.n \in Nat
    /\ b.out \in BOOLEAN /\ b.own \in BOOLEAN

\* @type: ($batch) => Bool;
BatchOK(b) ==
    /\ \A i \in DOMAIN b.entries : BlockOK(b.entries[i])
    /\ \A i \in DOMAIN b.native : BlockOK(b.native[i])
    /\ b.rows \in 0..Capacity /\ b.nrows \in Nat /\ b.mrows \in 0..Capacity

TypeOK ==
    /\ pc \in PCs
    /\ \A s \in Slots :
        /\ slot[s].active \in BOOLEAN /\ slot[s].err \in Errors
        /\ slot[s].left \in 0..TextRows /\ slot[s].chunk \in 1..3 /\ slot[s].past \in Nat
        /\ slot[s].chunks \in {"none", "alive", "freed"}
        /\ staged[s].n \in 0..Capacity /\ staged[s].idx \in -1..Capacity
        /\ kv[s] \in Nat
    /\ \A s \in Imaged : shape[s] \in Shapes /\ size[s] \in ImageRows
    /\ xfer \in BOOLEAN
    /\ BatchOK(tray) /\ BatchOK(iso)
    /\ \A i \in DOMAIN promised : BlockOK(promised[i])
    /\ isolated \in Media \cup {NoSlot}
    /\ media.slot \in Imaged \cup {NoSlot} /\ media.direct \in BOOLEAN
    /\ media.st \in {"none", "live", "freed", "leak"}
    /\ run.slot \in Imaged \cup {NoSlot} /\ run.first \in Nat
    /\ run.err \in Errors /\ run.ret \in {"begin", "admit"}
    /\ pend.slot \in Media \cup {NoSlot} /\ pend.err \in Errors
    /\ \A i \in DOMAIN last.rows : BlockOK(last.rows[i])
    /\ \A i \in DOMAIN last.want : BlockOK(last.want[i])
    /\ last.live \in BOOLEAN
    /\ \A o \in last.outs : o.slot \in Slots /\ o.idx \in 0..Capacity
    /\ torn \subseteq Slots /\ cancelled \subseteq Slots

\* llama.Process decodes exactly the rows the scheduler staged: the same
\* contributions in the same order, at the row index, positions and logits
\* request each slot was promised. A rolled-back contribution is not there
\* and a staged one is not missing.
DecodedIsStaged ==
    /\ Len(last.rows) = Len(last.want)
    /\ \A i \in DOMAIN last.rows : [last.rows[i] EXCEPT !.own = TRUE] = last.want[i]

\* The row a slot samples from is its own last row, and it has logits.
SamplesOwnLogits ==
    \A o \in last.outs :
        \E i \in DOMAIN last.rows :
            /\ last.rows[i].slot = o.slot /\ last.rows[i].out
            /\ last.rows[i].start + last.rows[i].n - 1 = o.idx

\* No decoded row points into a projection that was already freed.
NoDanglingRows == last.live

\* Each row of a prompt is decoded once, at its own position, and a request
\* that ends without an error has all of its prompt in the context.
PromptInOrder == torn = {}

PromptComplete ==
    \A s \in Slots : ~slot[s].active /\ slot[s].err = "" => kv[s] = Total(s)

\* nPast agrees with the context outside the decode loop of the slot.
PastMatchesContext ==
    \A s \in Slots :
        slot[s].active /\ ~(pc \in {"run", "close"} /\ run.slot = s) => kv[s] = slot[s].past

\* Every projection is freed: it is not replaced while live, and it is not
\* left live once its staging or its decode loop has returned.
ProjectionReleased ==
    /\ media.st # "leak"
    /\ media.st = "live" => pc \in {"ret", "run", "close"}

\* No range is staged from a projection that was already closed (yzma
\* rejects the zero handle and the request fails).
NoUseAfterClose ==
    \A s \in Slots : slot[s].err # "closed"

\* "The slot owns the input chunk and must keep it alive until close."
ChunkOutlivesProjection ==
    media.st = "live" => slot[media.slot].chunks = "alive"

\* No request fails because of where its rows fall in a tray: not "media
\* already transferred", not a range the planner admitted, not a native
\* index that disagrees with the Go length.
NoOrderFailure ==
    \A s \in Slots : slot[s].err \notin {"order", "range", "index"}

\* A request fails only for a cause this run allows.
OnlyInjectedFailures ==
    \A s \in Slots :
        /\ slot[s].err = "cancel" => s \in cancelled
        /\ slot[s].err = "encode" => EncodeCanFail
        /\ slot[s].err = "stage" => StageCanFail
        /\ slot[s].err = "decode" => DecodeCanFail

\* Every request ends.
Finishes == <>(pc = "done")
=============================================================================
