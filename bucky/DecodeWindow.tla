---------------------------- MODULE DecodeWindow ----------------------------
(***************************************************************************)
(* How much of the audio that Feed accepted a Bucky stream decodes:        *)
(* model.Stream in sdk/bucky/model/stream.go, its buffer s.buf and the     *)
(* window that each decode takes from it.  BuckyStream.tla has the same    *)
(* worker and knows the buffer only as empty or not; here the audio is     *)
(* counted in units, and everything else about the stream is left to       *)
(* BuckyStream.tla.                                                        *)
(*                                                                         *)
(* The units are numbered in the order they are fed, 1, 2, 3, ...  Feed    *)
(* appends to s.inC, the worker appends to s.buf in the same order and     *)
(* removes from its front, so s.buf is always the units lo..hi and what is *)
(* queued is hi+1..fed.  A unit below lo has left the buffer: a commit, a  *)
(* Reset or Close removed it.                                              *)
(*                                                                         *)
(* A decode does not take s.buf.  It takes decodeWindow(): the whole       *)
(* buffer up to MaxUtteranceMs, and only the trailing MaxUtteranceMs of a  *)
(* longer one.  commit then keeps KeepMs of the tail, the flush in doReset *)
(* clears the buffer, and the final flush ends the stream.  process        *)
(* commits at the first heartbeat that finds MaxUtteranceMs or more, so a  *)
(* buffer grows past the window only when more than a window of audio      *)
(* arrives between two looks of the worker: in one Feed, from a producer   *)
(* that does not wait, or from the drain before a Reset or Close.          *)
(*                                                                         *)
(* Each action is one step of the worker that a producer cannot see half   *)
(* of.  A decode takes long in Go and the producer feeds meanwhile; here   *)
(* it feeds before or after, which queues the same batches.                *)
(*                                                                         *)
(* Left out on purpose: partial decodes (tentative, and they remove        *)
(* nothing); a decode that fails (it ends the stream with an EventError);  *)
(* Reset with WithFlushPending(false) (it discards on request); the        *)
(* consumer and the events channel; and Feed calls that overlap Close      *)
(* (BuckyStream.tla: NoAudioLeftBehind).                                   *)
(*                                                                         *)
(* Run:  the command is at the top of DecodeWindow.cfg and                 *)
(*       DecodeWindowBurst.cfg                                             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS
    \* @type: Int;
    Total,      \* units of audio the producer has to feed
    \* @type: Int;
    MaxBatch,   \* the most units one Feed call hands over
    \* @type: Int;
    InCap,      \* cap(s.inC), in batches
    \* @type: Int;
    Window,     \* StreamConfig.MaxUtteranceMs, in units
    \* @type: Int;
    Keep,       \* StreamConfig.KeepMs, in units
    \* @type: Int;
    Ahead       \* the most audio the producer lets wait in the stream

ASSUME /\ Total \in Nat \ {0}
       /\ MaxBatch \in Nat \ {0}
       /\ InCap \in Nat \ {0}
       /\ Window \in Nat \ {0}
       /\ Keep \in Nat
       /\ Ahead \in Nat \ {0}

VARIABLES
    \* @type: Int;
    fed,        \* the units 1..fed were handed to a Feed that returned nil
    \* @type: Seq(Int);
    inQ,        \* s.inC: the last unit of each queued batch
    \* @type: Int;
    lo,         \* the first unit in s.buf
    \* @type: Int;
    hi,         \* the last unit in s.buf; lo = hi + 1 when it is empty
    \* @type: Set(Int);
    decoded,    \* the units that a decode for a Final has run over
    \* @type: Bool;
    done        \* Close was called and the worker has exited

vars == <<fed, inQ, lo, hi, decoded, done>>

TypeOK ==
    /\ fed \in 0..Total
    /\ Len(inQ) <= InCap
    /\ \A i \in DOMAIN inQ : inQ[i] \in 1..Total
    /\ lo \in 1..(Total + 1)
    /\ hi \in 0..Total
    /\ decoded \subseteq 1..Total
    /\ done \in BOOLEAN

Init ==
    /\ fed = 0
    /\ inQ = <<>>
    /\ lo = 1
    /\ hi = 0
    /\ decoded = {}
    /\ done = FALSE

\* decodeWindow for a buffer that holds the units l..h: all of it, or its
\* trailing Window units.  (The ranges are over 1..Total because Apalache
\* wants constant bounds.)
\* @type: (Int, Int) => Set(Int);
InWindow(l, h) == {u \in 1..Total : l <= u /\ u <= h /\ u > h - Window}

-----------------------------------------------------------------------------
\* Feed returns nil for a batch of n units: s.inC <- cp.  It blocks while
\* s.inC is full.  Ahead is the producer, not the stream: a producer that
\* feeds at the pace of its source lets at most so much audio wait, fed and
\* not yet removed by a commit.  Ahead = Total is a producer that does not
\* wait at all.
Feed(n) ==
    /\ ~done
    /\ fed + n <= Total
    /\ Len(inQ) < InCap
    /\ fed + n - (lo - 1) <= Ahead
    /\ fed' = fed + n
    /\ inQ' = Append(inQ, fed + n)
    /\ UNCHANGED <<lo, hi, decoded, done>>

\* run, the select: samples := <-s.inC, appended to s.buf.
RecvIn ==
    /\ ~done
    /\ inQ # <<>>
    /\ hi' = Head(inQ)
    /\ inQ' = Tail(inQ)
    /\ UNCHANGED <<fed, lo, decoded, done>>

\* run, the select: <-heartbeat.C, then process and commit: one decode over
\* decodeWindow(), a Final, and s.buf keeps its last KeepMs.  When it
\* commits is a free choice (silence, the cadence, or the utterance cap).
Commit ==
    /\ ~done
    /\ lo <= hi
    /\ decoded' = decoded \cup InWindow(lo, hi)
    /\ lo' = IF hi - lo + 1 > Keep THEN hi + 1 - Keep ELSE lo
    /\ UNCHANGED <<fed, inQ, hi, done>>

\* drainInput: every queued batch goes into s.buf.  Then one decode over
\* decodeWindow() and a Final; nothing is kept.  This is run's reset case
\* with doReset (FlushPending, the default) and run's closeC case with
\* finalFlush.  The producer is inside Reset, or has been refused by Feed,
\* while this runs.
\* @type: Bool => Bool;
DrainAndFlush(closing) ==
    /\ ~done
    /\ inQ' = <<>>
    /\ hi' = fed
    /\ decoded' = decoded \cup InWindow(lo, fed)
    /\ lo' = fed + 1
    /\ done' = closing
    /\ UNCHANGED fed

Reset == DrainAndFlush(FALSE)
Close == DrainAndFlush(TRUE)

Next ==
    \/ \E n \in 1..MaxBatch : Feed(n)
    \/ RecvIn
    \/ Commit
    \/ Reset
    \/ Close

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Safety. *)

\* The buffer and the queue hold the fed units once each, in order.
BufferInOrder ==
    /\ lo <= hi + 1
    /\ hi <= fed
    /\ \A i \in DOMAIN inQ : hi < inQ[i] /\ inQ[i] <= fed
    /\ \A i, j \in DOMAIN inQ : i < j => inQ[i] < inQ[j]
    /\ inQ # <<>> => inQ[Len(inQ)] = fed
    /\ inQ = <<>> => hi = fed

\* A decode runs over fed audio only, and the producer keeps its pace.
DecodedWasFed == \A u \in decoded : u <= fed
Paced == fed - (lo - 1) <= Ahead

\* Feed: "pushes 16 kHz mono float32 PCM into the stream. It blocks,
\* respecting ctx, when the internal buffer is full, back-pressuring a fast
\* producer."  Close: "performs one final flush over remaining audio".
\* MaxUtteranceMs: "force-flushes a Final if no silence is detected."
\* Every unit of audio whose Feed returned nil, once it has left the
\* buffer, was in the decode of some Final.  It fails when more than
\* Window units are in the buffer at a decode: DecodeWindowBurst.cfg,
\* Kronk issue 1380.
FedAudioDecoded == \A u \in 1..Total : u < lo => u \in decoded
=============================================================================
