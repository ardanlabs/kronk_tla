----------------------------- MODULE ResetPCM -----------------------------
(* Stream.FeedPCM converts on the producer before calling Feed. Check one  *)
(* successful Reset with no concurrent feeds or pending flush. A trailing  *)
(* byte and a sample held for interpolation need not have queued anything. *)
(* BuckyStream checks batches already in s.inC separately.                 *)
EXTENDS BuckyStream, Sequences

VARIABLES
    \* @type: Str;
    phase,
    \* @type: Bool;
    resetPCM,
    \* @type: Bool;
    oldHistory,
    \* @type: Seq(Str);
    carry,
    \* @type: Seq(Str);
    frame

\* Track the first mono Int16LE frame by origin, not sample value. For
\* resampling, the final block includes another complete sample so Process
\* produces output. Only whether old history enters Process matters here.
\* @type: Seq(Str);
Fresh == <<"low", "high">>

\* Start after an optional FeedPCM that returned no converted samples.
Initial ==
    /\ Init
    /\ phase = "reset"
    /\ resetPCM = FALSE
    /\ oldHistory \in BOOLEAN
    /\ carry \in {<<>>, <<"old">>}
    /\ frame = <<>>

\* doReset stores true before emitting EventReset and acknowledging. It
\* touches neither producer buffer. (run drains the input queue before
\* doReset; nothing is queued here.)
Reset ==
    /\ phase = "reset"
    /\ \/ ResetClear /\ resetPCM' = TRUE
       \/ (ResetCall \/ RecvReset \/ ResetAck \/ ResetDone) /\ UNCHANGED resetPCM
    /\ phase' = IF p = "rwait" /\ p' = "idle" THEN "after" ELSE phase
    /\ UNCHANGED <<carry, frame, oldHistory>>

\* convert calls resetPCM.Swap(false) before joining pcmRem to raw, even
\* on a short block. The next call must keep the new session's low byte.
\* @type: (Seq(Str)) => Bool;
Convert(block) ==
    /\ resetPCM' = FALSE
    /\ oldHistory' = IF resetPCM THEN FALSE ELSE oldHistory
    /\ LET raw == (IF resetPCM THEN <<>> ELSE carry) \o block IN
          IF Len(raw) < 2
          THEN /\ carry' = raw
               /\ phase' = "split"
               /\ UNCHANGED <<vars, frame>>
          ELSE /\ frame' = SubSeq(raw, 1, 2)
               /\ carry' = SubSeq(raw, 3, Len(raw))
               /\ FeedCall
               /\ phase' = "send"

Send == /\ phase = "send" /\ FeedSend /\ phase' = "done"
        /\ UNCHANGED <<carry, frame, resetPCM, oldHistory>>

Step ==
    \/ Reset
    \/ phase = "after" /\ (Convert(Fresh) \/ Convert(SubSeq(Fresh, 1, 1)))
    \/ phase = "split" /\ Convert(Tail(Fresh))
    \/ Send

FreshFrame == phase = "done" => frame = Fresh /\ carry = <<>>
FreshHistory == phase = "send" => ~oldHistory
SplitPreserved == phase = "split" => carry = <<"low">> /\ ~resetPCM
=============================================================================
