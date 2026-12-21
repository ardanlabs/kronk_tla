----------------------------- MODULE ResetPCM -----------------------------
(* Stream.FeedPCM converts on the producer before calling Feed. A trailing  *)
(* byte belongs to the producer even when there is no work in the queue.   *)
(* Check a successful Reset between two calls, without concurrent feeds,    *)
(* resampling, or a pending flush. A frame is two bytes of mono Int16LE.    *)
EXTENDS BuckyStream, Sequences

VARIABLES
    \* @type: Str;
    phase,
    \* @type: Seq(Str);
    carry,
    \* @type: Seq(Str);
    frame

\* Distinct byte tags suffice: only their order and origin matter.
\* @type: Seq(Str);
Fresh == <<"low", "high">>
Initial == Init /\ phase = "before" /\ carry = <<>> /\ frame = <<>>

\* Either no previous audio or an incomplete frame. Feed with no complete
\* samples returns immediately, without sending anything to inC.
Before ==
    /\ phase = "before"
    /\ carry' \in {<<>>, <<"old">>}
    /\ phase' = "reset"
    /\ UNCHANGED <<vars, frame>>

\* doReset clears worker state. The producer keeps pcmRem across the ack.
Reset ==
    /\ phase = "reset"
    /\ ResetCall \/ RecvReset \/ ResetClear \/ ResetAck \/ ResetDone
    /\ phase' = IF p = "rwait" /\ p' = "idle" THEN "after" ELSE phase
    /\ UNCHANGED <<carry, frame>>

Convert ==
    /\ phase = "after"
    /\ LET raw == carry \o Fresh IN
          /\ frame' = SubSeq(raw, 1, 2)
          /\ carry' = SubSeq(raw, 3, Len(raw))
    /\ FeedCall
    /\ phase' = "send"

Send == /\ phase = "send" /\ FeedSend /\ phase' = "done"
        /\ UNCHANGED <<carry, frame>>

Step == Before \/ Reset \/ Convert \/ Send
FreshFrame == phase = "done" => frame = Fresh /\ carry = <<>>
=============================================================================
