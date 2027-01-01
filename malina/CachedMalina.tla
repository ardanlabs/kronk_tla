---------------------------- MODULE CachedMalina ----------------------------
(***************************************************************************)
(* One open Malina pool, one successfully loaded ID, TTL disabled. Check  *)
(* AcquireModel against worker failure and invalidation, including failed *)
(* eviction. Existing callers keep their handle throughout. Stop tracking *)
(* this ID at successful retirement: replacement loads, waiter counts,     *)
(* cancellation of Acquire and reservation accounting belong to pool.     *)
(*                                                                         *)
(* A poisoned handle closes while its callers are still counted. The      *)
(* shared load in sdk/pool/engine/acquire.go is one loop: c.ticket, then  *)
(* GetIfPresent, handleReady and ActiveStreams, then Pool.invalidate for  *)
(* a closed idle entry, then a select on the ticket, the 10ms recheck and *)
(* the one maxEvictionWait timer. Shutdown of the pool is left out.       *)
(***************************************************************************)
EXTENDS Malina

CONSTANT
    \* @type: Int;
    MaxInvalidate   \* calls of Pool.Invalidate from outside the flight

VARIABLES
    \* @type: Str;
    entry,    \* one handle's lifecycle, independent of Malina.closed
    \* @type: Str;
    phase,    \* Acquire: fast path, the flight's loop, result delivery
    \* @type: {hit: Bool, ready: Bool};
    lookup,   \* result and handle readiness at the same lookup
    \* @type: Str;
    watch,    \* the poolTicket the flight holds: "none"; "open"; "released":
              \* closed by releaseTicket; "busy" or "failed": closed with
              \* ErrModelInUse or an unload error by restoreAfterFailedEviction
    \* @type: Bool;
    busy,     \* the flight's busy flag
    \* @type: Bool;
    ticker,   \* the flight's recheck timer is armed
    \* @type: Str;
    ferr,     \* the error the last flight returned
    \* @type: Int;
    invs      \* outside invalidations so far

cacheVars == <<entry, phase, lookup, watch, busy, ticker, ferr, invs>>
cvars == <<vars, cacheVars>>

Waiting == {"look", "inv", "retire", "wait"}

CacheTypeOK ==
    /\ entry \in {"new", "cached", "evicting", "retired"}
    /\ phase \in {"fast", "snap", "deliver"} \cup Waiting
    /\ lookup \in [hit : BOOLEAN, ready : BOOLEAN]
    /\ watch \in {"none", "open", "released", "busy", "failed"}
    /\ busy \in BOOLEAN
    /\ ticker \in BOOLEAN
    /\ ferr \in {"none", "unload", "timeout", "inuse"}
    /\ invs \in 0..MaxInvalidate

Begin ==
    /\ Init
    /\ entry = "new"
    /\ phase = "fast"
    /\ lookup = [hit |-> FALSE, ready |-> FALSE]
    /\ watch = "none"
    /\ busy = FALSE
    /\ ticker = FALSE
    /\ ferr = "none"
    /\ invs = 0

\* sdk/pool/engine/pool.go: storeLoaded publishes the handle. A second
\* caller can miss before publication and check again inside the flight.
StoreLoaded ==
    /\ entry = "new"
    /\ entry' = "cached"
    /\ UNCHANGED <<vars, phase, lookup, watch, busy, ticker, ferr, invs>>

\* sdk/pool/engine/acquire.go: handleReady calls Malina.Ready (closedError
\* under m.mu). Observe a hit at that check, not at return. With no new
\* handle, removal between GetEntry and Ready can only turn a ready hit
\* into a miss or leave it valid as of the earlier GetEntry.
HandleReady == ~closed

\* Both fast GetEntry and post-flight GetEntryQuietly check readiness.
\* A delivery miss may retry once. Subsequent attempts stand for new calls.
\* A miss starts the flight's loop afresh.
Lookup ==
    /\ phase \in {"fast", "deliver"}
    /\ IF entry = "cached" /\ HandleReady
       THEN /\ lookup' = [hit |-> TRUE, ready |-> ~closed]
            /\ phase' = "fast"
            /\ UNCHANGED <<busy, ticker>>
       ELSE /\ lookup' = [hit |-> FALSE, ready |-> ~closed]
            /\ phase' = "snap"
            /\ busy' = FALSE
            /\ ticker' = FALSE
    /\ UNCHANGED <<vars, entry, watch, ferr, invs>>

\* The loop, first half: c.ticket(key). An entry that is cached or on its
\* way out has one. Once this handle is retired the flight loads another.
FlightSnap ==
    /\ phase = "snap"
    /\ entry \in {"cached", "evicting"}
    /\ watch' = "open"
    /\ phase' = "look"
    /\ UNCHANGED <<vars, entry, lookup, busy, ticker, ferr, invs>>

\* GetIfPresent, handleReady and ActiveStreams. A closed Malina handle
\* counts no new request (Count), so the three reads agree with one instant.
\* A ready hit goes to delivery. A closed hit is retired by this flight
\* only when it is idle and the last attempt was not refused as in use;
\* otherwise the flight waits with the recheck armed. A miss with a ticket
\* waits on the ticket alone: TTL is off.
FlightLook ==
    /\ phase = "look"
    /\ entry \in {"cached", "evicting"}
    /\ IF entry = "cached" /\ HandleReady
       THEN /\ phase' = "deliver"
            /\ watch' = "none"
            /\ UNCHANGED ticker
       ELSE IF entry = "cached" /\ ~busy /\ active = 0
       THEN /\ phase' = "inv"
            /\ ticker' = FALSE
            /\ UNCHANGED watch
       ELSE /\ phase' = "wait"
            /\ ticker' = (ticker \/ entry = "cached")
            /\ UNCHANGED watch
    /\ UNCHANGED <<vars, entry, lookup, busy, ferr, invs>>

\* Pool.invalidate: remove the entry and take the ticket of the eviction
\* this starts or joins. Another caller may have invalidated it since the
\* lookup; after a successful retirement there is no ticket and the loop ends.
FlightInvalidate ==
    /\ phase = "inv"
    /\ IF entry = "retired"
       THEN /\ phase' = "fast"
            /\ watch' = "none"
            /\ UNCHANGED entry
       ELSE /\ phase' = "retire"
            /\ watch' = "open"
            /\ entry' = "evicting"
    /\ UNCHANGED <<vars, lookup, busy, ticker, ferr, invs>>

\* The select, retiring: the ticket's done channel. A release ends the loop
\* at the next pass. ErrModelInUse sets busy and loops. Any other unload
\* error goes back to the callers; a later call starts afresh.
FlightRetire ==
    /\ phase = "retire"
    /\ watch \in {"released", "busy", "failed"}
    /\ watch' = "none"
    /\ busy' = (watch = "busy")
    /\ IF watch = "failed"
       THEN phase' = "fast" /\ ferr' = "unload"
       ELSE phase' = "snap" /\ UNCHANGED ferr
    /\ UNCHANGED <<vars, entry, lookup, ticker, invs>>

\* The select, not retiring: the ticket's done channel, or the recheck if
\* it is armed. Either one loops. An error on a ticket this flight did not
\* start is not its to return.
FlightWait ==
    /\ phase = "wait"
    /\ \/ watch # "open" /\ busy' = (watch = "busy")
       \/ ticker /\ busy' = FALSE
    /\ watch' = "none"
    /\ phase' = "snap"
    /\ UNCHANGED <<vars, entry, lookup, ticker, ferr, invs>>

\* maxEvictionWait, armed once for the whole loop: ErrServerBusy.
FlightTimeout ==
    /\ phase \in {"retire", "wait"}
    /\ phase' = "fast"
    /\ watch' = "none"
    /\ ferr' = "timeout"
    /\ UNCHANGED <<vars, entry, lookup, busy, ticker, invs>>

FlightStep == FlightSnap \/ FlightLook \/ FlightInvalidate \/ FlightRetire \/ FlightWait

\* Explicit invalidation also removes the entry before the callback starts.
Invalidate ==
    /\ entry = "cached"
    /\ invs < MaxInvalidate
    /\ invs' = invs + 1
    /\ entry' = "evicting"
    /\ UNCHANGED <<vars, phase, lookup, watch, busy, ticker, ferr>>

\* close(t.done) on the current ticket, which is the one the flight holds
\* while its snapshot is open.
CloseTicket(how) == watch' = IF watch = "open" THEN how ELSE watch

\* sdk/pool/engine/eviction.go: the callback's own steps. It reads
\* ActiveStreams, calls UnloadIfIdle and waits in it.
EvictRun ==
    /\ entry = "evicting"
    /\ EvictRead \/ (sawIdle /\ UnloadCall)
    /\ UNCHANGED cacheVars

\* The five-second context the callback gives UnloadIfIdle ends.
EvictDeadline ==
    /\ entry = "evicting"
    /\ UnloadDeadline
    /\ UNCHANGED cacheVars

\* eviction and restoreAfterFailedEviction. Merge return and restoration:
\* until cache.Set the entry is still absent, and the callback owns this
\* handle's only unload. Worker cleanup can run either side of restoration,
\* even after the five-second timeout.
EvictEnd ==
    /\ entry = "evicting"
    /\ UNCHANGED <<phase, lookup, busy, ticker, ferr, invs>>
    /\ \/ /\ \/ upc = "idle" /\ ~sawIdle /\ active > 0 /\ UNCHANGED vars
             \/ EvictBusy
          /\ entry' = "cached"
          /\ CloseTicket("busy")
       \/ /\ UnloadTimeout
          /\ entry' = "cached"
          /\ CloseTicket("failed")
       \/ /\ UnloadDone
          /\ entry' = "retired"
          /\ CloseTicket("released")

Evict == EvictRun \/ EvictDeadline \/ EvictEnd

Step ==
    \/ StoreLoaded
    \* Neither poison nor worker cleanup notifies the pool.
    \/ entry # "new" /\ HandleStep /\ UNCHANGED cacheVars
    \/ Lookup \/ FlightStep \/ FlightTimeout \/ Invalidate \/ Evict

\* The handle's own code keeps running, the flight and the callback take
\* their steps, and timers other than the five-second unload deadline and
\* maxEvictionWait are not needed. New calls, outside invalidation and both
\* of those timers are up to the environment.
CacheFairness ==
    /\ \A r \in Requests : WF_cvars(entry # "new" /\ RequestStep(r) /\ UNCHANGED cacheVars)
    /\ \A r \in Requests :
         SF_cvars(entry # "new" /\ (\E w \in Workers : Handoff(r, w)) /\ UNCHANGED cacheVars)
    /\ \A w \in Workers : WF_cvars(entry # "new" /\ WorkerStep(w) /\ UNCHANGED cacheVars)
    /\ WF_cvars(entry # "new" /\ DoneClose /\ UNCHANGED cacheVars)
    /\ WF_cvars(StoreLoaded)
    /\ WF_cvars(FlightStep)
    \* One callback: after its idle read, either UnloadIfIdle outcome is a step.
    /\ WF_cvars(EvictRun \/ EvictEnd)

Live == Begin /\ [][Step]_cvars /\ CacheFairness

RetireOnlyAfterCleanup == entry = "retired" => doneClosed /\ ures = "ok"

\* A successful hit must not hand out an already unusable handle. It is
\* not a lease (manual 20.5.2): later closure cannot invalidate a prior hit.
NoDeadHit == lookup.hit => lookup.ready

\* The flight invalidates a closed entry only when no call is counted on
\* it, so the callback cannot refuse that retirement as in use.
RetireFindsIdle ==
    /\ phase \in {"inv", "retire"} => active = 0
    /\ phase = "retire" => watch # "busy"

\* The flight does not fail because calls are still active on the closed
\* handle it has to retire. It waits for them.
\* https://github.com/ardanlabs/kronk/issues/1349
RetireWaitsForCalls == ferr # "inuse"

\* A flight that found the entry leaves its loop without the 60 second
\* timer: the calls drain, the callback answers, and a finite number of
\* outside invalidations cannot keep the entry away. CachedMalinaLive.cfg.
FlightEnds ==
    phase \in Waiting \cup {"snap"} ~> phase \in {"fast", "deliver"} \/ entry = "retired"
=============================================================================
