# kronk_tla

TLA+ models of the concurrent parts of [Kronk](https://github.com/ardanlabs/kronk),
including its audio (Bucky) and image (Malina) SDKs. New TLA+ work for any of
the three belongs here, not in the Kronk repository.

The 11 subsystem directories contain 28 behavioral models written in
[TLA+](https://lamport.azurewebsites.net/tla/tla.html). A model lists the
steps each goroutine can take and the rules that must always hold. The TLC
checker then tries every order in which those steps can interleave and prints
the exact sequence of steps that breaks a rule, if one exists.

A race test finds an interleaving only when the scheduler happens to produce
it. TLC finds it whenever it exists within the bounds of the model, which are
small on purpose: usually two or three clients, keys or slots.

[Apalache](https://apalache-mc.org/) checks the same models symbolically.
It can prove safety rules by induction without visiting every reachable
state. For example, it checks admission with eight callers competing for
two permits, twice the caller count of the ordinary TLC run.

**Both checkers verify the model, not the Go code.** A model is hand-written
from the code and is only as good as its match with it. Reproduce a failing
execution against the real code before reporting a defect.

## Keeping up with Kronk

The models follow Kronk's `main` branch. Nothing here runs or imports Kronk,
so a model goes stale silently when the code it describes changes. Three files
guard against that:

- `kronk.paths` lists the Go files each spec models.
- `kronk.reviewed` holds the Kronk commit every spec was last compared with.
- `drift.sh` names the specs whose files changed in Kronk since that commit.

**A Kronk fix alone cannot turn a failing model green.** The drift check
flags the change. Update the model's steps to match the fix, keep the
correctness rule in place and rerun the same configuration.

### Weekly routine

Each push to Kronk's `main` refreshes one `kronk-drift` issue here when
tracked files differ from `kronk.reviewed`. Drift stays green in CI. The
workflow edits the issue without posting a comment on each push and closes
it when the comparison is clean. Comparison and reporting errors still fail CI.

Use these prompts in order when you're ready to work on the models:

1. [Weekly review](.prompt/weekly-review.md): compare all changes since the
   last review, update the models and verify them before moving `kronk.reviewed`.
2. [Find bugs](.prompt/find-bugs.md): investigate one uncovered scenario and
   try to reproduce any counterexample against the same Kronk commit.

To see the outstanding review locally, fetch Kronk's `main` first. The script
exits 0 for a clean comparison, 1 for drift and 2 for comparison errors.

```shell
git -C ../kronk fetch origin main
./drift.sh ../kronk origin/main
```

### When a model check fails

TLC failures on pushes to `main` here open a separate `tla-failure` issue.
`report.sh` comments when the failure report changes and closes the issue on
the next passing push run. Apalache failures turn CI red without opening or
updating issues. Nothing opens an issue in Kronk automatically.

### The trigger in the Kronk repository

GitHub cannot start a workflow here from a push to another repository, so
Kronk has to send the event. That takes one secret and one small workflow in
`ardanlabs/kronk`:

1. Create a fine-grained personal access token limited to the
   `ardanlabs/kronk_tla` repository, with the repository permission
   **Contents: Read and write** (GitHub requires it to send a
   `repository_dispatch` event). It grants nothing on Kronk itself.
2. Save it in `ardanlabs/kronk` as the Actions secret `KRONK_TLA_DISPATCH`.
3. Add `.github/workflows/notify-tla.yml` to Kronk:

```yaml
name: Notify kronk_tla
on:
  push:
    branches:
      - main

permissions: {}

jobs:
  notify:
    runs-on: ubuntu-latest
    timeout-minutes: 5
    steps:
      - name: Send the event
        env:
          GH_TOKEN: ${{ secrets.KRONK_TLA_DISPATCH }}
          SHA: ${{ github.sha }}
        run: |
          gh api repos/ardanlabs/kronk_tla/dispatches \
            -f event_type=kronk-main \
            -f "client_payload[sha]=${SHA}"
```

The job runs only on pushes to `main`, so pull requests from forks never see
the secret. Until it is in place, start `Kronk drift` by hand from the Actions
tab.

## What is modelled

Section numbers refer to Chapter 20 (Developer Guide) of the Kronk manual,
which states the rules the models check.

| Directory   | Go code                                                                       | Manual         |
| ----------- | ----------------------------------------------------------------------------- | -------------- |
| `pool`      | `sdk/pool/engine`: acquire, reserve, load, evict, shutdown                    | 20.5.2, 20.5.3 |
| `admission` | `sdk/kronk`: permit handoff, stream draining, cancellation and `Unload`        | 20.5.3         |
| `lifecycle` | Pool eviction, `Kronk.Unload`, `Model.Unload` and engine stop, end to end     | 20.5.2–20.5.4  |
| `batch`     | `sdk/kronk/model/batchgen_*.go`: queue, slots, prefill, generation, delivery, stop | 20.5.3, 20.5.4 |
| `batchseq`  | `sdk/kronk/model`: embedding, rerank and Decision scheduling                  | 20.5.5         |
| `speech`    | `sdk/kronk/model/speech_engine.go`: submit, claim, stop                       | 20.5.3         |
| `media`     | `sdk/kronk/model/batchgen_media_prepare.go`: the worker and who frees what; `batchgen_media_transfer.go`: what a tray decodes | 20.5.3, 20.5.4 |
| `imc`       | `sdk/kronk/model/caching_imc*.go`: session reservation, publication, rollback; slot-only reuse (`SlotOnly`) | 20.5.4, 20.6.1 |
| `imcsystem` | `sdk/kronk/model`: the IMC System prefix pool                                 | 20.6.1         |
| `bucky`     | `sdk/bucky`: handle lifecycle (`Bucky`), one stream (`BuckyStream`) and the audio a decode takes (`DecodeWindow`) | 20.8.2         |
| `malina`    | `sdk/malina`: admission, workers, cancellation, `Unload`                      | 20.8.2         |

The header comment of each `.tla` file names the Go functions it covers and
what it leaves out. Each action in a spec is one step the Go code takes
without another goroutine seeing a half-way state, and is named after the Go
function it stands for.

The IMC models track snapshot identity across cancellation and storage.
They do not simulate token generation, speculative decoding, native KV
contents or disk I/O. Library initialization and server caches are outside
these models.

### Long prompts and tool calls

`BatchEngine` treats prefill as one decode. [ToolBatch](batch/ToolBatch.tla)
tracks it across `processBatch` iterations. One slot keeps preparing its IMC
prefix until it finishes. Meanwhile, each ready generator produces one token
per successful iteration.

`./check.sh ToolBatch` runs 12 workloads with one, two or four slots, a
512- or 2,048-token prefill limit while generating, and either exact prefix
reuse or a full IMC rebuild. Each session starts with 10,240 to 13,312 prompt
tokens and makes two tool calls. Results return immediately to the same slot.
Both reuse and rebuild use IMC. The model counts rows and iterations, not
elapsed time.

TLC checks that batches fit, token counts balance, ready generators never
skip a turn and every session finishes. `./apalache.sh ToolBatch` checks
safety for eight iterations, including the first transition from prefill
alone to prefill alongside generation.

## Files in a directory

| File              | Purpose                                                                   | In CI           |
| ----------------- | ------------------------------------------------------------------------- | --------------- |
| `<Name>.tla`      | The model and its rules.                                                  |                 |
| `MC<Name>.tla`    | Definitions only the checker needs (symmetry, constant values).           |                 |
| `A<Name>.tla`     | Apalache proof, extending the model with supporting invariants.           | must pass       |
| `A<Name>.cfg`     | Separate bounds or constants when the proof needs them.                   | must pass       |
| `<Name>.cfg`      | Safety and focused scenario checks, including progress when specified.    | must pass       |
| `<Name>Live*.cfg` | Liveness rules that must hold: "this eventually happens". Smaller bounds. | must pass       |
| `<Name>Known.cfg` | Historical counterexamples, including documented limits.                  | per-rule trace  |

New correctness rules run in normal CI even when they fail. A separate
config keeps one failure from hiding the other checks in that directory.
`Known.cfg` preserves older diagnostics. Entries marked "by design" record
intentional limits. They are not bug reports.

## Running

### Install on macOS

With [Homebrew](https://brew.sh) installed, run:

```shell
make install
```

This installs OpenJDK 25 with Homebrew, downloads and verifies the pinned
TLC and Apalache releases, and prints their versions. Rerunning it reuses
the cached downloads. Both scripts pick up Homebrew's JDK without changing
your shell settings. To try both checkers on a small model:

```shell
./check.sh ResetPCM
./apalache.sh ResetPCM
```

### TLC

Needs Java 11 or later. Upstream replaces the JAR under the same release
tag. `check.sh` downloads the tested `tla2tools.jar` from [this repository's
releases](https://github.com/ardanlabs/kronk_tla/releases) and checks its
SHA-256 on every run, including cache hits. Local installs and CI use the
same build.

```shell
./check.sh                  # every ordinary config
./check.sh pool             # one directory
./check.sh LateJoin         # one config, by name prefix
./check.sh --known          # check historical traces individually
./check.sh --known pool     # print each historical pool trace
```

TLC stops at the first violation in a run. `--known` runs each enabled
rule on its own and checks the violation name and TLC exit status. If a
rule now holds, review it and promote it to an ordinary check. A parse
error, deadlock or different violation cannot stand in for its trace.

#### Upgrading TLC

1. Download the JAR from [TLA+ Tools](https://github.com/tlaplus/tlaplus/releases).
   Compare `shasum -a 256 tla2tools.jar` with the release asset's SHA-256.
   Read `X-Git-Revision` from `unzip -p tla2tools.jar META-INF/MANIFEST.MF`.
2. Set `TLA_VERSION` in `check.sh` to `tlc-` followed by the first 12 characters
   of that revision. Update `TLA_SHA256` alongside it. Set `TLA_TOOLS_DIR` to
   the absolute directory containing the candidate JAR and run `./check.sh`
   and `./check.sh --known` before publishing.
3. Create a new GitHub release here with that tag and the unmodified JAR.
   Include the full upstream revision, license and checksum. Never replace an
   old asset. Verify a fresh download with `TLA_TOOLS_DIR="$(mktemp -d)" ./check.sh --install`
   before merging the pin. To roll back, restore both previous values.

### Apalache

Use Java 25 (as in CI), `shasum`, `tar` and `curl`. When `GH_TOKEN` is set
and `gh` is installed, the script downloads Apalache with `gh` as it does
in CI. Otherwise it uses `curl` without authentication. It verifies the pinned
release and caches it in `${XDG_CACHE_HOME:-$HOME/.cache}/kronk_tla/apalache`.

```shell
./apalache.sh                 # all symbolic checks
./apalache.sh admission       # four and eight callers
./apalache.sh AAdmission.cfg  # only the eight-caller proof
./apalache.sh ColdLoadCap     # two cold loads before publication
```

The runner prints each result and exits nonzero if any check fails. It
reads the constants from the named config. Each proof module selects its
safety rules explicitly. When adding a TLC invariant, include it in the
corresponding proof or check it separately with `induction+rules`. For
`SPECIFICATION Spec` it checks `Init` and `Next` directly. For `CallbackGate`'s
`Run` it checks `Begin` and `Transition`. TLC still checks fairness, liveness,
deadlocks, historical traces and rules using `ENABLED`, such as
`CanRetryUnload` and `InitRetryable`.

- **Induction** checks that `Init` establishes `IndInv` and that every
  `Next` step preserves it. `IndInv` includes the safety rules or implies
  them in a separate check (`induction+rules`). This covers any number of
  steps for the configured constants, not arbitrary numbers of callers,
  slots or keys. For the IMC models, `IndInit` describes the same states
  field by field to avoid enumerating all possible records.
- **Bounded checks** start from the scenario's initial states. A pass only
  covers the reported number of transitions. Two searches restrict the
  schedule. `ColdLoadCap` pauses one load before publication while another
  tries to load. `SpeechOutput` cancels a caller after a fatal output read
  and queues a second job before the loop handles the error. TLC checks both
  scenarios without those scheduling restrictions. `AMediaTransfer` has one
  media request and no cancellation. TLC adds a second request, IMC
  preparation and a cancelling client.

## Reading a failure

Apalache prints the violating states and `InvariantViolation` when it finds
a counterexample. A bounded trace starts at the scenario's initial state.
A failed preservation or implication check can start in a state that the
model cannot reach. Try to reach it from `Init` before treating it as a bug.
If the proof lacks a fact, add it to the invariant and prove it too. A type
error, unsupported operator or timeout also fails CI but provides no evidence
of a model violation.

TLC prints the broken rule, then numbered states. Each state names the action
that led to it (`<Load line 207 ...>`) and the value of every variable after
it. Read the action names top to bottom: they are the Go functions, in the
order that breaks the rule.

Then decide which side is wrong:

- **The Go code.** Reproduce the schedule against Kronk and file the
  reproduction there. Keep the failing check in the normal suite.
- **The spec.** Correct the action or the stated assumption. Check that the
  model still explores the case the rule is meant to cover.

## Findings so far

Reproduced against Kronk and filed:

| Finding                                                             | Rule                            | Status                                                         |
| ------------------------------------------------------------------- | ------------------------------- | -------------------------------------------------------------- |
| An abandoned IMC append left a stale rollback point                 | `imc`: `RollbackPaired`         | Fixed in [#1303](https://github.com/ardanlabs/kronk/pull/1303) |
| A request for a model that is still unloading fails                 | `pool`: `NoDuplicateKeyError`   | Fixed in [#1306](https://github.com/ardanlabs/kronk/pull/1306) |
| Concurrent cold loads exceeded the pool's item limit                | `pool`: `CapRespected`          | Fixed [#1301](https://github.com/ardanlabs/kronk/issues/1301) |
| A failed `Unload` prevented a second cleanup attempt                 | `admission`: `CanRetryUnload`   | Fixed [#1302](https://github.com/ardanlabs/kronk/issues/1302) |
| An acquire after invalidation returned a retired handle             | `pool`: `NoRetiredResult`       | Fixed [#1312](https://github.com/ardanlabs/kronk/issues/1312) |
| A partial PCM sample survived a stream reset                        | `bucky`: `FreshFrame`           | Fixed [#1313](https://github.com/ardanlabs/kronk/issues/1313) |
| A media worker rendered a different prefix from the validated plan  | `imc`: `PublishedConsistent`    | Fixed [#1314](https://github.com/ardanlabs/kronk/issues/1314) |
| Rejected loads lost their reservation when cleanup failed           | `lifecycle`: `ReservationCoversNative` | Fixed [#1315](https://github.com/ardanlabs/kronk/issues/1315) |
| An empty rendered prompt made no progress before the deadline       | `batch`: `JobTerminates`        | Fixed [#1318](https://github.com/ardanlabs/kronk/issues/1318) |
| A callback unloading another handle waited past the request deadline | `malina`: `RequestEnds`        | Fixed [#1319](https://github.com/ardanlabs/kronk/issues/1319) |
| Retrying a cancelled append saved the previous DFlash2 draft with a longer target | `imc`: `SavedPair` | Fixed [#1320](https://github.com/ardanlabs/kronk/issues/1320) |
| Cancelling a System cache replacement paired the new target with the previous prompt's DFlash2 draft | `imcsystem`: `DraftPaired` | Fixed [#1341](https://github.com/ardanlabs/kronk/issues/1341) |
| The pool kept returning a handle whose embedding, rerank or Decision engine had ended | `batchseq`: `NoDeadHit` | Fixed [#1346](https://github.com/ardanlabs/kronk/issues/1346) |
| A cap hit unloaded an idle model that could not make room under a shared memory budget | `pool`: `UsefulEviction` | Fixed [#1347](https://github.com/ardanlabs/kronk/issues/1347) |
| An acquire that replaced a failed model failed while earlier requests were still returning | `batchseq`: `RetireFailsOnlyOnUnloadError` | Fixed [#1349](https://github.com/ardanlabs/kronk/issues/1349) |
| With `imc-ram-copy: false`, a new conversation took the slot holding another conversation while a slot was empty | `imc`: `IdleHistoryKept` | Fixed [#1366](https://github.com/ardanlabs/kronk/issues/1366) |
| A Bucky request that arrived while `Unload` waited returned only when `Unload` did | `bucky`: `CancelledEntryEnds` | Fixed [#1367](https://github.com/ardanlabs/kronk/issues/1367) |
| A recovered panic in Bucky `NewStream` left the handle one place short | `bucky`: `PermitsMatchHolders`, `CounterMatchesCounted`, `QuiescentClean` | Fixed [#1368](https://github.com/ardanlabs/kronk/issues/1368) |
| A Bucky stream `Reset` left audio fed before it in the session after it | `bucky`: `ResetIsolatesAudio` | Fixed [#1369](https://github.com/ardanlabs/kronk/issues/1369) |
| Bucky `Reset` returned nil after a failed flush | `bucky`: `ResetNilMeansApplied` | Fixed [#1370](https://github.com/ardanlabs/kronk/issues/1370) |
| A Bucky `Feed` that overlapped `Close` returned nil for audio in no event | `bucky`: `NoAudioLeftBehind` | Fixed [#1371](https://github.com/ardanlabs/kronk/issues/1371) |
| A batch that llama rejected ended chat requests that had no rows in it | `batch`: `DecodeFailureSparesOthers` | Fixed [#1374](https://github.com/ardanlabs/kronk/issues/1374) |
| After a cancelled embedding request returned, its batch still ran while `ActiveStreams` was 0 | `batchseq`: `ActiveCoversNativeWork` | Fixed [#1375](https://github.com/ardanlabs/kronk/issues/1375) |
| After a cancelled `Decision` request returned, its evaluation still ran while `ActiveStreams` was 0 | `batchseq`: `ActiveCoversNativeWork` (`DecisionActive`) | Open [#1384](https://github.com/ardanlabs/kronk/issues/1384) |
| A Bucky stream decoded only the last 25 s of audio fed faster than it was decoded | `bucky`: `FedAudioDecoded` | Open [#1380](https://github.com/ardanlabs/kronk/issues/1380) |
| With `imc-ram-copy: false` and every slot holding a conversation, two conversations taking turns share one slot while an idle one keeps the other | `imc`: `NewestHistoryKept` | Open [#1381](https://github.com/ardanlabs/kronk/issues/1381) |
| With `imc-ram-copy: false` and a slot empty, a request that changes the end of its conversation starts from the first token on the empty slot | `imc`: `OwnHistoryUsed` | Open [#1382](https://github.com/ardanlabs/kronk/issues/1382) |

Four rules fail in the ordinary suite on purpose. `Model check (bucky)`
fails on `FedAudioDecoded` (`DecodeWindowBurst.cfg`,
[#1380](https://github.com/ardanlabs/kronk/issues/1380)), reproduced on
Kronk v1.33.5 and `581c33c3`. `Model check (imc)` fails
on `OwnHistoryUsed` (`SlotOnlyResume.cfg`,
[#1382](https://github.com/ardanlabs/kronk/issues/1382)) and
`NewestHistoryKept` (`SlotOnlyFull.cfg`,
[#1381](https://github.com/ardanlabs/kronk/issues/1381)); both were
reproduced on Kronk `581c33c3`. `Model check (batchseq)` fails on
`ActiveCoversNativeWork` (`DecisionActive.cfg`,
[#1384](https://github.com/ardanlabs/kronk/issues/1384)), reproduced on
Kronk v1.33.5 and `581c33c3`.

`Unload` closes admission before waiting for callers it has already counted.
Those callers can finish while the handle drains. A timeout during this wait
reopens admission. Once model cleanup starts, a failure permits only another
cleanup attempt. The pool can retain the closed handle and its reservation
for that retry. `GetExisting` can still see the handle (`CacheHoldsUsable`).
`Acquire` must check readiness before returning it (`AcquireReady`).

Three other scenarios originally needed controlled fault injection:
`ExpiryRace` paused Otter between its clock check and its deadline update;
`CachedMalina` and `SpeechOutput` injected native errors. Their model checks
run in ordinary CI alongside the reproduced cases.

| Config | Rule | Contract |
| --- | --- | --- |
| `ColdLoadCap` | `CapRespected` | An unpublished load already occupies an item slot. |
| `Admission` | `PermitCoversNativeWork` | Even on cancellation or panic, the forwarder drains the source before returning its permit. |
| `AdmissionLiveDrain` | `CancelledEntryEnds` | A cancelled caller can leave while another stream holds up unload, without relying on the unload deadline. |
| `Bucky` | `CancelledHandoff` | If cancellation wins at the state handoff, return the state without starting a decode or stream. |
| `BuckyLiveDrain` | `CancelledEntryEnds` | A caller that arrives while `Unload` waits for an open stream returns without relying on the unload deadline or on the stream's owner. |
| `BuckyStream` | `ResetAnswered` | A worker that took a `Reset` answers it before it exits. |
| `InterruptedUnload` | `CanRetryUnload` | Cleanup can be retried after it times out. |
| `LateJoin` | `NoRetiredResult` | An acquire started after successful invalidation cannot receive the unloaded handle. |
| `ExpiryRace` | `FreshWait` | After a deadline refresh, the next 10 ms tick wakes the caller to retry the cache hit. Fixed in [#1334](https://github.com/ardanlabs/kronk/pull/1334). |
| `SharedBudget` | `UsefulEviction` | At an item-cap hit, an idle model is unloaded only if it was idle while unloading it could make room for the load, even when another pool reserves from the same budget. |
| `BatchEngineEmpty` | `EmptyRejected`, `JobTerminates` | Reject an empty prompt before submission without needing cancellation or shutdown. |
| `BatchEngineReject` | `DecodeFailureSparesOthers` | A batch that llama rejects (invalid input, or no room in the KV cache) ends only the chat requests with rows in it. Fixed in [#1376](https://github.com/ardanlabs/kronk/pull/1376). |
| `DecodeWindow` | `FedAudioDecoded` (fails in `DecodeWindowBurst`) | Audio that `Feed` accepted is in the decode of a Final before it leaves the buffer. |
| `ResetPCM` | `FreshFrame` | After reset, a new PCM frame contains no byte from the previous session, even with an empty queue. |
| `CachedMalina` | `NoDeadHit`, `RetireFindsIdle`, `RetireWaitsForCalls`; `CachedMalinaLive`: `FlightEnds` | A same-ID cache hit cannot return a handle already closed by a native failure. The acquire that replaces the handle waits for the calls still counted on it, does not fail with "model in use", and leaves that wait without the 60 s eviction timer. Fixed in [#1358](https://github.com/ardanlabs/kronk/pull/1358). |
| `CallbackGate` | `RequestEnds` | A synchronous progress handler unloading a separate idle upscaler cannot block generation forever. |
| `RenderIdentity` | `PublishedConsistent` | The media worker uses the validated prompt and media even when the clock advances. |
| `DraftSave` | `SavedPair` | After cancellation and retry, a saved draft, if present, matches the target prefix. |
| `IMCSystemPool` | `DraftPaired`, `EmptyEntryClean` | Once a System target commits, its build replaces or clears the previous prompt's draft, and an aborted build empties both stores, even after cancellation. |
| `SystemSeed` | `PinsCounted`, `SystemPure`, `WorkingConsistent`, `DeferredHasFallback`, `SlotOnlyUntouched` | A request restarted from a System prefix releases its pin once, leaves the prefix unchanged and publishes or clears its own session. With `imc-ram-copy: false` no request reserves, builds or publishes anything. |
| `SlotOnly` | `OwnPrefixOnly`, `ResidentIsNative` | With `imc-ram-copy: false`, a request keeps only a prefix of its own prompt from the slot it is given, and an idle slot holds exactly the history it records, or nothing. |
| `SlotOnlyKeep` | `IdleHistoryKept` | With `imc-ram-copy: false`, a request is not given a slot that holds another conversation's history while an empty slot is idle. Holds since Kronk `581c33c3` and is part of the `ASlotOnly` proof; `SlotOnlyKnown.cfg` keeps the trace of `033df590` ([#1366](https://github.com/ardanlabs/kronk/issues/1366)). |
| `SlotOnlyResume` | `OwnHistoryUsed` (fails) | With `imc-ram-copy: false`, a request is not started on a slot where it reuses less than an idle slot holds of its own conversation. Violated on Kronk `581c33c3` when the model can rewind ([#1382](https://github.com/ardanlabs/kronk/issues/1382)). |
| `SlotOnlyFull` | `NewestHistoryKept` (fails) | With `imc-ram-copy: false` and no empty slot, a text request that continues no history is not given the history stored last while another conversation's older history is idle. Violated on Kronk `033df590` and `581c33c3` ([#1381](https://github.com/ardanlabs/kronk/issues/1381)). |
| `SpeechOutput` | `NoNextNative` | Cancellation cannot let another job run after a fatal output read failure. |
| `BatchSeqActive` | `ActiveCoversNativeWork`, `JobCountReturned`, `QuiescentClean` | A cancelled Embeddings or Rerank caller leaves one count of the handle with its job. The engine gives it back when it answers the job, so every input in a running batch belongs to a request `ActiveStreams` still counts, and no count outlives its job. Fixed in [#1378](https://github.com/ardanlabs/kronk/pull/1378). |
| `DecisionActive` | `ActiveCoversNativeWork` (fails) | The same rule for `Kronk.Decision`. The decision scheduler returns to a cancelled caller without a count for its job, so the evaluation that carries the request runs while `ActiveStreams` is 0. On Kronk `581c33c3`, `ActiveStreams()` was 0 after a cancelled `Decision` call in 56 of 56 trials and 1 after a cancelled `Embeddings` call in 18 of 18 ([#1384](https://github.com/ardanlabs/kronk/issues/1384)). |
| `DeadEngine` | `NoDeadHit`, `NoHitAfterError`, `RetireFailsOnlyOnUnloadError`, `WaitCanWake`; `DeadEngineLive`: `AcquireReturns` | A same-key acquire cannot return a Kronk handle whose embedding, rerank or Decision engine has ended after a fatal evaluation, and a caller that has the evaluation error is not given the same handle again. Fixed in [#1348](https://github.com/ardanlabs/kronk/pull/1348). The acquire that retires such a handle waits for its calls to return and fails only if the unload fails; it returns without its 60 s limit. Fixed in [#1358](https://github.com/ardanlabs/kronk/pull/1358). |
| `DeadSpeech` | `NoDeadHit`, `NoHitAfterFailure`, `RetireFailsOnlyOnUnloadError`, `WaitCanWake`; `DeadSpeechLive`: `AcquireReturns` | A same-key acquire cannot return a Kronk handle whose speech engine a native failure has shut down, and once any caller has that failure no acquire returns the handle. Fixed in [#1348](https://github.com/ardanlabs/kronk/pull/1348). The retiring acquire follows the same rules as in `DeadEngine`. |
| `MediaTransfer` | `DecodedIsStaged`, `NoOrderFailure`, `ProjectionReleased` | A tray decodes exactly the rows staged for it, direct media is its last contribution, and each projection is freed while its chunks are alive. |

`DeadEngine` adds the pool and Kronk admission to `BatchSeq`. `NoDeadHit`
failed in the ordinary suite until [#1348](https://github.com/ardanlabs/kronk/pull/1348).
On Kronk `b18818d2f`, an injected evaluation error ended the embedding
engine. The pool then returned the same handle to 20 requests sent 100 ms
apart with a 500 ms idle timeout, and each got the first request's error.
The handle was replaced after `InvalidateSync` or after an idle timeout with
no requests. No native failure was observed on a real model.

Since the fix, `Kronk.Ready` also asks the model, which answers false once
its engine has closed admission, and the next acquire retires the handle.
The engine closes admission before it answers the jobs of the failed
evaluation. `BatchSeq` checks that order (`FatalMeansClosed`), and
`NoHitAfterError` follows a caller that has the error back into the pool.
Both `DeadEngine` rules run in `DeadEngine.cfg`. Apalache proves all three
by induction (`ABatchSeq`, `ADeadEngine`).

From Kronk `581c33c3` a cancelled Embeddings or Rerank job keeps one count
of `Kronk.ActiveStreams` until the engine answers it. `BatchSeq` has the
count as `held` (constant `JobHoldsHandle`), and `DeadEngine` reads it
wherever the pool or `UnloadIfIdle` asks whether the handle is busy.
`JobCountReturned` and `BatchSeqLive`'s `JobCountEnds` check that every such
count is given back. `BatchSeqKnown.cfg` sets `JobHoldsHandle = FALSE` to
keep the trace of the code before the change. `Kronk.Decision` passes no
count to its scheduler, so `DecisionActive.cfg` runs the same rule for it
and fails.

`DeadSpeech` adds the same two layers to `Speech`. The speech engine did
not change in #1348: it already stopped before it answered the failed job.
With `Kronk.Ready` as it was on Kronk `b18818d2f`, `NoDeadHit` fails in 14
states, so the pool returned a speech handle whose engine a fatal step or a
failed reset had shut down. That case was modeled only; no Go test or
native failure reproduced it. Both rules hold on `2f07da19` and run in
`DeadSpeech.cfg` and the Apalache proof (`ADeadSpeech`).

On `2f07da19` the acquire that retired a closed handle failed while calls
were still counted on it ([#1349](https://github.com/ardanlabs/kronk/issues/1349)).
In a Go test with 8 clients and one injected evaluation error, 42 of 200
repetitions lost further requests in `Acquire`, 381 in total. Since
[#1358](https://github.com/ardanlabs/kronk/pull/1358) the flight waits: it
invalidates the handle once no call is active, looks again on a 10 ms tick
after a refusal, and returns an error only for an unload that failed. Both
models follow that loop. `RetireFailsOnlyOnUnloadError` fails with the
earlier step, and `WaitCanWake` and `AcquireReturns` fail without the tick.
`AcquireReturns` is a liveness rule (`DeadEngineLive.cfg`,
`DeadSpeechLive.cfg`): every acquire returns without the flight's 60 s
limit, in runs where outside invalidation stops. The same Go test on
`033df590` lost no request in `Acquire` in 200 of 200 repetitions.

`CachedMalina` follows the same loop. A native failure closes a Malina
handle while the failing request is still counted. With the earlier
`InvalidateSync` step the acquire returned `ErrModelInUse` in 16 states
(`RetireWaitsForCalls`), the Malina form of #1349. That case was modeled
only. `CachedMalinaLive.cfg` checks that the wait ends without
`maxEvictionWait` (`FlightEnds`); with the recheck removed it does not.
`PoolEngine` and `Lifecycle` follow the loop too. `ClosedEntryIdle` shows
that a closed generation handle never has a counted request, so they do
not reach the wait.

`MediaTransfer` has no counterexample on Kronk `581c33c3`. It assumes that
`mtmd_batch_transfer_output` copies rows into the destination batch
(`TransferCopies`). The shared tray frees the projection before it decodes,
so with a library that borrowed instead, `NoDanglingRows` fails. Check the
assumption again when the llama.cpp build in `sdk/tools/libs` changes. It
was last read in the b13875 sources, the build Kronk `033df590` pins: the
transfer copies the rows, and the source can be freed when it returns. Since
`033df590` the text of a text-only IMC preparation is staged on the isolated
batch as well, so `MediaTransferPrep.cfg` also prepares a prompt of two text
chunks. Without the clear in `stageMRoPEText`, `DecodedIsStaged` fails on it
in 7 states. Since `242e24a7` a batch that llama rejects ends only the slots
with rows in it, the owner of staged media included; `MediaPrepare` and
`MediaTransfer` follow that.

`DraftSave` covers a working session. Its draft snapshot completes independently
of request cancellation once the target commits. The System pool keeps separate
RAM snapshots of the system prompt, independent of conversation rollback, and
since [#1343](https://github.com/ardanlabs/kronk/pull/1343) its draft snapshot
and its abort ignore request cancellation in the same way.

`DraftPaired` was a historical trace until then. It reproduced on Kronk
`c8252b093` with Inkling-2-Mini and DFlash2: fill one System entry with prompt
A, replace it with an equal-length prompt B, and cancel after the target
commits but before the draft write. The next System hit for B restored B's
target and A's draft. The rule now runs in `IMCSystemPool.cfg` and the
Apalache proof.

`SlotOnly` covers slot-only reuse (`imc-ram-copy: false`), added in Kronk
`96f1f599`: no session pool, no System entries, and a resident sequence as
the only reusable state. `SystemSeed` follows one such request on one slot
with a drafter; `SlotOnly` has two slots and two concurrent requests and
adds `selectIdleSlot`. `OwnPrefixOnly` and `ResidentIsNative` hold and are
proved by induction (`ASlotOnly`). A slot-only start on a slot without a
record does not clear the native sequence, so it relies on
`ResidentIsNative`.

`IdleHistoryKept` failed in `SlotOnlyKeep.cfg` until Kronk `581c33c3`
([#1366](https://github.com/ardanlabs/kronk/issues/1366)). With the model
able to rewind (full attention, no drafter), conversation A finished on
slot 1 and the first request of conversation B, which shares at least its
first tokens with A, was started there while slot 2 was empty. B kept the
shared prefix and A's history was removed; with no RAM copy A's next turn
had nothing to resume. On Kronk `033df590` with Qwen3-0.6B, two slots and
two conversations taking turns, all eight turns ran on slot 0 and each
reused 34 tokens: 120,437 prompt tokens were processed over four turns
each, against 48,273 when the two first turns were sent together and 48,242
with the RAM copy on. Since `581c33c3`, while an empty slot is idle a
populated slot is taken only by a request that matches the whole stable
input of its history (`EmptyFirst = TRUE` in the model). The rule now holds
in `SlotOnlyKeep.cfg` and in the Apalache proof; `SlotOnlyKnown.cfg` keeps
the old order (`EmptyFirst = FALSE`) and its trace.

The new test has a cost that `OwnHistoryUsed` shows in
`SlotOnlyResume.cfg`. A request that shares most of its conversation's
history, but not the whole previous input, no longer counts as a
continuation. While another slot is empty it is started there from the
first token, and the old history stays on its slot. In the Go code this is
a request whose last message was edited, an earlier turn asked again, or a
history the client shortened. The rule holds with the old order and when
the model cannot rewind. On Kronk `581c33c3` with Qwen3-0.6B and two slots,
a third turn sent again with a different last message ran on the empty slot
and reused 0 of its 18,098 prompt tokens; on `033df590`, on one slot and
with the RAM copy on it reused 12,088 on its own slot (3 of 3 runs each,
[#1382](https://github.com/ardanlabs/kronk/issues/1382)).

`NewestHistoryKept` fails in `SlotOnlyFull.cfg` under both orders. Once
every slot holds a history, the first slot with the longest match wins, and
every other conversation matches the shared first tokens. With A and B on
slots 1 and 2 and A stored last, a new conversation C takes slot 1; A's
next turn takes slot 1 back, and C's next turn does the same, while B's
older history stays on slot 2. A slot becomes empty again only after a
request that fails, is cancelled or cannot leave a resident. No Kronk
document states this rule, and the #1366 fix leaves this case as it was.
On Kronk `581c33c3` with Qwen3-0.6B and two slots, A on slot 0 and an idle B
on slot 1, four turns each of A and C all ran on slot 0 and processed
120,433 prompt tokens; with the idle B on slot 0 the same requests processed
48,236 (3 of 3 runs each,
[#1381](https://github.com/ardanlabs/kronk/issues/1381)).

`UsefulEviction` failed in `SharedBudget.cfg` until
[#1348](https://github.com/ardanlabs/kronk/pull/1348). On Kronk
[`c8252b093`](https://github.com/ardanlabs/kronk/commit/c8252b093e29e5d3952af1644f4adb42fa5bc857)
two pools shared 19 GiB. The first pool hit its one-item cap and checked that
a 14 GiB load fit alongside its active 4 GiB model. The second pool reserved
6 GiB before the model went idle. The first pool unloaded it anyway, then
returned `ErrServerBusy`: even an empty local pool had only 13 GiB available.
In a controlled Go test, moving the second reservation before the budget
check kept the resident cached. Both orders returned the same error.
`evictOneIdle` now checks the budget when it finds the first idle entry, so
the late reservation sends the choice through `selectEvictionVictim` and the
resident stays cached. The rule runs unchanged in `SharedBudget.cfg` and the
bounded Apalache check.

Five Bucky findings, seven rules in all, failed until
[#1377](https://github.com/ardanlabs/kronk/pull/1377). They were reproduced on Kronk v1.33.5 with the public SDK
and `ggml-tiny.bin`. `Unload` now sets the shutdown flag, unlocks and then
waits, so a request that arrives during the wait is refused with
`ErrModelUnavailable`; a wait that times out clears the flag. `NewStream`
releases its permit in a defer when the start returns no stream. The stream
worker drains its input before it applies a `Reset` and sends the result of
the reset back to the caller. `Feed` checks for `Close` under a mutex that
the worker takes for the drain before its final flush. The rules run
unchanged in `Bucky.cfg` (with a panicking option), `BuckyLiveDrain.cfg`,
`BuckyStream.cfg` and the Apalache proofs. The constant `Before1377 = TRUE`
selects the code as it was; `BuckyKnown.cfg` and `BuckyStreamKnown.cfg` set
it, so `./check.sh --known bucky` still prints the six safety traces.
`ResetAnswered` is new: `Reset` no longer waits for the worker's exit, so a
worker that took a reset must answer before it exits. `NoNewEntry` and the
new form of `MarkedMeansFreed` state the `Unload` window: nothing is counted
while the flag is set, and no flag is left by an `Unload` that returned
busy.

`DecodeWindow` counts the audio of one stream in units. `BuckyStream` knows
the buffer only as empty or not. Each decode for a Final takes the trailing
`MaxUtteranceMs` of the buffer; the commit, the flush of a `Reset` and the
final flush of `Close` then drop the rest. `FedAudioDecoded` says that every
unit whose `Feed` returned nil is in the decode of some Final once it has left
the buffer. It holds in `DecodeWindow.cfg`, where the producer never lets more
than one window of audio wait in the stream, and fails in
`DecodeWindowBurst.cfg`, where it does not wait: three units against a window
of two, five steps (`Feed`, `Feed`, `RecvIn`, `Feed`, then `Reset` or
`Close`). With a window of three units, or a decode that takes the whole
buffer, the rule holds there too. On Kronk `581c33c3` and v1.33.5 a 67.7 s
clip of 7 parts gave 2 of the 7 when fed in one call or in 100 ms chunks
without a pause (24 of 24 trials on each), and all 7 with
`WithMaxUtteranceMs(120000)`; fed at the pace of the recording it gave all 7
on `581c33c3` in 3 of 3 runs
([#1380](https://github.com/ardanlabs/kronk/issues/1380)). The rule stays in
the ordinary suite, so `check.sh` fails on it until Kronk changes.

Additional historical findings:

| Finding                                                                                | Rule                                                 | Status |
| -------------------------------------------------------------------------------------- | ---------------------------------------------------- | ------ |
| A failed eviction leaves a closed Malina handle in the pool's cache                    | `malina`: `FailedUnloadKeepsHandleOpen`              | By design |
| Failed eviction can restore a handle that rejects new requests                        | `lifecycle`: `CacheHoldsUsable`                      | By design |
| A stream closes without a terminal event on stop (direct `sdk/kronk/model` callers only) | `batch`: `TerminalBeforeCloseOnStop`                 | By design; [#1372](https://github.com/ardanlabs/kronk/issues/1372) closed without a change |
| A Malina run cancelled at its start can skip its cancel reset (no effect seen)         | `malina`: `DirtyNeverReused`                         | [#1373](https://github.com/ardanlabs/kronk/issues/1373) closed without a change |
| A decode failure other than a rejected batch ends chat requests that had no rows in it | `batch`: `DecodeFailureSparesOthers`                 | By design; the rejected batch of [#1374](https://github.com/ardanlabs/kronk/issues/1374) is fixed in [#1376](https://github.com/ardanlabs/kronk/pull/1376) |
| The batch of a cancelled embedding request still runs while no stream is counted       | `batchseq`: `ActiveCoversNativeWork`                 | Fixed [#1375](https://github.com/ardanlabs/kronk/issues/1375) for Embeddings and Rerank through a Kronk handle; the trace is the code before it. Decision: see `DecisionActive` |

The stream closed without a terminal response in 4 of 4 runs of a program
that called `sdk/kronk/model` directly with a slow reader; through
`kronk.Kronk` it ended with a finish reason. Kronk closed #1372 without a
change: the package documents itself as internal, and `Kronk.Unload` waits
for active streams before it stops the engine. After a Malina reset was left
out, the next `flux2-klein-9b` generation was identical to a fresh baseline
in 40 of 40 images. Kronk closed #1373 without a change: the native library
resets the context itself before `Generate` returns, and the explicit call
does nothing on an idle context.

With a decode made to fail by a test hook, both chat requests on a two-slot
model returned the error in 12 of 12 runs on v1.33.5 and `033df590`, the one
with no rows in the batch included; both completed when sent again. Since
Kronk `242e24a7` a batch that llama rejects ends only the requests with rows
in it: `DecodeFailureSparesOthers` runs unchanged in `BatchEngineReject.cfg`
and in the Apalache induction of `ABatchEngineReject.cfg`. A Go error, any
other return code and a tray over `NBatch` still end every request in
progress, and `BatchEngineKnown.cfg` keeps that trace.

After a cancelled embedding request returned, exactly one more batch of its
inputs was evaluated in 160 of 160 trials, and the next request waited up to
82 ms with the default settings and up to 786 ms with 8 inputs per batch.
Kronk [#1378](https://github.com/ardanlabs/kronk/pull/1378) closed #1375: the rule holds in `BatchSeqActive.cfg`
and Apalache proves it by induction for the sequence-batch engine
(`ABatchSeq`).

## Adding a spec

Add the TLC runs to `RUNS` in `check.sh`, the symbolic checks to `apalache.sh`
and the source paths, including shared dependencies, to `kronk.paths`. For a
new directory, add it to the shared matrix in `.github/workflows/tla.yml`.
Register historical traces in `KNOWN` in `check.sh`. CI runs that step only
for directories containing a `*Known.cfg` file.
Use `\* @type:` comments on constants and variables in the shared model.
Keep proof-only predicates in the `A` module so both checkers use the same
actions.

Conventions the existing specs follow:

- One action per atomic Go step, named after the Go function. If an action
  merges several steps, the header says why no other goroutine can tell.
- An assumption is a named `CONSTANT`, never a silently weaker rule.
- Keep a failing correctness rule in CI. Use a scratch copy to check that
  correcting the modelled behaviour makes the same rule pass.
- Seed a deliberate bug in a scratch copy and confirm a rule catches it. A
  model that cannot fail proves nothing.
