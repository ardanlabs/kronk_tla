# kronk_tla

TLA+ models of the concurrent parts of [Kronk](https://github.com/ardanlabs/kronk),
including its audio (Bucky) and image (Malina) SDKs. New TLA+ work for any of
the three belongs here, not in the Kronk repository.

Each directory holds a small model of one piece of concurrent Go code, written
in [TLA+](https://lamport.azurewebsites.net/tla/tla.html). A model lists the
steps each goroutine can take and the rules that must always hold. The TLC
checker then tries every order in which those steps can interleave and prints
the exact sequence of steps that breaks a rule, if one exists.

A race test finds an interleaving only when the scheduler happens to produce
it. TLC finds it whenever it exists within the bounds of the model, which are
small on purpose: two or three clients, keys or slots.

**The checker proves the model, not the Go code.** A model is hand-written
from the code and is only as good as its match with it. A passing run means
the design holds as modelled, within those bounds. A failing run is a
candidate defect until it is reproduced against the real code.

## Keeping up with Kronk

The models follow Kronk's `main` branch. Nothing here runs or imports Kronk,
so a model goes stale silently when the code it describes changes. Three files
guard against that:

- `kronk.paths` lists the Go files each spec models.
- `kronk.reviewed` holds the Kronk commit every spec was last compared with.
- `drift.sh` names the specs whose files changed in Kronk since that commit.

The `Kronk drift` workflow runs `drift.sh` on every push to Kronk's `main`
and fails when a modelled file changed. To clear it, review each named spec
against the new code, update it where the code changed what it models, and
write the new commit to `kronk.reviewed`.

```shell
./drift.sh ../kronk origin/main
```

### When a check fails

A failing run opens an issue in this repository, so it is not missed:

| Check         | Runs on                                  | Issue label   |
| ------------- | ---------------------------------------- | ------------- |
| `Kronk drift` | every push to Kronk's `main`             | `kronk-drift` |
| `TLA+`        | every push to `main` here (not on a PR)  | `tla-failure` |

There is one open issue per label. A later failing run rewrites its body and
comments when the report changed; the next passing run closes it.
`report.sh` does this.

Nothing is opened in Kronk automatically. A drift failure says a model needs
a review, not that Kronk has a defect. A rule that fails after that review is
reproduced against Kronk first and then filed there by hand.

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
| `admission` | `sdk/kronk`: request admission and `Unload`                                   | 20.5.3         |
| `lifecycle` | Pool eviction, `Kronk.Unload`, `Model.Unload` and engine stop, end to end     | 20.5.2–20.5.4  |
| `batch`     | `sdk/kronk/model/batchgen_*.go`: queue, slots, delivery, stop                 | 20.5.3, 20.5.4 |
| `batchseq`  | `sdk/kronk/model`: embedding and rerank scheduling                            | 20.5.5         |
| `speech`    | `sdk/kronk/model/speech_engine.go`: submit, claim, stop                       | 20.5.3         |
| `media`     | `sdk/kronk/model/batchgen_media_prepare.go`: the worker and who frees what    | 20.5.4         |
| `imc`       | `sdk/kronk/model/caching_imc*.go`: session reservation, publication, rollback | 20.6.1         |
| `imcsystem` | `sdk/kronk/model`: the IMC System prefix pool                                 | 20.6.1         |
| `bucky`     | `sdk/bucky`: handle lifecycle (`Bucky`) and one stream (`BuckyStream`)        | 20.8.2         |
| `malina`    | `sdk/malina`: admission, workers, cancellation, `Unload`                      | 20.8.2         |

The header comment of each `.tla` file names the Go functions it covers and
what it leaves out. Each action in a spec is one step the Go code takes
without another goroutine seeing a half-way state, and is named after the Go
function it stands for.

Not modelled, because there is nothing to interleave: MTP, speculation and
resident sequences (engine goroutine only), disk storage, library
initialization and the server's caches (one lock each).

## Files in a directory

| File              | Purpose                                                                   | In CI           |
| ----------------- | ------------------------------------------------------------------------- | --------------- |
| `<Name>.tla`      | The model and its rules.                                                  |                 |
| `MC<Name>.tla`    | Definitions only the checker needs (symmetry, constant values).           |                 |
| `<Name>.cfg`      | Safety rules that must hold: "this never happens".                        | must pass       |
| `<Name>Live*.cfg` | Liveness rules that must hold: "this eventually happens". Smaller bounds. | must pass       |
| `<Name>Known.cfg` | Rules the Go code breaks today, each with the trace that breaks it.       | must still fail |

A `Known.cfg` file is the list of open findings; a spec with none (`imc`,
`media`) has no such file. Each entry says what it needs and how sure it is.
An entry marked "by design" records a limit the code accepts on purpose.

## Running

Needs Java 11 or later. The script downloads the TLA+ tools jar once, at a
pinned version, and verifies its checksum.

```shell
./check.sh                  # every spec, about 9 minutes on 16 cores
./check.sh pool             # one directory
./check.sh PoolEngineLive   # one config, by name prefix
./check.sh --known          # confirm every Known.cfg still fails
./check.sh --known pool     # print the trace of the first broken pool rule
```

TLC stops at the first rule that fails. To see the trace of another rule in a
`Known.cfg`, comment out the rules above it.

## Reading a failure

TLC prints the broken rule, then numbered states. Each state names the action
that led to it (`<Load line 207 ...>`) and the value of every variable after
it. Read the action names top to bottom: they are the Go functions, in the
order that breaks the rule.

Then decide which side is wrong:

- **The Go code.** Reproduce it against the real code, then file a Kronk
  issue with the reproduction. Move the rule to `Known.cfg` with a comment
  giving the trace and the issue link.
- **The spec.** It no longer matches the code. Update the action.

When Kronk fixes a known rule, change the spec to match the fixed code and
move the rule from `<Name>Known.cfg` to `<Name>.cfg`. CI fails if a
`Known.cfg` stops failing, so this is not forgotten.

## Findings so far

Reproduced against Kronk and filed:

| Finding                                                             | Rule                            | Status                                                         |
| ------------------------------------------------------------------- | ------------------------------- | -------------------------------------------------------------- |
| An abandoned IMC append left a stale rollback point                 | `imc`: `RollbackPaired`         | Fixed in [#1303](https://github.com/ardanlabs/kronk/pull/1303) |
| A request for a model that is still unloading fails                 | `pool`: `NoDuplicateKeyError`   | Fixed in [#1306](https://github.com/ardanlabs/kronk/pull/1306) |
| Concurrent first requests load more models than the pool's limit    | `pool`: `CapRespected`          | [#1301](https://github.com/ardanlabs/kronk/issues/1301)        |
| A failed `Unload` leaves the model in memory with no way to free it | `admission`: `MarkedMeansFreed` | [#1302](https://github.com/ardanlabs/kronk/issues/1302)        |

Read from the code and found by a model, but not yet reproduced:

| Finding                                                                                | Rule                                                 |
| -------------------------------------------------------------------------------------- | ---------------------------------------------------- |
| A Bucky stream `Reset` can leave audio fed before it in the session after it           | `bucky`: `ResetIsolatesAudio`                        |
| A failed eviction leaves a closed Malina handle in the pool's cache                    | `malina`: `FailedUnloadKeepsHandleOpen`              |
| A handle rejected by validation whose unload then fails leaks its native model         | `lifecycle`: `ReservationCoversNative`               |
| A cancelled request that arrives during an unload waits for the unload                 | `admission`: `CancelledEntryEnds`                    |
| A stream closes without a terminal event on stop (direct `model.Model` callers only)   | `batch`: `TerminalBeforeCloseOnStop`                 |
| Bucky `Reset` returns nil after a failed flush; a `Feed` that overlaps `Close` is lost | `bucky`: `ResetNilMeansApplied`, `NoAudioLeftBehind` |

The rest of each `Known.cfg` is either a narrower form of the above or marked
by design.

## Adding a spec

Add the directory, then add its runs to `RUNS` (and `KNOWN`) in `check.sh`
its name to the matrix in `.github/workflows/tla.yml`, and the Go files it
models to `kronk.paths`.

Conventions the existing specs follow:

- One action per atomic Go step, named after the Go function. If an action
  merges several steps, the header says why no other goroutine can tell.
- An assumption is a named `CONSTANT`, never a silently weaker rule.
- A rule that fails goes in `Known.cfg`, never stays in a CI config.
- Seed a deliberate bug in a scratch copy and confirm a rule catches it. A
  model that cannot fail proves nothing.
