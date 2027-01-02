#!/usr/bin/env bash
# Symbolic safety checks. Run all, one model directory, or a config prefix.
set -euo pipefail

version=0.63.0
digest=a756e96af249bf33cd7629667a49472cb26ac8227c48583da139b414834d59df
archive="apalache-$version.tgz"
cache="${XDG_CACHE_HOME:-$HOME/.cache}/kronk_tla/apalache"
root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$root/java.sh"
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT

verify() {
  echo "$digest  $1" | shasum -a 256 -c -
}

if [[ ! -f "$cache/$archive" ]] || ! verify "$cache/$archive"; then
  mkdir -p "$cache"
  if [[ -n ${GH_TOKEN:-} ]] && command -v gh >/dev/null; then
    gh release download "v$version" -R apalache-mc/apalache -p "$archive" -D "$work"
  else
    curl -fsSL --retry 3 --retry-connrefused -o "$work/$archive" \
      "https://github.com/apalache-mc/apalache/releases/download/v$version/$archive"
  fi
  verify "$work/$archive"
  mv "$work/$archive" "$cache/$archive"
fi
if [[ ${1:-} == --install ]]; then
  echo "apalache: verified $version"
  exit 0
fi
tar -xzf "$cache/$archive" -C "$work"
checker="$work/apalache-$version/bin/apalache-mc"
echo '{}' > "$work/options.json"

# Reuse the safety rules and constants. TLC handles symmetry, fairness,
# deadlocks and temporal properties. Focused INIT/NEXT pairs stay intact.
safety_config() {
  awk '
    { sub(/\\\*.*/, "") }
    !NF || $1 == "SYMMETRY" || $1 == "CHECK_DEADLOCK" { next }
    $1 == "SPECIFICATION" && $2 == "Spec" { print "INIT Init\nNEXT Next"; next }
    $1 == "SPECIFICATION" && $2 == "Run" { print "INIT Begin\nNEXT Transition"; next }
    $1 == "PROPERTY" || $1 == "PROPERTIES" { temporal = 1; next }
    $1 ~ /^INVARIANTS?$/ { temporal = 0; rules = 1; count += NF - 1; print; next }
    !temporal { print; if (rules) count += NF }
    END { if (!count) { print "No safety rules in " FILENAME > "/dev/stderr"; exit 1 } }
  ' "$1"
}

check() {
  local phase=$1 length=$2 code=0
  shift 2
  local label="$dir/$cfg.cfg: $phase" out reason
  out=$(mktemp -d "$work/run.XXXXXXXX")
  echo "::group::apalache: $label"
  TMPDIR="$work" "$checker" --config-file="$work/options.json" --out-dir="$work/out" \
    --run-dir="$out" check --config="$work/safety.cfg" --length="$length" \
    --no-deadlock "$@" "$root/$dir/$module.tla" > "$out/log" 2>&1 || code=$?
  if [[ $code == 0 ]] && grep -q 'The outcome is: NoError' "$out/log"; then
    grep -E 'Set an invariant|Total time|Checker reports' "$out/log"
    echo '::endgroup::'
    echo "apalache: PASS $label"
    return 0
  fi

  if [[ $code == 12 && -f "$out/violation1.tla" ]]; then
    case $phase in
      preservation|implication) reason='proof failed; check reachability' ;;
      *) reason='invariant violation from initial state' ;;
    esac
    grep -E 'Set an invariant|violated\.|Total time' "$out/log"
    cat "$out/violation1.tla"
  else
    reason='checker error or incomplete check'
    cat "$out/log"
  fi
  echo '::endgroup::'
  echo "apalache: FAIL $label: $reason (exit $code)"
  failed=1
  return 1
}

filter=${1:-}
failed=0
ran=0
run() {
  local dir=$1 module=$2 cfg=$3 mode=$4
  shift 4
  if [[ -n $filter && $dir != "$filter" && $cfg.cfg != "$filter"* ]]; then
    return
  fi
  ran=1
  safety_config "$root/$dir/$cfg.cfg" > "$work/safety.cfg"
  if [[ $mode == induction || $mode == induction+rules ]]; then
    # The IMC models generate IndInv states field by field in IndInit.
    local start=${1:-IndInv} actions=${2:-}
    # A failed step or implication may start in an unreachable state.
    check base 0 --inv=IndInv || return 0
    check preservation 1 --init="$start" --inv="IndInv${actions:+,$actions}" || return 0
    if [[ $mode == induction+rules ]]; then
      check implication 0 --init="$start" || return 0
    fi
  else
    check "bounded to $mode steps" "$mode" "$@" || return 0
  fi
}

# Directory, module, config, proof mode or number of transitions.
# induction proves IndInv. Add +rules to check the config's full list too.
run pool APoolEngine APoolEngine induction IndInv AcquireReadyStep
# Count slot reservation before loading and allow the shared flight to retry.
run pool APoolEngine ColdLoadCap 16 --next=ColdLoadStep
run pool LateJoin LateJoin 33
run pool ExpiryRace ExpiryRace 24
# Both pools' environment steps and the four steps of evictOneIdle. Five
# reach every state; the sixth is the eviction after selectEvictionVictim,
# which only a selection that ignores the budget can take here.
run pool SharedBudget SharedBudget 6
run admission AAdmission Admission induction+rules IndInv NoNewEntryStep,CancellationWinsStep
run admission AAdmission AAdmission induction+rules IndInv NoNewEntryStep,CancellationWinsStep
run lifecycle ALifecycle Lifecycle induction+rules
run imc AIMCPublication AIMCPublication induction IndInit
run imc RenderIdentity RenderIdentity 9
run imc DraftSave DraftSave 26
run imc ASlotOnly SlotOnly induction+rules IndInit
run imcsystem AIMCSystemPool IMCSystemPool induction+rules IndInit ImmutableStep,PinnedUnchangedStep
run imcsystem ASystemSeed SystemSeed induction+rules IndInit
run batch ABatchEngine ABatchEngine induction
run batch ABatchEngine BatchEngineEmpty induction
run batch ABatchEngine ABatchEngineReject induction
run batch ToolBatch ToolBatch 8
run batchseq ABatchSeq ABatchSeq induction
# TLC explores both completely. Ten steps of the pool and Kronk rules take
# under a minute. A caller comes back with the evaluation error after 21
# steps, out of reach of a bounded search, so NoDeadHit and NoHitAfterError
# are proved by induction on top of the BatchSeq proof.
run batchseq DeadEngine DeadEngineBase 10
run batchseq ADeadEngine DeadEngine induction
run media AMediaPrepare MediaPrepare induction
run media MediaTransfer AMediaTransfer 13
run speech ASpeech Speech induction
run speech ASpeechOutput SpeechOutput 21 --next=ReadRace --inv=Safety
run speech ADeadSpeech DeadSpeech induction+rules
# InitRetryable uses ENABLED; only TLC checks that clause.
run bucky ABucky Bucky induction IndInv NoNewEntryStep
run bucky ABuckyStream BuckyStream induction+rules
run bucky ResetPCM ResetPCM 8
# Nine steps reach every state of the paced producer.
run bucky DecodeWindow DecodeWindow 9
run malina AMalina Malina induction+rules
run malina CachedMalina CachedMalina 16
run malina CallbackGate CallbackGate 12

if [[ $ran == 0 ]]; then
  echo "apalache: no run matches '$filter'" >&2
  exit 1
fi
exit "$failed"
