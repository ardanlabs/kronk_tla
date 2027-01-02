#!/usr/bin/env bash
# Parse and model-check every TLA+ spec in this repository.
#
#   ./check.sh            # all runs
#   ./check.sh pool       # the runs of one spec directory
#   ./check.sh PoolEngine # runs whose config name starts with PoolEngine
#   ./check.sh --known [pool]  # the *Known.cfg files; see below
#
# --known checks the historical counterexamples separately. TLC stops at
# the first violation, so each run must fail on exactly the named rule.
# New correctness checks go in RUNS even if they currently fail.
#
# Needs Java 11 or later. The TLA+ tools jar is downloaded once, at a pinned
# release, and verified against a pinned checksum. Set TLA_TOOLS_DIR to choose
# where it is kept.
#
# Upstream rebuilds v1.8.0 in place. Each release here preserves one
# tested jar, tagged by its upstream Git revision. See README for upgrades.
set -euo pipefail

TLA_VERSION="tlc-a121004b223a"
TLA_SHA256="704bd66f31a55be2ae09fa9cda863360711b1bbbb8b24a843911d2e467205cd0"
TLA_URL="https://github.com/ardanlabs/kronk_tla/releases/download/${TLA_VERSION}/tla2tools.jar"

# One line per run: directory, module given to TLC, config file.
RUNS=(
  "pool MCPoolEngine PoolEngine.cfg"
  "pool MCPoolEngine PoolEngineLive.cfg"
  "pool MCPoolEngine ColdLoadCap.cfg"
  "pool LateJoin LateJoin.cfg"
  "pool ExpiryRace ExpiryRace.cfg"
  "pool SharedBudget SharedBudget.cfg"
  "admission MCAdmission Admission.cfg"
  "admission MCAdmission AdmissionLive.cfg"
  "admission MCAdmission AdmissionLiveDrain.cfg"
  "admission MCAdmission InterruptedUnload.cfg"
  "imc MCIMCPublication IMCPublication.cfg"
  "imc MCIMCPublication IMCPublicationLive.cfg"
  "imc RenderIdentity RenderIdentity.cfg"
  "imc DraftSave DraftSave.cfg"
  "imc SlotOnly SlotOnly.cfg"
  "imc SlotOnly SlotOnlyKeep.cfg"
  "imc SlotOnly SlotOnlyResume.cfg"
  "imc SlotOnly SlotOnlyFull.cfg"
  "imcsystem MCIMCSystemPool IMCSystemPool.cfg"
  "imcsystem MCIMCSystemPool IMCSystemPoolLive.cfg"
  "imcsystem SystemSeed SystemSeed.cfg"
  "batch MCBatchEngine BatchEngine.cfg"
  "batch MCBatchEngine BatchEngineReject.cfg"
  "batch MCBatchEngine BatchEngineLive.cfg"
  "batch MCBatchEngine BatchEngineLiveQueue.cfg"
  "batch MCBatchEngine BatchEngineEmpty.cfg"
  "batch MCToolBatch ToolBatch.cfg"
  "batchseq MCBatchSeq BatchSeq.cfg"
  "batchseq MCBatchSeq BatchSeqLive.cfg"
  "batchseq MCBatchSeq BatchSeqActive.cfg"
  "batchseq MCBatchSeq DecisionActive.cfg"
  "batchseq DeadEngine DeadEngineBase.cfg"
  "batchseq DeadEngine DeadEngine.cfg"
  "batchseq DeadEngine DeadEngineLive.cfg"
  "bucky MCBucky Bucky.cfg"
  "bucky MCBucky BuckyLive.cfg"
  "bucky MCBucky BuckyLiveDrain.cfg"
  "bucky MCBuckyStream BuckyStream.cfg"
  "bucky MCBuckyStream BuckyStreamLive.cfg"
  "bucky ResetPCM ResetPCM.cfg"
  "bucky DecodeWindow DecodeWindow.cfg"
  "bucky DecodeWindow DecodeWindowBurst.cfg"
  "malina MCMalina Malina.cfg"
  "malina MCMalina MalinaLive.cfg"
  "malina CachedMalina CachedMalina.cfg"
  "malina CachedMalina CachedMalinaLive.cfg"
  "malina CallbackGate CallbackGate.cfg"
  "speech MCSpeech Speech.cfg"
  "speech MCSpeech SpeechLive.cfg"
  "speech SpeechOutput SpeechOutput.cfg"
  "speech DeadSpeech DeadSpeech.cfg"
  "speech DeadSpeech DeadSpeechLive.cfg"
  "media MCMediaPrepare MediaPrepare.cfg"
  "media MCMediaPrepare MediaPrepareLive.cfg"
  "media MediaTransfer MediaTransfer.cfg"
  "media MediaTransfer MediaTransferPrep.cfg"
  "lifecycle MCLifecycle Lifecycle.cfg"
  "lifecycle MCLifecycle LifecycleLive.cfg"
)

# Historical model traces include intentional limits and unconfirmed bugs.
KNOWN=(
  "pool MCPoolEngine PoolEngineKnown.cfg"
  "imc SlotOnly SlotOnlyKnown.cfg"
  "imcsystem MCIMCSystemPool IMCSystemPoolKnown.cfg"
  "batch MCBatchEngine BatchEngineKnown.cfg"
  "batchseq MCBatchSeq BatchSeqKnown.cfg"
  "bucky MCBucky BuckyKnown.cfg"
  "bucky MCBuckyStream BuckyStreamKnown.cfg"
  "malina MCMalina MalinaKnown.cfg"
  "lifecycle MCLifecycle LifecycleKnown.cfg"
)

# TLC exit codes for "a rule was violated": 12 safety, 13 liveness.
want_violation=0
if [[ "${1:-}" == "--known" ]]; then
  want_violation=1
  RUNS=("${KNOWN[@]}")
  shift
fi

root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$root/java.sh"
tools_dir="${TLA_TOOLS_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/kronk_tla/${TLA_VERSION}}"
jar="${tools_dir}/tla2tools.jar"
filter="${1:-}"

sha256() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | cut -d' ' -f1
  else
    shasum -a 256 "$1" | cut -d' ' -f1
  fi
}

if ! command -v java >/dev/null 2>&1; then
  echo "tla: java not found; install a JDK (11 or later)" >&2
  exit 1
fi

if [[ ! -f "${jar}" ]] || [[ "$(sha256 "${jar}")" != "${TLA_SHA256}" ]]; then
  mkdir -p "${tools_dir}"
  echo "tla: downloading tla2tools.jar ${TLA_VERSION}"
  curl -fsSL --retry 3 --retry-connrefused -o "${jar}.tmp" "${TLA_URL}"
  if [[ "$(sha256 "${jar}.tmp")" != "${TLA_SHA256}" ]]; then
    rm -f "${jar}.tmp"
    echo "tla: checksum mismatch for ${TLA_URL}" >&2
    exit 1
  fi
  mv "${jar}.tmp" "${jar}"
fi

if [[ $filter == --install ]]; then
  java -version
  echo "tla: verified tla2tools.jar $TLA_VERSION"
  exit 0
fi

# TLC writes its state files here, never into the repository. For the same
# reason -noGenerateSpecTE stops it writing a trace spec next to a module
# when a rule fails; the trace is still printed.
work="$(mktemp -d)"
trap 'rm -r "${work}"' EXIT

# Known configs have one rule per line after INVARIANTS or PROPERTIES.
# Preserve the constants, symmetry and deadlock settings in each copy.
split_known() {
  awk -v prefix="${work}/$2" '
    { sub(/\\\*.*/, "") }
    !NF { next }
    $1 == "INVARIANTS" || $1 == "PROPERTIES" { kind = $1; if (NF != 1) exit 1; next }
    $1 == "CHECK_DEADLOCK" { kind = "" }
    !kind { base = base $0 "\n"; next }
    NF != 1 || $1 !~ /^[A-Za-z_][A-Za-z_0-9]*$/ || seen[$1]++ { exit 1 }
    { name[++n] = $1; section[n] = kind }
    END {
      if (!n) exit 1
      for (i = 1; i <= n; i++) {
        print base section[i], name[i] > (prefix "." name[i] ".cfg")
        print name[i]
      }
    }
  ' "$1"
}

check() {
  local config=$1 rule=${2:-} code=0 label="${dir}/${cfg}${2:+: $2}"
  echo "::group::tla: ${label}"
  (cd "${root}/${dir}" &&
    java -XX:+UseParallelGC -cp "${jar}" tlc2.TLC \
      -workers auto -noGenerateSpecTE -metadir "${work}/states-${cfg}-${rule}" \
      -config "${config}" "${module}") 2>&1 | tee "${work}/result" || code=$?
  echo "::endgroup::"

  if [[ -z $rule && $code == 0 ]]; then
    echo "tla: PASS ${label}"
  elif [[ -n $rule && ( $code == 12 || $code == 13 ) ]] &&
       grep -Eq "^Error: (Invariant|Action property|Temporal property) ${rule} (is|was) violated\." "${work}/result"; then
    echo "tla: STILL BROKEN ${label}"
  else
    echo "tla: FAIL ${label}: TLC exit code ${code}"
    failed=1
  fi
}

failed=0
ran=0
for run in "${RUNS[@]}"; do
  read -r dir module cfg <<<"${run}"
  if [[ -n "${filter}" && "${dir}" != "${filter}" && "${cfg}" != "${filter}"* ]]; then
    continue
  fi
  ran=$((ran + 1))

  if ! (cd "${root}/${dir}" && java -cp "${jar}" tla2sany.SANY "${module}.tla"); then
    echo "tla: FAIL ${dir}/${cfg}: SANY failed"
    failed=1
  elif [[ $want_violation == 0 ]]; then
    check "$cfg"
  elif split_known "${root}/${dir}/${cfg}" "$cfg" > "${work}/rules"; then
    while read -r rule; do
      check "${work}/${cfg}.${rule}.cfg" "$rule" </dev/null
    done < "${work}/rules"
  else
    echo "tla: FAIL ${dir}/${cfg}: expected one known rule per line"
    failed=1
  fi
done

if [[ "${ran}" -eq 0 ]]; then
  echo "tla: no run matches '${filter}'" >&2
  exit 1
fi

exit "${failed}"
