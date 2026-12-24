#!/usr/bin/env bash
# Report the specs whose Go code changed in Kronk since they were last
# reviewed.
#
#   ./drift.sh <kronk checkout> [ref]     # ref defaults to HEAD
#
# The models here are hand-written from Kronk's Go code and nothing else ties
# the two together. kronk.reviewed holds the Kronk commit every spec was last
# compared with, and kronk.paths lists the Go files each spec models. This
# script exits 1 and names the specs to look at when any of those files
# changed between that commit and ref.
#
# After reviewing a reported spec against the new code (and changing it where
# the code changed what it models), write the new commit to kronk.reviewed.
set -euo pipefail
# Reserve exit 1 for a completed comparison with drift. A failed command
# (including a missing input file) must still fail the workflow.
trap 'exit 2' ERR

root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
kronk="${1:?usage: drift.sh <kronk checkout> [ref]}"
ref="${2:-HEAD}"

base="$(tr -d '[:space:]' <"${root}/kronk.reviewed")"
head="$(git -C "${kronk}" rev-parse "${ref}")"

if [[ ! -s "${root}/kronk.paths" || ! -r "${root}/kronk.paths" ]]; then
  echo "drift: kronk.paths is missing, empty or unreadable" >&2
  exit 2
fi

if ! git -C "${kronk}" cat-file -e "${base}^{commit}" 2>/dev/null; then
  echo "drift: commit ${base} from kronk.reviewed is not in ${kronk}; fetch full history" >&2
  exit 2
fi

echo "drift: Kronk ${base:0:8} (reviewed) -> ${head:0:8}"
if [[ "${base}" == "${head}" ]]; then
  echo "drift: no new commits"
  exit 0
fi

drifted=0
last=""
while read -r spec path; do
  [[ -z "${spec}" || "${spec}" == \#* ]] && continue
  changed="$(git -C "${kronk}" diff --name-only "${base}" "${head}" -- "${path}" ':(exclude)*_test.go')"
  [[ -z "${changed}" ]] && continue
  if [[ "${spec}" != "${last}" ]]; then
    echo "drift: ${spec} models code that changed:"
    last="${spec}"
    drifted=1
  fi
  while read -r file; do
    echo "  ${file}"
  done <<<"${changed}"
done <"${root}/kronk.paths"

if [[ "${drifted}" -eq 0 ]]; then
  echo "drift: no modelled file changed; kronk.reviewed can move to ${head}"
  exit 0
fi

echo "drift: review the specs above against Kronk ${head:0:8}, then write that commit to kronk.reviewed"
exit 1
