#!/usr/bin/env bash
# Keep one GitHub issue per kind of report.
#
#   ./report.sh open  <label> <title> <body file>
#   ./report.sh close <label>
#
# Drift accumulates between reviews. Update it without posting a comment on
# every push. TLC failures still get a comment when the report changes.
#
# Needs the gh CLI with GH_TOKEN and GH_REPO set. RUN_URL, when set, is put
# in the comments.
set -euo pipefail

action="${1:?usage: report.sh open <label> <title> <body file> | report.sh close <label>}"
label="${2:?missing label}"
run="${RUN_URL:+ Run: ${RUN_URL}}"

number="$(gh issue list --state open --label "${label}" --limit 1 --json number --jq '.[0].number // empty')"

case "${action}" in
open)
  title="${3:?missing title}"
  body="${4:?missing body file}"
  if [[ -z "${number}" ]]; then
    gh label create "${label}" --force --color D93F0B \
      --description "Opened and closed by a workflow" >/dev/null
    gh issue create --title "${title}" --label "${label}" --body-file "${body}"
    exit 0
  fi
  current="$(gh issue view "${number}" --json body --jq .body | tr -d '\r')"
  if [[ "${current}" == "$(cat "${body}")" ]]; then
    echo "report: issue #${number} already says this"
    exit 0
  fi
  gh issue edit "${number}" --title "${title}" --body-file "${body}" >/dev/null
  if [[ "${label}" != kronk-drift ]]; then
    gh issue comment "${number}" --body "The check failed again and the report above changed.${run}"
  fi
  ;;
close)
  if [[ -z "${number}" ]]; then
    echo "report: no open issue to close"
    exit 0
  fi
  if [[ "${label}" == kronk-drift ]]; then
    gh issue close "${number}"
  else
    gh issue close "${number}" --comment "The check passes again.${run}"
  fi
  ;;
*)
  echo "report: unknown action ${action}" >&2
  exit 2
  ;;
esac
