#!/usr/bin/env bash
# Ends the current job early (as a success) when its formal checks cannot change their outcome:
# on a branch other than engine-v2 or main, when formal/ and .circleci/ are unchanged since the
# branch's merge base with engine-v2. Every push to engine-v2 or main runs them in full.
#
# Why that is sound: `clojure -M:test` in formal/ reads nothing outside formal/. Its classpath
# is formal/{src,proof,test} plus the dependencies formal/deps.edn pins, and the tests read
# files only from formal/ or that classpath (spindel.proof-layout-test checks that src/ and
# the oracle reach no proof). So formal/ and the CI definition that runs it determine the
# outcome. The oracle loads the engine (../src) and is never skipped.
#
# When the reference cannot be fetched or the merge base is unknown, the job runs.
set -uo pipefail

case "${CIRCLE_BRANCH:-}" in
  engine-v2 | main | "") exit 0 ;;
esac
[[ -n "${CIRCLE_TAG:-}" ]] && exit 0

if ! git fetch -q --no-tags https://github.com/replikativ/spindel.git engine-v2; then
  echo "engine-v2 not fetched; running the formal checks."
  exit 0
fi
if ! base=$(git merge-base HEAD FETCH_HEAD); then
  echo "No merge base with engine-v2; running the formal checks."
  exit 0
fi
if git diff --quiet "$base" HEAD -- formal .circleci; then
  echo "formal/ and .circleci/ are unchanged since ${base} (merge base with engine-v2): skipping."
  circleci-agent step halt
else
  echo "Changed since ${base} (merge base with engine-v2):"
  git diff --stat "$base" HEAD -- formal .circleci | tail -n 20
fi
