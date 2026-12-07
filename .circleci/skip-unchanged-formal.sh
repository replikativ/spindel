#!/usr/bin/env bash
# Lets the formal jobs end early (as a success) when their checks cannot change their outcome:
# on a branch other than engine-v2 or main, when formal/ and .circleci/ are unchanged since the
# branch's merge base with engine-v2. Every push to engine-v2 or main runs them in full.
#
# Why that is sound: `clojure -M:test` in formal/ reads nothing outside formal/. Its classpath
# is formal/{src,proof,test} plus the dependencies formal/deps.edn pins, and the tests read
# files only from formal/ or that classpath (spindel.proof-layout-test checks that src/ and
# the oracle reach no proof). So formal/ and the CI definition that runs it determine the
# outcome. The oracle loads the engine (../src) and is never skipped.
#
#   decide  (prepare job): fetches engine-v2 and writes the marker when the checks may be
#           skipped. Git runs only here: the checkout is a partial clone, and reading its
#           history may fetch objects, which needs the checkout's credentials.
#   apply   (each formal job): halts the job when the marker is there.
#
# Without the marker (a fetch or merge-base failure, a trunk push) the formal checks run.
set -uo pipefail

marker=.formal-unchanged

case "${1:-}" in
  decide)
    rm -f "$marker"
    case "${CIRCLE_BRANCH:-}" in
      engine-v2 | main | "") echo "Branch ${CIRCLE_BRANCH:-?}: the formal checks run."; exit 0 ;;
    esac
    [[ -n "${CIRCLE_TAG:-}" ]] && { echo "Tag build: the formal checks run."; exit 0; }
    export GIT_TERMINAL_PROMPT=0 GIT_SSH_COMMAND="ssh -o BatchMode=yes"
    if ! timeout 5m git fetch -q --no-tags origin +refs/heads/engine-v2:refs/remotes/origin/engine-v2; then
      echo "engine-v2 not fetched: the formal checks run."
      exit 0
    fi
    if ! base=$(timeout 5m git merge-base HEAD refs/remotes/origin/engine-v2); then
      echo "No merge base with engine-v2: the formal checks run."
      exit 0
    fi
    if timeout 5m git diff --quiet "$base" HEAD -- formal .circleci; then
      echo "formal/ and .circleci/ are unchanged since ${base} (merge base with engine-v2)." | tee "$marker"
    else
      echo "Changed since ${base} (merge base with engine-v2), the formal checks run:"
      timeout 5m git diff --stat "$base" HEAD -- formal .circleci | tail -n 20
    fi
    ;;
  apply)
    if [[ -f "$marker" ]]; then
      cat "$marker"
      echo "Skipping."
      circleci-agent step halt
    else
      echo "The formal checks run."
    fi
    ;;
  *)
    echo "usage: $0 decide|apply" >&2
    exit 2
    ;;
esac
