#!/usr/bin/env bash
# Lets the formal jobs end early (as a success) when their checks cannot change their outcome:
# on a branch other than main, when nothing that decides formal/'s checked-out
# bytes or how CI runs it changed since the branch's merge base with main: formal/,
# .circleci/, and the checkout inputs (.gitattributes at any level, which can change the bytes
# a checkout writes, and .lfsconfig). Every push to main runs them in full.
#
# Why that is sound: `clojure -M:test` in formal/ reads nothing outside formal/. Its classpath
# is formal/{src,proof,test} plus the dependencies formal/deps.edn pins, and the tests read
# files only from formal/ or that classpath (spindel.proof-layout-test checks that src/ and
# the oracle reach no proof). So formal/ and the CI definition that runs it determine the
# outcome. The oracle loads the engine (../src) and is never skipped.
#
#   decide  (prepare job): fetches main and writes the marker when the checks may be
#           skipped. Git runs only here: the checkout is a partial clone, and reading its
#           history may fetch objects, which needs the checkout's credentials.
#   apply   (each formal job): halts the job when the marker is there.
#
# Without the marker (a trunk push, or any Git failure) the formal checks run. `decide` always
# exits 0: a Git failure means the checks run, never a failed prepare job.
set -u

paths=(formal .circleci ':(glob)**/.gitattributes' ':(glob)**/.lfsconfig')

marker=.formal-unchanged

case "${1:-}" in
  decide)
    rm -f "$marker"
    case "${CIRCLE_BRANCH:-}" in
      main | "") echo "Branch ${CIRCLE_BRANCH:-?}: the formal checks run."; exit 0 ;;
    esac
    [[ -n "${CIRCLE_TAG:-}" ]] && { echo "Tag build: the formal checks run."; exit 0; }
    export GIT_TERMINAL_PROMPT=0 GIT_SSH_COMMAND="ssh -o BatchMode=yes"
    if ! timeout 5m git fetch -q --no-tags origin +refs/heads/main:refs/remotes/origin/main; then
      echo "main not fetched: the formal checks run."
      exit 0
    fi
    if ! base=$(timeout 5m git merge-base HEAD refs/remotes/origin/main); then
      echo "No merge base with main: the formal checks run."
      exit 0
    fi
    if timeout 5m git diff --quiet "$base" HEAD -- "${paths[@]}"; then
      echo "formal/, .circleci/ and the checkout inputs are unchanged since ${base} (merge base with main)." > "$marker" &&
        cat "$marker"
    else
      echo "Changed since ${base} (merge base with main), or not comparable: the formal checks run."
      # diagnostic only
      timeout 5m git diff --stat "$base" HEAD -- "${paths[@]}" 2>&1 | tail -n 20 || true
    fi
    exit 0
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
