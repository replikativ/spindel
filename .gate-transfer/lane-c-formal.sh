#!/usr/bin/env bash
# Lane (c): `cd formal && clojure -M:test` with the ansatz proof cache fully off
# (#460: the release gate checks every proof from its tactics once, in one JVM).
# ansatz.proof-cache/*dir* = (not-empty (or (System/getProperty "ansatz.proof-cache")
#                                           (System/getenv "ANSATZ_PROOF_CACHE"))):
# the environment variable is unset and the property is set empty, so neither
# an inherited variable nor anything else turns the cache on.
# Usage: [SMOKE=1] lane-c-formal.sh <sha>
source "$(dirname "$0")/lib.sh"
lane_init c-formal "${1:-}"
cd "$WT/formal"
NOCACHE=(env -u ANSATZ_PROOF_CACHE clojure -J-Xmx1g -J-Dansatz.proof-cache=)
if [ "$MODE" = smoke ]; then
  step formal-test 1800 "${NOCACHE[@]}" -M:test -n spindel.completion.quiet-world-test
else
  step formal-test 5400 "${NOCACHE[@]}" -M:test
fi
lane_done
