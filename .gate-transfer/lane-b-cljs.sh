#!/usr/bin/env bash
# Lane (b): the CLJS suite (shadow-cljs :ci build on node), the ABI build
# (cljs.main :advanced + reference check) and the node lifetime/GC probe.
# The steps are cheap, so the smoke runs the whole lane.
# Usage: [SMOKE=1] lane-b-cljs.sh <sha>
source "$(dirname "$0")/lib.sh"
lane_init b-cljs "${1:-}"
cd "$WT"
plain_step npm-ci 900 npm ci --no-audit --no-fund
# shadow-cljs starts its own JVM from PATH with no -Xmx: cap it (and declare it to slot.sh)
JAVA_TOOL_OPTIONS=-Xmx2g step cljs-tests 2400 bin/run-cljstests
step abi         1800 bin/run-abi-cljs
step lifetime-gc 1800 bin/run-lifetime-gc
# the ABI build must be free of facade warnings (release checklist row 21)
if grep -q "no longer fn" "$RUN/abi.log"; then echo "abi: facade 'no longer fn' warnings" | tee -a "$RUN/summary.txt"; FAILED=1; fi
lane_done
