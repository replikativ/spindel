#!/usr/bin/env bash
# Lane (e): the scheduling explorer at release depth and the host-boundary model.
#  - explorer: sched-explore-test with bound 2, 5000 PCT runs and a 40-minute
#    deadline per scenario, in a JVM of its own (the test ns docstring's release
#    setting). `-M:test` excludes :taint; lane (a) runs the taint control.
#  - host model: formal/host on design/host-protocol-model (an abstract model with
#    no spindel dependency, so pinned to its own commit, HOST_SHA, default 5155cb87:
#    8e97c409 plus the random-walk deftest). All deftests: the exhaustive BFS
#    checks including ^:slow `completion`, and ^:slow
#    `two-world-release-random-walks` (sc-two plus a release, budget 2, workers 2
#    and unbounded, seed 7) at 100,000 walks per configuration.
# Usage: [SMOKE=1] lane-e-explore.sh <sha> [host-sha]
source "$(dirname "$0")/lib.sh"
lane_init e-explore "${1:-}"
HOST_SHA=$(resolve_sha "$SPINDEL_REPO" "${2:-5155cb8700de29875f136c51a7948721dc9dc626}")
HWT=$GATE/wt/host-${HOST_SHA:0:8}
worktree "$SPINDEL_REPO" "$HOST_SHA" "$HWT"
echo "host_sha=$HOST_SHA" >> "$RUN/lane.info"
cd "$WT"
NS=org.replikativ.spindel.tests.sched-explore-test
if [ "$MODE" = smoke ]; then
  step explorer 1800 clojure -J-Xmx1g -J-Dspindel.sched.bound=1 -J-Dspindel.sched.pct=20 -J-Dspindel.sched.minutes=2 \
    -X:test :nses "[$NS]" :vars "[$NS/lanes-is-clean]"
else
  step explorer 14400 clojure -J-Xmx1g -J-Dspindel.sched.bound=2 -J-Dspindel.sched.pct=5000 -J-Dspindel.sched.minutes=40 \
    -M:test -n "$NS"
fi
# every scenario must print a clean line; at full depth every DFS must also be exhausted
n_sched=$(grep -c "^sched " "$RUN/explorer.log"); n_clean=$(grep -c "^sched .* clean$" "$RUN/explorer.log")
n_open=$(grep -c "^sched .*exhausted false" "$RUN/explorer.log")
echo "explorer scenarios $n_sched clean $n_clean dfs-not-exhausted $n_open" | tee -a "$RUN/summary.txt"
if [ "$MODE" = full ] && { [ "$n_sched" = 0 ] || [ "$n_sched" != "$n_clean" ] || [ "$n_open" != 0 ]; }; then FAILED=1; fi
cd "$HWT/formal/host"
if [ "$MODE" = smoke ]; then
  sel="[#'spindel.host.model-test/current-design-is-clean #'spindel.host.model-test/two-world-release-random-walks]"; walks=1000
else sel=nil; walks=100000; fi
step host-model 3600 clojure -J-Xmx2g -J-Dspindel.host.walk-runs=$walks -M -e "(require 'clojure.test 'spindel.host.model-test)" -e "
(let [sel $sel
      r (binding [clojure.test/*report-counters* (ref clojure.test/*initial-report-counters*)]
          (if sel
            (do (clojure.test/test-vars sel) @clojure.test/*report-counters*)
            (clojure.test/run-tests 'spindel.host.model-test)))]
  (prn :host-model r)
  (shutdown-agents)
  (System/exit (if (and (pos? (:test r 0)) (zero? (+ (:fail r 0) (:error r 0)))) 0 1)))"
lane_done
