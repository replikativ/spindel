#!/usr/bin/env bash
# Lane (a): the JVM suite (`-M:test`, which excludes :gap and :taint), the
# :taint control in a JVM of its own, and the suite again in rule-r mode
# (as CI's unittest and unittest-rule-r jobs). Heap 1 GB as on CI (medium).
# Usage: [SMOKE=1] lane-a-jvm.sh <sha>
source "$(dirname "$0")/lib.sh"
lane_init a-jvm "${1:-}"
cd "$WT"
TAINT_NS=org.replikativ.spindel.tests.sched-explore-test
if [ "$MODE" = smoke ]; then
  ONE=(-n org.replikativ.spindel.tests.router-cljc-test)
  step test        900  clojure -J-Xmx1g -M:test "${ONE[@]}"
  step taint       900  clojure -J-Xmx1g -X:test :nses "[$TAINT_NS]" :includes '[:taint]'
  step test-rule-r 900  clojure -J-Xmx1g -J-Dspindel.verify.rule-r=true -M:test "${ONE[@]}"
else
  step test        5400 clojure -J-Xmx1g -M:test
  step taint       900  clojure -J-Xmx1g -X:test :nses "[$TAINT_NS]" :includes '[:taint]'
  step test-rule-r 5400 clojure -J-Xmx1g -J-Dspindel.verify.rule-r=true -M:test
fi
lane_done
