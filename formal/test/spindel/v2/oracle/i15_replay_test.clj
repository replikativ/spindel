(ns spindel.v2.oracle.i15-replay-test
  (:require [clojure.test :refer [deftest is]]
            [spindel.v2.inv.i15-test :as trace]
            [spindel.v2.oracle :as oracle]
            [spindel.v2.top :as top]))

(deftest counterexample-satisfies-inv
  (doseq [{:keys [world]} (reductions trace/step trace/init trace/redemotion-program)]
    (is (top/inv world))))

(deftest replay-surfaces-equal-value-divergence
  (let [log (oracle/read-log "test/spindel/v2/oracle/i15-writes.edn")
        plain (:divergences (oracle/replay (mapv #(dissoc % :witnesses) log)))
        findings (filter :i15 (:divergences (oracle/replay log)))]
    (is (not-any? #(= 20 (:commit %)) plain) "ordinary projection agrees at the equal completion")
    (is (= [20 21 22] (mapv :commit findings)))
    (is (every? #(some (fn [issue] (= :model-coherence (:reason issue))) (:i15 %)) findings))
    (is (every? #(= :real (:class %)) findings))))
