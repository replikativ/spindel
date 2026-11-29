(ns spindel.v2.oracle.i15-replay-test
  (:require [clojure.test :refer [deftest is]]
            [spindel.v2.inv.i15-test :as trace]
            [spindel.v2.oracle :as oracle]
            [spindel.v2.top :as top]))

(deftest both-traces-satisfy-inv
  (doseq [program [trace/redemotion-program trace/await-any-program]
          {:keys [world]} (reductions trace/step trace/init program)]
    (is (top/inv world))))

(deftest replay-accepts-equal-completion-and-rejects-stale-version
  (let [log (oracle/read-log "test/spindel/v2/oracle/i15-writes.edn")
        stale (assoc-in log [20 :witnesses 4 :reads 0 :version] 2)
        findings #(filter :i15 (:divergences (oracle/replay %)))]
    (is (empty? (findings log)))
    (is (= [20] (mapv :commit (findings stale))))
    (is (= #{:reads :model-coherence}
           (set (map :reason (:i15 (first (findings stale)))))))))
