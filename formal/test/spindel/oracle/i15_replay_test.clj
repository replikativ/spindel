(ns spindel.oracle.i15-replay-test
  (:require [clojure.test :refer [deftest is]]
            [spindel.inv.i15-test :as trace]
            [spindel.oracle :as oracle]
            [spindel.top :as top]
            [spindel.proof.top]
            [spindel.proof.completion.drained]
            [spindel.proof.layer2.sys]
            [spindel.proof.owned]
            [spindel.proof.util]))

(deftest coherence-traces-satisfy-inv
  (doseq [program [trace/redemotion-program trace/await-any-program trace/skipped-read-program]
          {:keys [world]} (reductions trace/step trace/init program)]
    (is (top/inv world))))

(deftest replay-accepts-equal-completion-and-rejects-stale-version
  (let [log (oracle/read-log "test/spindel/oracle/i15-writes.edn")
        stale (assoc-in log [20 :witnesses 4 :reads 0 :version] 2)
        findings #(filter :i15 (:divergences (oracle/replay %)))]
    (is (empty? (findings log)))
    (is (= [20] (mapv :commit (findings stale))))
    (is (= #{:reads :model-coherence}
           (set (map :reason (:i15 (first (findings stale)))))))))

(deftest replay-distinguishes-unfilled-and-stale-deliveries
  (let [findings (fn [sample]
                   (->> (str "test/spindel/oracle/i15-" sample ".edn")
                        oracle/read-log oracle/replay :divergences (filter :i15)))]
    (is (empty? (findings "await-any")))
    (is (empty? (findings "restart-skips-read")))))

(deftest final-read-survives-collection
  (let [log (oracle/read-log "test/spindel/oracle/i15-final-read.edn")
        released (first (filter #(= :handle-drop (first (:item %))) log))
        read (first (:reads (first (vals (:witnesses released)))))]
    (is (true? (:immutable read)))
    (is (nil? (get-in released [:proj :sources (:debtor read)])))
    (is (empty? (:divergences (oracle/replay log :strict? true))))
    (let [[cid _] (first (:witnesses released))
          corrupted (update-in log [(.indexOf log released) :witnesses cid :reads 0] dissoc :immutable)]
      (is (seq (filter :i15 (:divergences (oracle/replay corrupted :strict? true))))
          "a missing debtor alone cannot establish that the read was final"))))

(deftest skipped-read-restored-at-the-second-completion-is-stale
  (let [log (oracle/read-log "test/spindel/oracle/i15-restart-skips-read.edn")
        [first-done second-done] (keep-indexed #(when (= :complete (first (:item %2))) %1) log)
        old-edge (get-in log [first-done :proj :edges 10])
        corrupted (assoc-in log [second-done :proj :edges 10] old-edge)
        reports (:divergences (oracle/replay corrupted :strict? true))]
    (is (= 0 (:seen old-edge)))
    (is (nil? (get-in log [second-done :proj :edges 10])))
    (is (empty? (:divergences (oracle/replay log :strict? true))))
    (is (some #(and (= second-done (:commit %))
                    (some (fn [issue] (= :current-version (:reason issue))) (:i15 %)))
              reports))))
