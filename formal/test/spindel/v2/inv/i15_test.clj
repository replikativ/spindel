(ns spindel.v2.inv.i15-test
  (:require [ansatz.core :as a]
            [clojure.test :refer [deftest is testing]]
            [spindel.v2.engine :as engine]
            [spindel.v2.engine-test :as t]
            [spindel.v2.oracle :as oracle]
            [spindel.v2.inv.i15 :as i15]
            [spindel.v2.inv.i15-witness :as witness]
            [spindel.v2.step :as st]
            [spindel.v2.state :as s]
            [spindel.v2.top :as top]))

(deftest kernel
  (doseq [n '[i15-empty i15-track-version i15-react-keeps-result i15-demote-keeps-result i15-stale-completion i15-refusal-keeps-evidence i15-dirty-cache-fails i15-dirty-epoch i15-empty-cache-validates i15-dirty-demotion-refutes i15-stale-single-read]]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str n)))))))

(defn- step [{:keys [world ghost]} item]
  (let [out (engine/world-step world item)
        g (i15/i15-track-step ghost world item out)]
    (is (:accepted out) (pr-str item))
    (is (top/inv (:world out)) (pr-str item))
    {:world (:world out) :ghost g :before world}))

(def init {:world s/empty-world :before s/empty-world :ghost witness/i15-init})
(def read-program
  [(t/create-source-top t/root s/sk-signal 5 3) (t/create-comp-top t/root 4 1 1)
   (t/observe 4 1 5) (t/start 4 6) (t/schedule 6) (t/track 6 3 7 8)])
(defn- coherent? [{:keys [world before ghost]}] (i15/i15-after before world (:results ghost)))

(deftest stale-completion
  (let [states (reductions step init (concat read-program [(t/write 3 5) (t/complete 6 s/res-ok 5)]))]
    (is (every? coherent? states))
    (is (empty? (:results (:ghost (last states)))))
    (is (= 1 (:version (s/source-find (:world (last states)) 3))))))

(deftest dirty-redemotion-counterexample
  (let [states (reductions step init
                 (concat read-program [(t/complete 6 s/res-ok 5) (t/unobserve 5)
                                       (t/write 3 5) (t/observe 4 1 9)
                                       (t/unobserve 9) (t/observe 4 1 10)]))
        [dirty live] (take-last 2 states)
        row #(s/comp-find (:world %) 4)]
    (is (every? coherent? (drop-last 2 states)))
    (is (= [true 1 2 []] ((juxt :idle :done-epoch :epoch (comp vec :validity)) (row dirty))))
    (is (engine/valid-idle (:world dirty) (row dirty)))
    (is (false? (coherent? dirty)))
    (is (st/comp-live (row live)))
    (is (= 1 (:epoch (first (:results (:ghost live))))))
    (is (false? (coherent? live)))))

(deftest reentry-keeps-delivered-prefix
  (let [states (reductions step init
                 [(t/create-source-top t/root s/sk-signal 20 3)
                  (t/create-source-top t/root s/sk-signal 30 4)
                  (t/create-comp-top t/root 5 1 1) (t/observe 5 1 6)
                  (t/start 5 7) (t/schedule 7)
                  (t/track 7 3 10 9) (t/track 7 4 11 10) (t/complete 7 s/res-ok 50)
                  (t/write 4 31) (t/write 4 32) (t/dispatch-comp 5 11)
                  (t/schedule 11) (t/complete 11 s/res-ok 52)])
        result (first (:results (:ghost (last states))))]
    (is (every? coherent? states))
    (is (= [[4 2 32] [3 0 20]] (mapv (juxt :debtor :version :value) (:reads result))))
    (is (< (:epoch (second (:reads result))) (:epoch result)))))

(deftest replay-surfaces-equal-value-divergence
  (let [log (oracle/read-log "test/spindel/v2/oracle/i15-writes.edn")
        plain (:divergences (oracle/replay (mapv #(dissoc % :witnesses) log)))
        findings (filter :i15 (:divergences (oracle/replay log)))]
    (is (not-any? #(= 20 (:commit %)) plain) "ordinary projection agrees at the equal completion")
    (is (= [20 21 22] (mapv :commit findings)))
    (is (every? #(= :real (:class %)) findings))))
