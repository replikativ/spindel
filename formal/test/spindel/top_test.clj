(ns spindel.top-test
  "The headline statements (spindel.top, spindel.layer2.top) are kernel constants, and the top
  invariant `inv` holds, evaluated, on the empty world and on every world of some engine sample
  replays (non-vacuity)."
  (:require [clojure.test :refer [deftest is testing]]
            [ansatz.core :as a]
            [spindel.state :as s]
            [spindel.proof.state]
            [spindel.top :as top]
            [spindel.proof.top]
            [spindel.layer2.top]
            [spindel.proof.layer2.top]
            [spindel.oracle :as o]
            [spindel.proof.inv.i15]
            [spindel.proof.inv.i15-witness]))

(def theorems '[inv-top-parts inv-chain inv-chain-to-marks-waiting inv-empty inv-step WorldReach reach-inv sysinv sysinv-mk SysReach sys-reach-inv])

(deftest headline-constants
  (doseq [t theorems]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str t)))) (str t))))

(deftest inv-on-replayed-worlds
  (is (true? (top/inv s/empty-world)))
  (doseq [n [4 5 13]]
    (let [ws (:worlds (o/replay (o/read-log (str "test/spindel/oracle/log-sample-" n ".edn")) :worlds? true))]
      (is (seq ws))
      (is (every? #(true? (top/inv %)) ws) (str "sample " n)))))
