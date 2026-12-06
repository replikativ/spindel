(ns spindel.inv.i8-test
  "Loading spindel.inv.i8 kernel-checks literal I8 (closed scopes) through the step (`step-lit-i8-total`,
  bundle chain-to-i8-closed = chain-to-i1-runs && i8-closed []). The bundle, literal I8 and the guard's tripwire `cur-open-ok` (an alive
  normal task run's current scope is open: the `cur-closed` refusal never fires, obligation P10) run on
  the random drivers of engine-test and on every commit of the oracle samples 7-13."
  (:require [clojure.test :refer [deftest is]]
            [ansatz.core :as a]
            [spindel.state :as s]
            [spindel.proof.state]
            [spindel.engine :as en]
            [spindel.proof.engine]
            [spindel.inv :as inv]
            [spindel.proof.inv]
            [spindel.inv.i8 :as i8]
            [spindel.proof.inv.i8]
            [spindel.oracle :as o]
            [spindel.engine-test :as et]
            [spindel.inv-test :as it]
            [spindel.proof.all]))

(def theorems
  '[i8-closed-close-local i8-closed-keys-ok-close i8-closed-cancel-run-local-x i8-closed-t13-retire-with-subtree-x i8-closed-job i8-closed-cascade i8-closed-cascade-done
    i8-closed-run-cascade-acts-parked step-i8-closed i8-closed-empty chain-to-i8-closed-empty step-chain-to-i8-closed step-lit-i8-total])

(deftest theorems-kernel-checked
  (doseq [t theorems]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str t)))) (str t))))

(defn- checks [w tag]
  (is (true? (i8/i8-closed [] w)) (str "i8-closed " tag))
  (is (true? (inv/lit-i8-runs w)) (str "lit-i8-runs " tag))
  (is (true? (inv/lit-i8-sources w)) (str "lit-i8-sources " tag))
  (is (true? (i8/cur-open-ok w)) (str "cur-open-ok " tag)))

(defn drive [seed runs steps d0?]
  (let [rng (java.util.Random. seed)]
    (dotimes [run runs]
      (loop [i 0 w (et/prefix-world)]
        (when (< i steps)
          (let [item (loop [k 0]
                       (let [x (et/random-item rng w)]
                         (if (or (not d0?) (it/d0-ok? w x) (> k 50)) x (recur (inc k)))))
                w2 (:world (en/world-step w item))]
            (checks w2 (str "seed " seed " run " run " step " i " " (pr-str item)))
            (recur (inc i) w2)))))))

(deftest bundle-random
  (is (true? (i8/chain-to-i8-closed (et/prefix-world))))
  (drive 20261181 15 50 false)
  (drive 20261182 15 50 true))

;; the oracle samples in the table format (7-12, explicit items): every commit's world
(deftest bundle-oracle
  (doseq [n [7 8 9 10 11 12 13]]
    (let [log (o/read-log (str "test/spindel/oracle/log-sample-" n ".edn"))]
      (reduce (fn [w [i c]]
                (let [w2 (:world (en/world-step w (:item (o/adapt :table {:post (:proj c) :w w} (:item c)))))]
                  (checks w2 (str "sample " n " commit " i))
                  w2))
              s/empty-world (map-indexed vector log)))))
