(ns spindel.v2.inv.i15-test
  (:require [ansatz.core :as a]
            [clojure.test :refer [deftest is]]
            [clojure.edn :as edn]
            [spindel.v2.engine :as engine]
            [spindel.v2.engine-test :as t]
            [spindel.v2.inv.i15 :as i15]
            [spindel.v2.oracle.i15-model :as replay]
            [spindel.v2.inv.i15-witness :as witness]
            [spindel.v2.step :as st]
            [spindel.v2.state :as s]))

(deftest kernel
  (doseq [n '[i15-empty i15-track-version i15-react-keeps-result i15-demote-keeps-result i15-stale-completion i15-refusal-keeps-evidence i15-dirty-cache-fails i15-dirty-epoch i15-empty-cache-validates i15-dirty-demotion-refutes i15-dirty-demotion-invalid i15-invalid-demotion-no-cache i15-unread-edge i15-stale-delivered-edge i15-live-dep-seen i15-stale-single-read]]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str n)))))))

(defn step [{:keys [world ghost]} item]
  (let [out (engine/world-step world item)
        g (i15/i15-track-step ghost world item out)]
    (is (:accepted out) (pr-str item))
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

(def redemotion-program
  (mapv :item (edn/read-string (slurp "../.internal/i15/redemotion.edn"))))

(deftest dirty-redemotion
  (let [states (reductions step init redemotion-program)
        [dirty demanded] (take-last 2 states)
        row #(s/comp-find (:world %) 4)]
    (is (every? coherent? states))
    (is (= [true 1 2] ((juxt :idle :done-epoch :epoch) (row dirty))))
    (is (= [0] (mapv :debtor (:validity (row dirty)))))
    (is (false? (engine/valid-idle (:world dirty) (row dirty))))
    (is (false? (st/comp-live (row demanded))))))

(def await-any-program
  [(t/create-source-top t/root s/sk-signal 31 3)
   (t/create-source-top t/root s/sk-signal 41 4)
   (t/create-comp-top t/root 5 1 1)
   (t/observe 5 1 6) (t/start 5 7) (t/schedule 7)
   (t/await* 7 [3 4] s/am-any 1 9 []) (t/complete 7 s/res-ok 31)])

(deftest unfilled-loser-and-stale-delivered-edge
  (let [states (reductions step init await-any-program)
        {:keys [world before]} (last states)
        deps (filter #(= s/ek-dep (:kind %)) (:edges world))
        winner {:debtor 3 :version 0 :epoch 1 :value 31}
        body {5 {:creditor 5 :epoch 1 :result [:ok 31] :reads [winner]}}]
    (is (every? coherent? states))
    (is (= [winner] (mapv #(into {} %) (:reads (first (:results (:ghost (last states))))))))
    (is (st/comp-live (s/comp-find world 5)))
    (is (= #{[3 true] [4 false]} (set (map (juxt :debtor :has-seen) deps))))
    (is (replay/coherent? before world body))
    (is (false? (replay/coherent? before
                  (update world :sources (fn [xs] (mapv #(if (= 3 (:id %)) (assoc % :version 1) %) xs)))
                  body)))))

(def skipped-read-program
  (into await-any-program [(t/write 3 31) (t/dispatch-comp 5 12)
                           (t/schedule 12) (t/complete 12 s/res-ok 31)]))

(deftest restart-releases-a-skipped-delivered-read
  (let [states (reductions step init skipped-read-program)
        {:keys [world ghost]} (last states)
        c (s/comp-find world 5)
        e (s/edge-find world 10)]
    (is (every? coherent? states))
    (is (st/comp-live c))
    (is (nil? e))
    (is (= 1 (st/deb-version world 3)))
    (is (empty? (:reads (first (:results ghost)))))))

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

(deftest model-replay-uses-body-evidence
  (let [{:keys [world before]} (reduce step init (conj read-program (t/complete 6 s/res-ok 5)))
        evidence {4 {:creditor 4 :epoch 1 :result [:ok 5]
                     :reads [{:debtor 3 :version 0 :epoch 1 :value 5}]}}]
    (is (replay/coherent? before world evidence))
    (is (false? (replay/coherent? before world (assoc-in evidence [4 :reads 0 :version] 1))))))

(deftest revisited-await-member-that-loses-is-undelivered
  (let [program (into (pop skipped-read-program)
                      [(t/await* 12 [4 3] s/am-any 1 14 [])
                       (t/complete 12 s/res-ok 41)])
        states (reductions step init program)
        {:keys [world ghost] :as post} (last states)
        loser (s/edge-find world 10)]
    (is (every? coherent? (butlast states)))
    (is (= [[4 0 41]] (mapv (juxt :debtor :version :value) (:reads (first (:results ghost))))))
    (is (= [3 false 0] ((juxt :debtor :has-seen :seen) loser)))
    (is (= 1 (st/deb-version world 3)))
    (is (coherent? post))))

(def final-debtor-program
  [(t/create-source-top t/root s/sk-deferred 0 3) (t/deliver 3 42)
   (t/create-comp-top t/root 4 1 1) (t/observe 4 1 5)
   (t/start 4 6) (t/schedule 6)
   (t/await* 6 [3] s/am-one 1 8 []) (t/complete 6 s/res-ok 42)])

(deftest final-delivery-is-a-read-without-a-surviving-edge
  (let [states (reductions step init final-debtor-program)
        {:keys [world ghost] :as post} (last states)]
    (is (every? coherent? (butlast states)))
    (is (= [3] (mapv :debtor (:reads (first (:results ghost))))))
    (is (empty? (filter #(= s/ek-dep (:kind %)) (:edges world))))
    (is (false? (coherent? post)))))
