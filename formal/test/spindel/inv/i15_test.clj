(ns spindel.inv.i15-test
  (:require [ansatz.core :as a]
            [clojure.test :refer [deftest is]]
            [clojure.edn :as edn]
            [spindel.engine :as engine]
            [spindel.proof.engine]
            [spindel.engine-test :as t]
            [spindel.inv.i15 :as i15]
            [spindel.proof.inv.i15]
            [spindel.oracle.i15-model :as replay]
            [spindel.inv.i15-witness :as witness]
            [spindel.proof.inv.i15-witness]
            [spindel.step :as st]
            [spindel.proof.step]
            [spindel.state :as s]
            [spindel.proof.state]))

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
  (let [states (reductions step init (concat read-program [(t/write 3 5) (t/complete 6 s/res-ok 5 false)]))]
    (is (every? coherent? states))
    (is (empty? (:results (:ghost (last states)))))
    (is (= 1 (:version (s/source-find (:world (last states)) 3))))))

(def redemotion-program
  (mapv :item (edn/read-string (slurp "test/spindel/inv/fixtures/i15-redemotion.edn"))))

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
   (t/await* 7 [3 4] s/am-any 1 9 []) (t/complete 7 s/res-ok 31 false)])

(deftest unfilled-loser-and-stale-delivered-edge
  (let [states (reductions step init await-any-program)
        {:keys [world before]} (last states)
        deps (filter #(= s/ek-dep (:kind %)) (:edges world))
        winner {:debtor 3 :version 0 :epoch 1 :value 31}
        body {5 {:creditor 5 :epoch 1 :result [:ok 31] :reads [winner]}}]
    (is (every? coherent? states))
    (is (= [(assoc winner :immutable false :tag s/res-ok)] (mapv #(into {} %) (:reads (first (:results (:ghost (last states))))))))
    (is (st/comp-live (s/comp-find world 5)))
    (is (= #{[3 true] [4 false]} (set (map (juxt :debtor :has-seen) deps))))
    (is (replay/coherent? before world body))
    (is (false? (replay/coherent? before
                  (update world :sources (fn [xs] (mapv #(if (= 3 (:id %)) (assoc % :version 1) %) xs)))
                  body)))))

(def skipped-read-program
  (into await-any-program [(t/write 3 31) (t/dispatch-comp 5 12)
                           (t/schedule 12) (t/complete 12 s/res-ok 31 false)]))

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
                  (t/track 7 3 10 9) (t/track 7 4 11 10) (t/complete 7 s/res-ok 50 false)
                  (t/write 4 31) (t/write 4 32) (t/dispatch-comp 5 11)
                  (t/schedule 11) (t/complete 11 s/res-ok 52 false)])
        result (first (:results (:ghost (last states))))]
    (is (every? coherent? states))
    (is (= [[4 2 32] [3 0 20]] (mapv (juxt :debtor :version :value) (:reads result))))
    (is (< (:epoch (second (:reads result))) (:epoch result)))))

(deftest model-replay-uses-body-evidence
  (let [{:keys [world before]} (reduce step init (conj read-program (t/complete 6 s/res-ok 5 false)))
        evidence {4 {:creditor 4 :epoch 1 :result [:ok 5]
                     :reads [{:debtor 3 :version 0 :epoch 1 :value 5}]}}]
    (is (replay/coherent? before world evidence))
    (is (false? (replay/coherent? before world (assoc-in evidence [4 :reads 0 :version] 1))))))

(def rewired-loser-program
  (into (pop skipped-read-program)
        [(t/await* 12 [4 3] s/am-any 1 14 []) (t/complete 12 s/res-ok 41 false)]))

(deftest revisited-await-member-that-loses-is-undelivered
  (let [states (reductions step init rewired-loser-program)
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
   (t/await* 6 [3] s/am-one 1 8 []) (t/complete 6 s/res-ok 42 false)])

(deftest final-delivery-is-a-read-without-a-surviving-edge
  (let [states (reductions step init final-debtor-program)
        {:keys [world ghost] :as post} (last states)]
    (is (every? coherent? (butlast states)))
    (is (= [3] (mapv :debtor (:reads (first (:results ghost))))))
    (is (empty? (filter #(= s/ek-dep (:kind %)) (:edges world))))
    (is (coherent? post))))

(def collected-final-program
  (into (pop final-debtor-program) [(t/handle-drop 3) (peek final-debtor-program)]))

(deftest collection-preserves-the-final-delivery
  (let [states (reductions step init collected-final-program)
        {:keys [world ghost]} (last states)]
    (is (every? coherent? states))
    (is (nil? (s/source-find world 3)))
    (is (= [[3 1 1 s/res-ok 42 true]]
           (mapv (juxt :debtor :version :epoch :tag :value :immutable)
                 (:reads (first (:results ghost))))))))

(def parked-final-program
  [(t/create-source-top t/root s/sk-deferred 0 3)
   (t/create-comp-top t/root 4 1 1) (t/observe 4 1 5) (t/start 4 6)
   (t/schedule 6) (t/await* 6 [3] s/am-one 1 8 []) (t/deliver 3 42)
   (t/handle-drop 3) (t/schedule 6) (t/complete 6 s/res-ok 42 false)])

(deftest parked-final-delivery-keeps-its-payload
  (let [states (reductions step init parked-final-program)
        {:keys [world ghost]} (last states)]
    (is (every? coherent? states))
    (is (nil? (s/source-find world 3)))
    (is (= [[3 1 s/res-ok 42 true]] (mapv (juxt :debtor :version :tag :value :immutable)
                                            (:reads (first (:results ghost))))))))

;; C parks on D. D's T12 settle delivers its version 1 to C and removes
;; the activation. Both that delivery and C's later publication need evidence.
(def parked-settle-program
  [(t/create-comp-top t/root 3 1 1) (t/create-comp-top t/root 4 2 2)
   (t/observe 4 1 5) (t/start 4 6) (t/schedule 6)
   (t/await* 6 [3] s/am-one 9 8 []) (t/start 3 10) (t/schedule 10)
   (t/complete 10 s/res-ok 7 false) (t/schedule 6) (t/complete 6 s/res-ok 8 false)])

(deftest nested-settle-delivery-is-part-of-the-run-tape
  (let [states (reductions step init parked-settle-program)
        {:keys [world ghost] :as post} (last states)]
    (is (every? coherent? (butlast states)))
    (is (= [true 1] ((juxt :has-seen :seen) (s/edge-find world 9))))
    (is (= [[3 1 7 false]] (mapv (juxt :debtor :version :value :immutable)
                                 (:reads (first (:results ghost))))))
    (is (coherent? post))))

(deftest parked-task-error-retains-the-tag-after-collection
  (let [items [(t/spawn-top t/root 1 3) (t/create-comp-top t/root 6 2 2)
               (t/observe 6 1 7) (t/start 6 8) (t/schedule 8)
               (t/await* 8 [3] s/am-one 1 10 []) (t/schedule 4)
               (t/complete 4 s/res-err 29 false) (t/handle-drop 3) (t/schedule 8)
               (t/complete 8 s/res-err 29 false)]
        states (reductions step init items)
        {:keys [world ghost]} (last states)]
    (is (every? coherent? states))
    (is (nil? (s/task-find world 3)))
    (is (= [[3 1 s/res-err 29 true]] (mapv (juxt :debtor :version :tag :value :immutable)
                                             (:reads (first (:results ghost))))))))


(def track-completion-program (conj read-program (t/complete 6 s/res-ok 5 false)))
