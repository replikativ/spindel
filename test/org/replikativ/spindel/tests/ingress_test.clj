(ns org.replikativ.spindel.tests.ingress-test
  "Host ingress (H1-H4): concurrent host threads, bounded turns, handoff."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task track await take!]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(deftest concurrent-writers-converge
  (let [w (core/world)]
    (binding [core/*world* w]
      (let [xs (vec (repeatedly 4 #(core/signal 0)))
            total (spin (loop [i 0 acc 0]
                          (if (< i 4) (recur (inc i) (+ acc (iv/get-new (track (nth xs i))))) acc)))
            last-seen (atom nil)
            _ (core/observe! total (fn [v _] (reset! last-seen v)))
            threads (mapv (fn [i] (Thread. #(dotimes [n 2000] (core/write! (nth xs i) (inc n)))))
                          (range 4))]
        (run! #(.start ^Thread %) threads)
        (run! #(.join ^Thread %) threads)
        (is (= 8000 (core/value total 5000 ::timeout)))
        (Thread/sleep 50)
        (is (= 8000 @last-seen) "the observer saw the final state")))))

(deftest small-budget-hands-off
  (let [w (core/world {:budget 2})]
    (binding [core/*world* w]
      (let [x (core/signal 0)
            chain (reduce (fn [prev _] (spin (inc (await prev)))) (spin (iv/get-new (track x))) (range 30))
            seen (promise)
            _ (core/observe! chain (fn [v _] (when (= v 31) (deliver seen v))))]
        (core/write! x 1)
        (is (= 31 (deref seen 5000 ::timeout)) "the drainer finishes what the inline turn left")))))

(deftest not-inline-world
  (let [w (core/world {:inline? false})]
    (binding [core/*world* w]
      (let [mb (core/mailbox)
            t (task (+ (take! mb) (take! mb)))]
        (core/post! mb 1)
        (core/post! mb 2)
        (is (= 3 (core/value t 5000 ::timeout)))))))

(deftest cross-thread-delivery
  (let [w (core/world)]
    (binding [core/*world* w]
      (let [d (core/deferred)
            t (task (* 2 (await d)))]
        (future (Thread/sleep 20) (core/deliver! d 21))
        (is (= 42 (core/value t 5000 ::timeout)))))))
