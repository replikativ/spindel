(ns org.replikativ.spindel.tests.ingress-test
  "Host ingress (H1-H4): concurrent host threads, bounded turns, handoff."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task track await take!]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.incremental.interval :as iv]))

(deftest concurrent-writers-converge
  (let [w (core/world)]
    (core/with-world w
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
    (core/with-world w
      (let [x (core/signal 0)
            chain (reduce (fn [prev _] (spin (inc (await prev)))) (spin (iv/get-new (track x))) (range 30))
            seen (promise)
            _ (core/observe! chain (fn [v _] (when (= v 31) (deliver seen v))))]
        (core/write! x 1)
        (is (= 31 (deref seen 5000 ::timeout)) "the drainer finishes what the inline turn left")))))

(deftest not-inline-world
  (let [w (core/world {:inline? false})]
    (core/with-world w
      (let [mb (core/mailbox {:capacity 2})
            t (task (+ (take! mb) (take! mb)))]
        (core/post! mb 1)
        (core/post! mb 2)
        (is (= 3 (core/value t 5000 ::timeout)))))))

(deftest cross-thread-delivery
  (let [w (core/world)]
    (core/with-world w
      (let [d (core/deferred)
            t (task (* 2 (await d)))]
        (future (Thread/sleep 20) (core/deliver! d 21))
        (is (= 42 (core/value t 5000 ::timeout)))))))

(deftest inline-admission-never-overtakes-queued-ingress
  ;; H1 FIFO: host A finds the gate free just as host B's item is queued
  ;; (its drainer held by the executor). A takes the gate first, so B's item
  ;; already has its place: A's item runs behind it, not directly.
  (let [held (java.util.concurrent.LinkedBlockingQueue.)
        ex (reify java.util.concurrent.Executor (execute [_ r] (.add held r)))
        w (core/world {:executor ex})
        order (atom [])
        a-thread (atom nil)
        a-at-gate (promise)
        b-queued (promise)
        try-lock! hs/try-lock!]
    (with-redefs [hs/try-lock! (fn [lk]
                                 ;; A pauses once, just before it takes the gate
                                 (when (compare-and-set! a-thread (Thread/currentThread) nil)
                                   (deliver a-at-gate true)
                                   (deref b-queued 2000 nil))
                                 (try-lock! lk))]
      (let [a (future (reset! a-thread (Thread/currentThread))
                      (engine/host! w #(swap! order conj :a)))]
        (is (true? (deref a-at-gate 2000 ::timeout)))
        (core/send-world! w #(swap! order conj :b))
        (deliver b-queued true)
        (deref a 2000 nil)
        (loop [n 0] (when-let [r (.poll held)] (.run ^Runnable r) (when (< n 10) (recur (inc n)))))
        (is (= [:b :a] @order))))))

(deftest a-queued-inline-item-throws-to-its-own-caller
  ;; H2/Z#78: behind queued ingress the caller's item is enqueued and the
  ;; caller runs the turn; its own item's throw (and value) still belong to
  ;; that caller
  (let [held (java.util.concurrent.LinkedBlockingQueue.)
        w (core/world {:executor (reify java.util.concurrent.Executor (execute [_ r] (.add held r)))})
        events (atom [])]
    (core/send-world! w #(swap! events conj :first))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"same caller"
                          (engine/host! w (fn [] (swap! events conj :second)
                                            (throw (ex-info "same caller" {}))))))
    (is (= [:first :second] @events))
    (core/send-world! w #(swap! events conj :third))
    (is (= :value (engine/host! w (fn [] :value))) "and its value")))
