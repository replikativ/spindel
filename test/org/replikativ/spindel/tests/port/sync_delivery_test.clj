(ns org.replikativ.spindel.tests.port.sync-delivery-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [task await take!]]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture outcome]]))

(use-fixtures :each checked-fixture)

(deftest a-loop-over-a-queued-mailbox-does-not-grow-the-stack
  (let [m (core/mailbox {:capacity 20000})]
    (dotimes [i 20000] (m i))
    (is (= (range 20000)
           (core/value (task (loop [i 0 acc []]
                               (if (< i 20000) (recur (inc i) (conj acc (take! m))) acc)))
                       30000 ::timeout)))))

(deftest a-loop-over-an-assigned-deferred-does-not-grow-the-stack
  (let [d (core/deferred)]
    (d 1)
    (is (= 20000 (core/value (task (loop [i 0 acc 0]
                                     (if (< i 20000) (recur (inc i) (+ acc (await d))) acc)))
                             30000 ::timeout)))))

(deftest cancelling-after-synchronous-takes-runs-finally-once
  (let [m (core/mailbox {:capacity 3}) never (core/deferred) seen (atom [])]
    (doseq [v [:a :b :stop]] (m v))
    (let [t (task (try (loop []
                         (let [v (take! m)]
                           (swap! seen conj v)
                           (if (= v :stop) (await never) (recur))))
                       (finally (swap! seen conj :finally))))]
      (core/value-async t (fn [_ err?] (when err? (swap! seen conj :on-error))))
      (is (= [:a :b :stop] @seen))
      (core/cancel-task! t)
      (is (= [:a :b :stop :finally :on-error] @seen)))))

(deftest cancelling-does-not-reenter-an-await-the-body-has-left
  (let [m (core/mailbox {:capacity 2}) never (core/deferred) seen (atom [])]
    (doseq [v [:a :stop]] (m v))
    (let [t (task (loop [k 0]
                    (when (< k 3)
                      (let [v (try (take! m) (catch Exception _ :caught))]
                        (swap! seen conj v)
                        (when (= v :stop) (await never))
                        (recur (inc k))))))]
      (is (= [:a :stop] @seen))
      (core/cancel-task! t)
      (is (core/cancelled? (second (outcome t))))
      (is (= [:a :stop] @seen)))))

(deftest a-cancelled-consumer-takes-nothing
  (let [m (core/mailbox {:capacity 1}) never (core/deferred)
        t (task (await never) (take! m))]
    (m :kept)
    (core/cancel-task! t)
    (never :resume)
    (is (core/cancelled? (second (outcome t))))
    (is (= :kept (core/value (task (take! m)))))))

(deftest a-fast-take-never-jumps-a-parked-waiter
  (let [m (core/mailbox {:capacity 1}) first-taker (task (take! m))]
    (m :one) (m :two)
    (is (= :one (core/value first-taker)))
    (is (= :two (core/value (task (take! m)))))))

(deftest a-fork-takes-from-its-own-copy-of-the-queue
  (let [m (core/mailbox {:capacity 50})]
    (dotimes [i 50] (m i))
    (let [child (core/fork! (core/current-world)) cm (core/in-world child m)]
      (try
        (core/with-world child
          (is (= (range 50) (core/value (task (loop [i 0 acc []]
                                                (if (< i 50) (recur (inc i) (conj acc (take! cm))) acc)))))))
        (is (= (range 50) (core/value (task (loop [i 0 acc []]
                                              (if (< i 50) (recur (inc i) (conj acc (take! m))) acc))))))
        (finally (core/release-world! child))))))
