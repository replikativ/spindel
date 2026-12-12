(ns org.replikativ.spindel.tests.port.mailbox-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [task take!]]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture]]))

(use-fixtures :each checked-fixture)

(deftest test-mailbox-post-returns-its-status
  (let [m (core/mailbox {:capacity 1})] (is (true? (m :msg)))))

(deftest test-mailbox-fifo-order
  (let [m (core/mailbox {:capacity 3})]
    (doseq [v [:first :second :third]] (m v))
    (is (= [:first :second :third] (core/value (task [(take! m) (take! m) (take! m)]))))))

(deftest test-mailbox-blocking-take
  (let [m (core/mailbox) seen (atom [])
        t (task (let [v (take! m)] (swap! seen conj :consumed) v))]
    (is (empty? @seen))
    (m :delivered)
    (is (= :delivered (core/value t)))
    (is (= [:consumed] @seen))))

(deftest test-mailbox-multiple-consumers
  (let [m (core/mailbox) a (task (take! m)) b (task (take! m))]
    (m :msg1) (m :msg2)
    (let [results [(core/value a) (core/value b)]]
      (is (= 2 (count results)))
      (is (= #{:msg1 :msg2} (set results))))))

(deftest test-mailbox-producer-consumer-pattern
  (let [m (core/mailbox)
        consumer (task (loop [n 3 acc []]
                         (if (pos? n) (recur (dec n) (conj acc (take! m))) acc)))]
    (doseq [v [:a :b :c]] (m v))
    (is (= [:a :b :c] (core/value consumer)))))

(deftest test-mailbox-external-post
  (let [m (core/mailbox) t (task (take! m))
        posted (future (core/post! m :external-msg))]
    (is (= :external-msg (core/value t 5000 ::timeout)))
    (is (contains? #{true nil} (deref posted 5000 ::timeout)) "committed, or decided by another drainer (§4.4)")))

(deftest test-mailbox-queue-buildup
  (let [m (core/mailbox {:capacity 10})]
    (dotimes [i 10] (m i))
    (is (= (range 10) (core/value (task (loop [i 0 acc []]
                                          (if (< i 10) (recur (inc i) (conj acc (take! m))) acc))))))))

(deftest test-mailbox-multiple-producers
  (let [m (core/mailbox {:capacity 100})
        producers (mapv (fn [i] (future (dotimes [j 10] (m [i j])))) (range 10))]
    (doseq [p producers] (is (nil? (deref p 5000 ::timeout))))
    (let [results (core/value (task (loop [i 0 acc []]
                                      (if (< i 100) (recur (inc i) (conj acc (take! m))) acc))))]
      (is (= 100 (count results)))
      (is (= 100 (count (distinct results)))))))

(deftest test-mailbox-rendezvous-pattern
  (let [m (core/mailbox) ready (promise) received (promise)
        consumer (future (let [t (task (take! m))]
                           (deliver ready :ready)
                           (deliver received (core/value t 5000 ::timeout))))]
    (is (= :ready (deref ready 5000 ::timeout)))
    (m :rendezvous-msg)
    (is (= :rendezvous-msg (deref received 5000 ::timeout)))
    (is (not= ::timeout (deref consumer 5000 ::timeout)))))
