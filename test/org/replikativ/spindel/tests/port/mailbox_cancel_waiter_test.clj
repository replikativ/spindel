(ns org.replikativ.spindel.tests.port.mailbox-cancel-waiter-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [task take!]]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture outcome]]))

(use-fixtures :each checked-fixture)

(deftest test-cancelled-anext-waiter-absorbs-and-loses-message
  (let [m (core/mailbox {:capacity 1}) received (atom ::none)
        cancelled (task (let [v (take! m)] (reset! received v)))]
    (core/cancel-task! cancelled)
    (doseq [v [:m1]] (m v))
    (is (= ::none @received))
    (is (core/cancelled? (second (outcome cancelled))))
    (is (= [:m1]
           (core/value (task (loop [n (count [:m1]) acc []]
                               (if (pos? n) (recur (dec n) (conj acc (take! m))) acc))))))))

(deftest test-cancelled-direct-waiter-preserves-message
  (let [m (core/mailbox {:capacity 1}) received (atom ::none)
        cancelled (task (let [v (take! m)] (reset! received v)))]
    (core/cancel-task! cancelled)
    (doseq [v [:m1]] (m v))
    (is (= ::none @received))
    (is (core/cancelled? (second (outcome cancelled))))
    (is (= [:m1]
           (core/value (task (loop [n (count [:m1]) acc []]
                               (if (pos? n) (recur (dec n) (conj acc (take! m))) acc))))))))

(deftest test-wedge-shape-matches-production
  (let [m (core/mailbox {:capacity 4}) received (atom ::none)
        cancelled (task (let [v (take! m)] (reset! received v)))]
    (core/cancel-task! cancelled)
    (doseq [v [:lost :q1 :q2 :q3]] (m v))
    (is (= ::none @received))
    (is (core/cancelled? (second (outcome cancelled))))
    (is (= [:lost :q1 :q2 :q3]
           (core/value (task (loop [n (count [:lost :q1 :q2 :q3]) acc []]
                               (if (pos? n) (recur (dec n) (conj acc (take! m))) acc))))))))
