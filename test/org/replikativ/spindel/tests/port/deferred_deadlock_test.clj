(ns org.replikativ.spindel.tests.port.deferred-deadlock-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture]]))

(use-fixtures :each checked-fixture)

(deftest test-deferred-self-delivery
  (let [started (promise) proceed (promise)
        t (task (let [d (core/deferred)] (deliver started d) (await d)))
        d (deref started 5000 ::timeout)
        delivery (future (deliver proceed true) (core/deliver! d 42))]
    (is (true? (deref proceed 5000 false)))
    (is (= 42 (core/value t 5000 ::timeout)))
    (is (contains? #{true nil} (deref delivery 5000 ::timeout)) "committed, or decided by another drainer (§4.4)")))

(deftest test-deferred-same-spin-cps-delivery
  (let [started (promise) proceed (promise)
        t (task (let [d (core/deferred)] (deliver started d) (await d)))
        d (deref started 5000 ::timeout)
        delivery (future (deliver proceed true) (core/deliver! d 99))]
    (is (true? (deref proceed 5000 false)))
    (is (= 99 (core/value t 5000 ::timeout)))
    (is (contains? #{true nil} (deref delivery 5000 ::timeout)) "committed, or decided by another drainer (§4.4)")))

(deftest test-deferred-inline-delivery-attempt
  (let [started (promise) proceed (promise)
        t (task (let [d (core/deferred)] (deliver started d) (await d)))
        d (deref started 5000 ::timeout)
        delivery (future (deliver proceed true) (core/deliver! d :delivered-value))]
    (is (true? (deref proceed 5000 false)))
    (is (= :delivered-value (core/value t 5000 ::timeout)))
    (is (contains? #{true nil} (deref delivery 5000 ::timeout)) "committed, or decided by another drainer (§4.4)")))

(deftest test-deferred-synchronous-cps-delivery
  (is (= :inner-result
         (core/value (task (let [d (core/deferred)
                                 inner (fn [resolve _reject] (resolve :inner-result))
                                 resolve (fn [v] (d v))]
                             (inner resolve identity)
                             (await d)))))))
