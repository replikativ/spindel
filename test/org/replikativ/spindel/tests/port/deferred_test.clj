(ns org.replikativ.spindel.tests.port.deferred-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin task await]]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture outcome]]))

(use-fixtures :each checked-fixture)

(deftest test-deferred-single-assignment
  (let [d (core/deferred)]
    (is (true? (d :first-value)))
    (is (false? (d :second-value)))
    (is (= :first-value (core/value (task (await d)))))))

(deftest test-deferred-double-delivery-no-crash
  (let [d (core/deferred) deliveries (atom 0)]
    (is (true? (d :value1))) (swap! deliveries inc)
    (is (false? (d :value2))) (swap! deliveries inc)
    (is (false? (d :value3))) (swap! deliveries inc)
    (is (= 3 @deliveries))))

(deftest test-deferred-await-after-delivery
  (let [d (core/deferred)]
    (d :delivered-value)
    (is (= :delivered-value (core/value (spin (await d)))))))

(deftest test-deferred-falsey-values-after-delivery
  (doseq [v [nil false]]
    (let [d (core/deferred)]
      (is (true? (d v)))
      (is (= [:ok v] (outcome (spin (await d))))))))

(deftest test-deferred-multiple-readers
  (let [d (core/deferred) readers [(task (await d)) (task (await d)) (task (await d))]]
    (d :shared-value)
    (doseq [r readers] (is (= :shared-value (core/value r))))))

(deftest test-deferred-delivery-during-await
  (let [d (core/deferred) reader (task (await d))
        delivery (future (core/deliver! d :async-delivered))]
    (is (= :async-delivered (core/value reader 5000 ::timeout)))
    (is (contains? #{true nil} (deref delivery 5000 ::timeout)) "committed, or decided by another drainer (§4.4)")))

(deftest test-deferred-concurrent-delivery-has-one-winner
  (let [executor (java.util.concurrent.Executors/newFixedThreadPool 16)]
    (try
      (dotimes [attempt 32]
        (let [d (core/deferred)
              ready (java.util.concurrent.CountDownLatch. 16)
              start (java.util.concurrent.CountDownLatch. 1)
              jobs (mapv (fn [v]
                           (.submit executor ^java.util.concurrent.Callable
                                    (reify java.util.concurrent.Callable
                                      (call [_] (.countDown ready) (.await start) (d v)))))
                         (range 16))]
          (is (.await ready 2 java.util.concurrent.TimeUnit/SECONDS) (str "barrier " attempt))
          (.countDown start)
          (let [results (mapv #(.get ^java.util.concurrent.Future % 2 java.util.concurrent.TimeUnit/SECONDS) jobs)]
            ;; §4.4: one delivery commits; its caller sees true, or nil when
            ;; another drainer decided its item. No caller sees a second true
            (is (<= (count (filter true? results)) 1) (str "winner " attempt))
            (is (every? #(contains? #{true false nil} %) results))
            (let [v (core/value d)]
              (is (contains? (set (range 16)) v))
              (is (contains? #{true nil} (nth results v)) "the delivered value is the winner's")
              (when (some true? results) (is (= (.indexOf results true) v)))))))
      (finally (.shutdownNow executor)
               (.awaitTermination executor 2 java.util.concurrent.TimeUnit/SECONDS)))))
