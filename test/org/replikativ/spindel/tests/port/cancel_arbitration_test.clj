(ns org.replikativ.spindel.tests.port.cancel-arbitration-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin task await track]]
            [org.replikativ.spindel.combinators :as comb :refer [parallel]]
            [org.replikativ.spindel.tests.port.support :refer
             [checking vworld with-world outcome check-result observed-value wait-until required-api]]))

(use-fixtures :each checking)

;; Cancellation targets tasks in v2. A task awaiting a computation owns the
;; operation; cancelling it withdraws that computation's demand.
(defn- record! [h calls]
  (core/value-async h
                  (fn [v err?]
                    (swap! calls conj (if err? [:rejected (core/cancelled? v)] [:resolved v])))))

(deftest a-child-completing-inline-after-its-parent-was-cancelled-does-not-resume-it-again
  (with-world [w]
    (let [start (core/deferred)
          parent-ref (atom nil)
          finals (atom 0)
          calls (atom [])
          child (spin (core/cancel-task! (swap! parent-ref identity)) :v)
          parent (task (await start)
                       (try (await child) (finally (swap! finals inc))))]
      (reset! parent-ref parent)
      (record! parent calls)
      (core/deliver! start :go)
      (is (= [[:rejected true]] @calls))
      (is (= 1 @finals))
      (core/cancel-task! parent)
      (is (= [[:rejected true]] @calls)))))

(deftest a-cancelled-parent-that-already-moved-past-a-child-await-is-rejected-once
  (with-world [w]
    (let [d (core/deferred) child (spin :a)
          finals (atom 0) calls (atom [])
          parent (task (try (await child) (await d)
                            (finally (swap! finals inc))))]
      (record! parent calls)
      (is (= [] @calls))
      (core/cancel-task! parent)
      (is (= [[:rejected true]] @calls))
      (is (= 1 @finals))
      (core/deliver! d :late)
      (is (= [[:rejected true]] @calls))
      (is (= 1 @finals)))))

(deftest cancelling-a-completed-parent-does-not-re-run-its-reject-path
  (with-world [w]
    (let [child (spin :a) finals (atom 0) calls (atom [])
          parent (task (try (await child) (finally (swap! finals inc))))]
      (record! parent calls)
      (is (= [[:resolved :a]] @calls))
      (core/cancel-task! parent)
      (is (= [[:resolved :a]] @calls))
      (is (= 1 @finals)))))

(deftest cancelling-an-in-flight-race-rejects-it
  (with-world [w]
    (let [d1 (core/deferred) d2 (core/deferred)
          finals (atom []) calls (atom [])
          a (spin (try (await d1) (finally (swap! finals conj :a))))
          b (spin (try (await d2) (finally (swap! finals conj :b))))
          owner (task (await (comb/race a b)))]
      (record! owner calls)
      (is (= [] @calls))
      (core/cancel-task! owner)
      (is (= [[:rejected true]] @calls))
      (is (= {:a 1 :b 1} (frequencies @finals)))
      (core/cancel-task! owner)
      (is (= [[:rejected true]] @calls)))))

(deftest a-late-delivery-does-not-settle-a-cancelled-race
  (with-world [w]
    (let [d1 (core/deferred) d2 (core/deferred)
          finals (atom 0) calls (atom [])
          a (spin (try (await d1) (finally (swap! finals inc))))
          b (spin (try (await d2) (finally (swap! finals inc))))
          owner (task (await (comb/race a b)))]
      (record! owner calls)
      (core/cancel-task! owner)
      (core/deliver! d1 :late)
      (core/deliver! d2 :also-late)
      (is (= [[:rejected true]] @calls))
      (is (= 2 @finals)))))

(deftest a-race-settles-once-when-cancelled-while-its-winner-completes
  (with-world [w]
    (let [start (core/deferred) d (core/deferred)
          owner-ref (atom nil) calls (atom [])
          a (spin (core/cancel-task! (swap! owner-ref identity)) :a)
          b (spin (await d))
          owner (task (await start) (await (comb/race a b)))]
      (reset! owner-ref owner)
      (record! owner calls)
      (core/deliver! start :go)
      (is (= [[:rejected true]] @calls))
      (core/deliver! d :late)
      (is (= [[:rejected true]] @calls)))))
