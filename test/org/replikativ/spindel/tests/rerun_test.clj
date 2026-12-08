(ns org.replikativ.spindel.tests.rerun-test
  "§4.1: rerun! writes a computation's rerun source; its next run starts
   from the body."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin await track]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture]]))

(use-fixtures :each checked-fixture)

(deftest an-observed-computation-runs-again-and-its-creditors-see-the-new-result
  (let [ext (atom 1) runs (atom 0)
        c (spin (swap! runs inc) @ext)
        d (spin (* 10 (await c)))
        seen (atom [])
        stop (core/observe! d (fn [v _] (swap! seen conj v)))]
    (try
      (is (= [10] @seen))
      (reset! ext 2)
      (core/rerun! c)
      (is (= 2 @runs))
      (is (= [10 20] @seen))
      (finally (stop)))))

(deftest an-unchanged-result-does-not-re-run-creditors
  (let [runs (atom 0) druns (atom 0)
        c (spin (swap! runs inc) :same)
        d (spin (swap! druns inc) (await c))
        stop (core/observe! d (fn [_ _]))]
    (try
      (core/rerun! c)
      (is (= 2 @runs))
      (is (= 1 @druns) "the creditor's dep edge was only marked; c's value is unchanged")
      (finally (stop)))))

(deftest a-rerun-restarts-from-the-body-even-with-dependencies
  (let [s (core/signal 1) before (atom 0)
        c (spin (swap! before inc) (* 2 (:new (track s))))
        stop (core/observe! c (fn [_ _]))]
    (try
      (swap! s inc)
      (is (= 1 @before) "a signal change re-enters at the track site")
      (core/rerun! c)
      (is (= 2 @before) "rerun! starts from the body")
      (is (= 4 @c))
      (finally (stop)))))

(deftest an-idle-computation-recomputes-when-next-demanded
  (let [ext (atom :a) runs (atom 0)
        c (spin (swap! runs inc) @ext)]
    (is (= :a @c))
    (reset! ext :b)
    (is (= :a @c) "nothing tells c that ext changed")
    (core/rerun! c)
    (is (= 1 @runs) "an idle computation does not run on rerun!")
    (is (= :b @c))
    (is (= 2 @runs))))

(deftest rerun-is-for-computations
  (is (thrown? Exception (core/rerun! (core/signal 0)))))

(deftest rerun-logs-the-full-cut-as-dispatch
  (let [s (core/signal 1)
        c (spin (core/with-key :child (spin :child)) (:new (track s)))
        stop (core/observe! c (fn [_ _]))]
    (try
      (let [offset (count (verify/log (core/current-world)))]
        (core/rerun! c)
        (is (= [:rerun :dispatch]
               (->> (drop offset (verify/log (core/current-world)))
                    (map (comp first :item))
                    (filter #{:rerun :start :dispatch})
                    vec))))
      (finally (stop)))))
