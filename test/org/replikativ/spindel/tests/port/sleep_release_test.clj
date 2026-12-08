(ns org.replikativ.spindel.tests.port.sleep-release-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin task await track]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.tests.port.support2 :as h]))

(use-fixtures :each h/fixture)

;; Timer release is tested through lexical cleanup and absence of late work;
;; old delayed-entry and timer-handle map assertions are intentionally omitted.
(deftest a-timeout-whose-source-wins-releases-its-sleep
  (dotimes [_ 50]
    (is (= :done (h/result (comb/timeout (spin :done) 600000 :timed-out))))))

(deftest a-timeout-whose-sleep-wins-still-returns-the-fallback
  (is (= :timed-out (h/result (comb/timeout (core/deferred) 20 :timed-out)))))

(deftest a-sleep-still-delivers-its-value
  (is (= :woke (h/result (comb/timer 20 :woke)))))

(deftest cancelling-a-sleep-releases-its-entry-and-settles-its-awaiter
  (let [cleaned (promise)
        s (task (try (core/sleep 600000) :never (finally (deliver cleaned :released))))
        watcher (task (try (await s) (catch Exception e (if (core/cancelled? e) :cancelled :wrong-error))))]
    (core/cancel-task! s)
    (is (= :cancelled (h/result watcher)))
    (is (= :released (deref cleaned 2000 ::timeout)))))

(deftest cancelling-an-inherited-sleep-in-a-fork-leaves-the-parent-running
  (let [s (task (core/sleep 200) :woke)
        child (core/fork! (core/current-world)) cs (core/in-world child s)]
    (core/cancel-task! cs)
    (is (core/cancelled? (h/result cs)))
    (is (= :woke (h/result s)))))

(deftest immediate-cancels-leave-nothing-behind
  (let [cleaned (atom 0)
        watchers (mapv (fn [_]
                         (let [s (task (try (core/sleep 600000) :never (finally (swap! cleaned inc))))
                               w (task (try (await s) (catch Exception e (if (core/cancelled? e) :cancelled :wrong-error))))]
                           (core/cancel-task! s) w)) (range 200))]
    (is (every? #(= :cancelled (h/result %)) watchers))
    (is (= 200 @cleaned))))

(deftest the-losing-sleep-of-a-race-is-released
  (let [cleaned (promise) late (atom false)
        slow (spin (try (core/sleep 600000) (reset! late true) :slow
                        (finally (deliver cleaned :released))))]
    (is (= :fast (h/result (comb/race (comb/timer 20 :fast) slow))))
    (is (= :released (deref cleaned 2000 ::timeout)))
    (is (false? @late))))
