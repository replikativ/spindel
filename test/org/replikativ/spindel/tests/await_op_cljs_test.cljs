(ns org.replikativ.spindel.tests.await-op-cljs-test
  (:require [cljs.test :refer-macros [async deftest is]]
            [org.replikativ.spindel.core :as core :include-macros true]))

(defn- checked-outcome! [world handle done subscribe check]
  (let [finished? (atom false)
        timer (atom nil)
        finish (fn [outcome]
                 (when (compare-and-set! finished? false true)
                   (js/clearTimeout @timer)
                   (try
                     (check outcome)
                     (finally
                       (core/release! handle)
                       (core/release-world! world)
                       (js/setTimeout done 0)))))]
    (reset! timer (js/setTimeout #(finish ::timeout) 2000))
    (subscribe finish)))

(deftest await-op-can-start-and-settle
  (async done
         (let [world (core/world)
               handle (core/with-world world
                        (core/spin (core/await-op (fn [succeed _] (succeed :ran)))))]
           (checked-outcome! world handle done
                             #(core/value-async handle (fn [value err?] (% [value err?])))
                             #(is (= [:ran false] %))))))

(deftest cancelling-before-operation-start-joins
  (async done
         (let [world (core/world {:slice-ms 0})
               started? (atom false)
               handle (core/with-world world
                        (core/task
                         (core/await-op (fn [succeed _]
                                          (reset! started? true)
                                          (succeed nil)))))]
      ;; The executor runs the start in a later JS macrotask.
           (core/cancel-task! handle)
           (checked-outcome! world handle done
                             #(core/on-joined handle (fn [] (% :joined)))
                             (fn [outcome]
                               (is (= :joined outcome))
                               (is (false? @started?)))))))

(deftest joined-operation-delivers-once-after-start
  (async done
         (let [world (core/world)
               returned (atom false)
               handle (core/with-world world
                        (core/task
                         (let [value (core/await-op (fn [resolve _]
                                                      (resolve :first)
                                                      (resolve :second)
                                                      (reset! returned true))
                                                    {:join-before-resume? true})]
                           [value @returned])))]
           (checked-outcome! world handle done
                             #(core/value-async handle (fn [value err?] (% [value err?])))
                             #(is (= [[:first true] false] %))))))
