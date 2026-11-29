(ns org.replikativ.spindel.v2.await-op-cljs-test
  (:require [cljs.test :refer-macros [async deftest is]]
            [org.replikativ.spindel.v2.core :as v2 :include-macros true]))

(defn- checked-outcome! [world handle done subscribe check]
  (let [finished? (atom false)
        timer (atom nil)
        finish (fn [outcome]
                 (when (compare-and-set! finished? false true)
                   (js/clearTimeout @timer)
                   (try
                     (check outcome)
                     (finally
                       (v2/release! handle)
                       (v2/release-world! world)
                       (js/setTimeout done 0)))))]
    (reset! timer (js/setTimeout #(finish ::timeout) 2000))
    (subscribe finish)))

(deftest await-op-can-start-and-settle
  (async done
         (let [world (v2/world)
               handle (binding [v2/*world* world]
                        (v2/spin (v2/await-op (fn [succeed _] (succeed :ran)))))]
           (checked-outcome! world handle done
                             #(v2/value-async handle (fn [value err?] (% [value err?])))
                             #(is (= [:ran false] %))))))

(deftest cancelling-before-operation-start-joins
  (async done
         (let [world (v2/world {:slice-ms nil})
               started? (atom false)
               handle (binding [v2/*world* world]
                        (v2/task
                         (v2/await-op (fn [succeed _]
                                        (reset! started? true)
                                        (succeed nil)))))]
      ;; The executor runs the start in a later JS macrotask.
           (v2/cancel-task! handle)
           (checked-outcome! world handle done
                             #(v2/on-joined handle (fn [] (% :joined)))
                             (fn [outcome]
                               (is (= :joined outcome))
                               (is (false? @started?)))))))
