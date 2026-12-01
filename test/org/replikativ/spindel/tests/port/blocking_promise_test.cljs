(ns org.replikativ.spindel.tests.port.blocking-promise-test
  (:require [cljs.test :refer-macros [async deftest is]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(defn- outcome [h]
  (js/Promise. (fn [resolve _] (core/value-async h (fn [v err?] (resolve [v err?]))))))

(defn- exercise! [check done]
  (let [w (core/world {:slice-ms nil})
        finish (fx/guard-done (fn [] (core/release-world! w) (done)))]
    (-> (binding [core/*world* w] (check))
        (.catch (fn [e] (is false (str e))))
        (.finally finish))))

(deftest a-promise-publishes-its-value-or-rejection
  (async done
         (exercise!
          (fn []
            (let [boom (js/Error. "worker rejected")]
              (-> (js/Promise.all
                   #js [(outcome (comb/blocking #(js/Promise.resolve 42)))
                        (outcome (comb/blocking #(js/Promise.reject boom)))])
                  (.then (fn [results]
                           (is (= [42 false] (aget results 0)))
                           (let [[error failed?] (aget results 1)]
                             (is failed?)
                             (is (identical? boom error))))))))
          done)))

(deftest withdrawing-demand-suppresses-a-pending-promise
  (async done
         (exercise!
          (fn []
            (let [start (volatile! nil)
                  started (js/Promise. (fn [resolve _] (vreset! start resolve)))
                  resolve-first (volatile! nil)
                  first-result (js/Promise. (fn [resolve _] (vreset! resolve-first resolve)))
                  calls (atom 0)
                  published (atom [])
                  h (comb/blocking (fn []
                                     (if (= 1 (swap! calls inc))
                                       (do (@start) first-result)
                                       (js/Promise.resolve :fresh))))
                  withdraw (core/value-async h (fn [v err?] (swap! published conj [v err?])))]
              (-> started
                  (.then (fn []
                           (is (empty? @published))
                           (withdraw)
                           (@resolve-first :withdrawn)
                           first-result))
                  (.then (fn [] (outcome h)))
                  (.then (fn [result]
                           (is (empty? @published) "withdrawn callback never sees the Promise settle")
                           (is (= [:fresh false] result))
                           (is (= 2 @calls)))))))
          done)))
