(ns org.replikativ.spindel.tests.port.cancel-parking-race-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin task await track]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.tests.port.support2 :as h]
            [org.replikativ.spindel.testing.verify :as verify]))

(use-fixtures :each h/fixture)

(deftest a-spin-that-parks-while-it-is-cancelled-is-rejected
  ;; Race public admissions instead of redefining the old abort implementation.
  ;; A fresh asynchronous world lets task start, cancel and delivery compete.
  (dotimes [_ 50]
    (let [divergences (atom [])
          w (core/world {:inline? false :verify? true :hook (verify/checking-hook divergences)})]
      (try
        (binding [core/*world* w]
          (let [d (core/deferred) entered (promise)
                t (task (deliver entered :starting) (await d))
                response (promise)]
            (core/value-async t #(deliver response [%1 %2]))
            (is (= :starting (deref entered 2000 ::timeout)))
            @(future (core/cancel-task! t))
            (let [[v err?] (deref response 2000 [::stranded false])]
              (is (true? err?)) (is (core/cancelled? v)))
            (d :late)
            (is (core/cancelled? (h/result t)))
            (is (empty? @divergences) (str "Rule R divergences: " @divergences))))
        (finally (core/release-world! w))))))
