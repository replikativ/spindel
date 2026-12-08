(ns org.replikativ.spindel.tests.port.blocking-portable-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin await]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture outcome]]))

(use-fixtures :each checked-fixture)

(deftest blocking-resolves-with-the-value-of-f
  (is (= 42 (core/value (spin (inc (await (comb/blocking (fn [] 41))))) 5000 ::timeout))))

(deftest blocking-rejects-with-the-throw-of-f
  (let [[tag e] (outcome (spin (await (comb/blocking (fn [] (throw (ex-info "boom" {:code 7})))))))]
    (is (= :err tag)) (is (= 7 (:code (ex-data e))))))
