(ns spindel.cleanup-test
  (:require [clojure.test :refer [deftest is]]
            [spindel.cleanup :as cl]
            [spindel.proof.cleanup]))

(deftest adapter-arbitrates-shared-registration
  (let [cold [0]
        first-sub (cl/adapter-observe cold 10)
        second-sub (cl/adapter-observe (:state first-sub) 20)
        claim (cl/adapter-claim (:state second-sub) 41)
        duplicate (cl/adapter-claim (:state claim) 99)
        late (cl/adapter-return (:state duplicate) true)
        cached (cl/adapter-observe (:state late) 30)]
    (is (:register first-sub))
    (is (false? (:register second-sub)))
    (is (= claim duplicate))
    (is (empty? (:observers claim)))
    (is (= [true 41 [10 20]] ((juxt :withdraw :value :observers) late)))
    (is (false? (:withdraw (cl/adapter-return (:state late) true))))
    (is (empty? (:observers (cl/adapter-claim (:state late) 70))))
    (is (= [false false 41 [30]] ((juxt :register :withdraw :value :observers) cached)))))

(deftest asynchronous-claim-dispatches-once
  (let [start (cl/adapter-observe [0] 7)
        armed (cl/adapter-return (:state start) true)
        other (cl/adapter-observe (:state armed) 9)
        ready (cl/adapter-claim (:state other) 73)
        duplicate (cl/adapter-claim (:state ready) 85)]
    (is (empty? (:observers armed)))
    (is (= [true 73 [7 9]] ((juxt :withdraw :value :observers) ready)))
    (is (false? (:withdraw duplicate)))
    (is (empty? (:observers duplicate)))))
