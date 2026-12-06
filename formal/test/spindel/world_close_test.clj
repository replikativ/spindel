(ns spindel.world-close-test
  (:require [clojure.test :refer [deftest is]]
            [spindel.world-close :as close]
            [spindel.proof.world-close]))

(deftest acknowledgement-is-consumed-once-by-owner
  (let [open (close/->CloseLedger false [] 0)
        reserved (-> open (close/close-reserve 10 true) (close/close-reserve 20 true))
        closing (close/close-request reserved)
        partial (close/close-ack closing 20)
        settled (close/close-ack partial 10)]
    (is (= 2 (:debt reserved)))
    (is (= closing (close/close-reserve closing 30 false)))
    (is (= partial (close/close-ack partial 20)))
    (is (false? (close/terminal-close partial true)))
    (is (false? (close/terminal-close settled false)))
    (is (close/terminal-close settled true))))
