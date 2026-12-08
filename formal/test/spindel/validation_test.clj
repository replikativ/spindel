(ns spindel.validation-test
  "Strict replay of computed restoration order and the kernel obligations of
   the ordinary model's demand transition."
  (:require [clojure.test :refer [deftest is testing]]
            [ansatz.core :as a]
            [spindel.inv.i14]
            [spindel.proof.inv.i14]
            [spindel.inv.validation-root]
            [spindel.proof.inv.validation-root]
            [spindel.oracle :as oracle]
            [spindel.proof.all]))

(deftest validation-theorems-kernel-checked
  (doseq [theorem '[validation-result-well-formed validation-fuel-suffices
                    validation-result-awake validation-result-i14 i14-validity-raw-validated-demand]]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env
                        (ansatz.kernel.Name/fromString (str theorem))))
        (str theorem))))

(deftest debtor-first-restoration
  (doseq [[kind expected-commits] [["restore-valid" 16] ["restore-stale" 24] ["restore-pinned" 26]
                                  ["restore-unread" 24] ["restore-repeated" 26]]]
    (testing kind
      (let [entries (oracle/read-log (str "test/spindel/oracle/allocation-" kind ".edn"))
            replay (oracle/replay entries :strict? true :logged-only? true :fail-fast? true)]
        (is (= expected-commits (count entries) (:checked replay)))
        (is (= [] (:divergences replay)))))))
