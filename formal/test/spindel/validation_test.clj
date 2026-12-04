(ns spindel.validation-test
  "Strict replay through the candidate validator. The main oracle suite
   continues to characterize the current model's three T8 divergences."
  (:require [clojure.test :refer [deftest is testing]]
            [ansatz.core :as a]
            [spindel.engine :as engine]
            [spindel.inv.validation]
            [spindel.inv.validation-root]
            [spindel.oracle :as oracle]
            [spindel.validation :as validation]))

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
            visits (atom 0)
            demand (fn demand
                     ([world] (fn [id] (demand world id)))
                     ([world id]
                      (let [{:keys [jobs] :as result} (validation/validation-result world id)]
                        (when (seq jobs)
                          (throw (ex-info "Validation exhausted its work budget" {:id id :jobs jobs})))
                        (swap! visits inc)
                        (:world result))))
            ;; Keep the original T6/T8/T22 admission, edge allocation, firing,
            ;; normalization and proof checks. Only their common demand step varies.
            replay (with-redefs [engine/demand-reactive demand]
                     (oracle/replay entries :strict? true :logged-only? true :fail-fast? true))]
        (is (pos? @visits) "the model actually exercised the candidate")
        (is (= expected-commits (count entries) (:checked replay)))
        (is (= [] (:divergences replay)))))))
