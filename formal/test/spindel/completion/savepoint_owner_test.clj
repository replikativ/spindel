(ns spindel.completion.savepoint-owner-test
  (:require [clojure.test :refer [deftest is]]
            [ansatz.core :as a]
            [spindel.completion.savepoint-owner]
            [spindel.proof.completion.savepoint-owner]))

;; the part savepoint-owner-alive through every step, and T21's wind-down: no run alive, no armed savepoint
(def theorems '[step-savepoint-owner-alive savepoint-owner-alive-empty savepoint-owner-alive-cancel-run-local savepoint-owner-alive-complete-raw
                savepoint-owner-alive-arm-park savepoint-owner-alive-ack-raw sv-kill-cancel-res cancel-all-dead t21-no-alive-run t21-no-held-savepoint])

(deftest theorems-kernel-checked
  (doseq [t theorems]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str t)))) (str t))))
