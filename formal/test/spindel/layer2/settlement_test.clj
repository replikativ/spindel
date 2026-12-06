(ns spindel.layer2.settlement-test
  (:require [ansatz.core :as a]
            [clojure.test :refer [deftest is]]
            [spindel.layer2.settlement]
            [spindel.proof.layer2.settlement]))

(deftest deletion-requires-acknowledgements
  (doseq [theorem ["holder-delete-safe" "holder-child-close"]]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env
                        (ansatz.kernel.Name/fromString theorem))) theorem)))
