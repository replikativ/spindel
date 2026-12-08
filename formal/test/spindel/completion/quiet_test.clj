(ns spindel.completion.quiet-test
  (:require [clojure.test :refer [deftest is]]
            [ansatz.core :as a]
            [spindel.completion.quiet]
            [spindel.proof.completion.quiet]))

(def theorems '[step-stays-released step-released step-host-roots-revoked step-k k-empty zero-handles-hz host-roots-revoked-t21-release-world host-roots-revoked-transition
                step-savepoints-revoked savepoints-revoked-empty savepoints-revoked-t21-release-world savepoints-revoked-arm-park gks-arm-guard
                step-routers-revoked routers-revoked-empty routers-revoked-t21-release-world sweep-revoked winding-step routers-revoked-oblig-run])

(deftest theorems-kernel-checked
  (doseq [t theorems]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str t)))) (str t))))
