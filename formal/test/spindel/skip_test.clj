(ns spindel.skip-test
  "Loading spindel.skip kernel-checks that skipping ids keeps every conjunct of the top invariant: the
  worlds of a family share one allocator, so each sees `next-id` jump between its own items."
  (:require [clojure.test :refer [deftest is]]
            [ansatz.core :as a]
            [spindel.skip]
            [spindel.proof.skip]))

(deftest theorems-kernel-checked
  (doseq [t '[chain-start-skip chain-to-i10-current-skip chain-to-i11a-skip chain-to-i1-scopes-skip chain-to-i5-dep-final-skip chain-to-i1-detached-closed-skip chain-to-i1-runs-skip chain-to-i8-closed-skip chain-to-comp-facts-skip chain-to-i14-ordered-skip
              chain-to-marks-waiting-skip chain-to-marks-waiting-skip-ids chain-to-edge-kinds-skip chain-skip i5-seen-skip sk-i9 sk-i10-slice sk-i3
              quiet-world-inv-skip]]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str t)))) (str t))))
