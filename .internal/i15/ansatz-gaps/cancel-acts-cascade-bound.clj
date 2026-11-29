;; Historical gate reproducer for commit 1ca96296. From formal/:
;; bash ../.internal/i15/jvm.sh clojure -J-Xss16m -M -i ../.internal/i15/ansatz-gaps/cancel-acts-cascade-bound.clj
;; The h3 proof now rewrites the run table before unfolding run-upd (4b3063d5).
;; This was a migration of a simp script. See formal-2.log for the successful check.
(ns i15.gap.cascade (:require [spindel.v2.progress.casc]))
