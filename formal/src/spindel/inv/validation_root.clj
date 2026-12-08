(ns ^:ansatz/lean spindel.inv.validation-root
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.validation-root."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.step :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.progress.validation :refer :all]))

(a/defn root-frame [d :- Nat, job :- ValidateJob] Prop
  (match job
    (visit x) False
    (scan x entries) (= x d)
    (check x entry entries) (= x d)))

(a/defn root-last [d :- Nat, job :- ValidateJob, rest :- (List ValidateJob)] Prop
  (match rest
    nil (root-frame d job)
    (cons next tail) (root-last d next tail)))

(a/defn root-obligation [d :- Nat, w :- World, jobs :- (List ValidateJob)] Prop
  (match jobs
    nil (= (awake (:comps w) d) true)
    (cons job rest) (root-last d job rest)))
