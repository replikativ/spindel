(ns ^:ansatz/lean spindel.completion.stable
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.completion.stable."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.rank :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.ledger :refer :all]))

;; ===========================================================================
;; Part A. The bundle
;; ===========================================================================

;; a task row holds its owner (ledger `task-held`, per row)
(a/defn th-row [t :- TaskRow] Bool (Bool.or (Nat.beq (:tag (:result t)) res-none) (Bool.not (Nat.beq (:run t) 0))))
(a/defn th-opt [o :- (Option TaskRow)] Bool (match o none false (some t) (th-row t)))

(a/defn task-unheld-scope-absent-rest [tk9 :- Nat, sc9 :- Nat, w :- World] Bool
  (Bool.and (Nat.blt tk9 (:next-id w))
   (Bool.and (Bool.not (th-opt (task-find w tk9)))
    (Bool.and (Nat.blt sc9 (:next-id w)) (Bool.not (scope-has w sc9))))))
(a/defn task-unheld-scope-absent [tk9 :- Nat, sc9 :- Nat, w :- World] Bool (Bool.and (well-formed w) (task-unheld-scope-absent-rest tk9 sc9 w)))
