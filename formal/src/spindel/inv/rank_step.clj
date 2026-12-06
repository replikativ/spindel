(ns ^:ansatz/lean spindel.inv.rank-step
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.rank-step."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.rank :refer :all]))

;; ===========================================================================
;; The bundle
;; ===========================================================================

(a/defn i12-ranks [w :- World] Bool (Bool.and (well-formed w) (ranks-ok w)))

;; ---- a fresh computation: no edge names next-id (edges-ref-ok, ids-below)

(a/defn edge-fresh-ok [n :- Nat, e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:kind e) ek-dep))
           (Bool.and (Bool.not (Nat.beq (:creditor e) n)) (Bool.not (Nat.beq (:debtor e) n)))))
