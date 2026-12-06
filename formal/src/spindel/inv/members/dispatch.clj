(ns ^:ansatz/lean spindel.inv.members.dispatch
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.members.dispatch."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.rank :refer :all]
            [spindel.inv.rank-step :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.inv.comp-facts :refer :all]
            [spindel.inv.i10 :refer :all]
            [spindel.inv.alive-runs :refer :all]
            [spindel.inv.marks-step :refer :all]
            [spindel.inv.marks :refer :all]
            [spindel.inv.members.bundle :refer :all]
            [spindel.inv.members.track-take :refer :all]
            [spindel.inv.members.cascade :refer :all]
            [spindel.inv.members.base :refer :all]
            [spindel.inv.i5 :refer :all]
            [spindel.inv.i8 :refer :all]
            [spindel.inv.i1-runs :refer :all]
            [spindel.inv.members.fires :refer :all]
            [spindel.inv.members.await-wire :refer :all]
            [spindel.progress.l5 :refer :all]
            [spindel.inv.members.await-fill :refer :all]
            [spindel.inv.members.await-post :refer :all]))

;; ===========================================================================
;; The entry edge keeps kind and creditor through cancel-pred and the cut
;; ===========================================================================

(a/defn edge-kind-kept-at [kxy :- Nat, kck :- Nat, kcc :- Nat, e :- EdgeRow] Bool (Bool.or (Bool.not (Nat.beq (:id e) kxy)) (Bool.and (Nat.beq (:kind e) kck) (Nat.beq (:creditor e) kcc))))
(a/defn edge-kind-kept-rest [kxy :- Nat, kck :- Nat, kcc :- Nat, w :- World] Bool (Bool.and (Nat.blt kxy (:next-id w)) (tbl-all (edge-kind-kept-at kxy kck kcc) (:edges w))))
(a/defn edge-kind-kept [kxy :- Nat, kck :- Nat, kcc :- Nat, w :- World] Bool (Bool.and (well-formed w) (edge-kind-kept-rest kxy kck kcc w)))
