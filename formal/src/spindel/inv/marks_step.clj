(ns ^:ansatz/lean spindel.inv.marks-step
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.marks-step."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
            [clojure.walk :as walk]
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
            [spindel.inv.i10 :refer :all]
            [spindel.inv.i11 :refer :all]
            [spindel.inv.i1-scopes :refer :all]
            [spindel.inv.i8 :refer :all]
            [spindel.inv.comp-facts :refer :all]
            [spindel.progress.measures :refer :all]
            [spindel.progress.l5 :refer :all]
            [spindel.inv.marks :refer :all]
            [spindel.inv.i14 :refer :all]
            [spindel.inv.tomb :refer :all]))

;; ===========================================================================
;; Part A. Edge keys backward
;; ===========================================================================

;; ---- edge keys backward: every edge of the later list has an edge of the earlier list with the
;; same id, kind, creditor and debtor that is marked when it is
(a/defn hk-kk [r2 :- EdgeRow, r :- EdgeRow] Bool
  (Bool.and (Nat.beq (:id r) (:id r2))
   (Bool.and (Nat.beq (:kind r) (:kind r2))
    (Bool.and (Nat.beq (:creditor r) (:creditor r2))
     (Bool.and (Nat.beq (:debtor r) (:debtor r2)) (Bool.or (Bool.not (:marked r2)) (:marked r)))))))
(a/defn hk-back [es :- (List EdgeRow), r2 :- EdgeRow] Bool (tbl-any (hk-kk r2) es))
(a/defn hk-ek [es :- (List EdgeRow), es2 :- (List EdgeRow)] Bool (tbl-all (hk-back es) es2))

;; ---- the written source's edges
(a/defn hk-ar [x :- Nat, d :- Nat, e :- EdgeRow] Bool
  (Bool.and (Bool.and (Nat.beq (:debtor e) x) (Nat.beq (:kind e) ek-dep)) (Bool.and (Nat.beq (:phase e) ph-armed) (Nat.beq (:creditor e) d))))
(a/defn hk-oq [i :- Nat, x :- Nat, e :- EdgeRow] Bool (Bool.and (Nat.beq (:id e) i) (Nat.beq (:debtor e) x)))
(a/defn hk-debx [x :- Nat, e :- EdgeRow] Bool (Nat.beq (:debtor e) x))


;; ===========================================================================
;; Part E. T12 complete + settle
;; ===========================================================================

;; ---- discharge: an exempt id leaves the list when it stays listed, is waiting, or has no marked in-edge
(a/defn hk-nmd [d :- Nat, e :- EdgeRow] Bool (Bool.or (Bool.not (:marked e)) (Bool.not (Nat.beq (:debtor e) d))))
(a/defn hk-sq [A :- Type :implicit, idf :- (=> A Nat), p :- (=> A Bool), y :- Nat, r :- A] Bool (Bool.and (Nat.beq (idf r) y) (p r)))
;; ---- one settle: the settled debtor's out-edges are unmarked; their creditors are exempt until they
;; are queued (ready) or found waiting
(a/defn hk-xin [d :- Nat, es :- (List EdgeRow), x :- Nat] Bool (tbl-any (hk-sq edge-id (out-dep d) x) es))

;; the combined bundle: chain-to-marks-waiting = chain-to-i14-ordered && marks-waiting [] (no honest hypothesis)
(a/defn chain-to-marks-waiting [w :- World] Bool (Bool.and (chain-to-i14-ordered w) (marks-waiting (List.nil Nat) w)))
