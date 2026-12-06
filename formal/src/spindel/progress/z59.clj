(ns ^:ansatz/lean spindel.progress.z59
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.progress.z59."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]))

;; ===========================================================================
;; Part A. T11 (Z#59 b): no fired dep edge survives a re-entry
;; ===========================================================================

(a/defn z59-nf [c :- Nat, e :- EdgeRow] Bool (Bool.not (fired-dep-of c e)))
(a/defn z59-le [a :- Nat, i :- Nat, b :- Nat, j :- Nat] Bool
  (Bool.or (Nat.blt a b) (Bool.and (Nat.beq a b) (Nat.ble i j))))
(a/defn z59-ge [e :- EdgeRow, q :- EdgeRow] Bool (z59-le (:at e) (:id e) (:at q) (:id q)))
(a/defn z59-ble-opt [e :- EdgeRow, o :- (Option EdgeRow)] Bool
  (match o none true (some b) (z59-ge e b)))

(a/defn z59-or-not [q :- (=> EdgeRow Bool), P :- (=> EdgeRow Bool), r :- EdgeRow] Bool
  (Bool.or (Bool.not (q r)) (P r)))

;; after the cut, a fired dep edge of c is E's id
(a/defn z59-p1 [c :- Nat, i :- Nat, r :- EdgeRow] Bool (Bool.or (z59-nf c r) (Nat.beq (:id r) i)))

(a/defn z59-armed-on [x :- Nat, y :- Nat, e :- EdgeRow] Bool
  (Bool.and (Bool.and (Nat.beq (:debtor e) x) (Nat.beq (:kind e) ek-dep))
            (Bool.and (Nat.beq (:phase e) ph-armed) (Nat.beq (:creditor e) y))))
