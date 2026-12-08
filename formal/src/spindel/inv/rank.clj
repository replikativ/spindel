(ns ^:ansatz/lean spindel.inv.rank
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.rank."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]))

(a/defn crank [cs :- (List CompRow), x :- Nat] Nat (match (tbl-find comp-id x cs) none 0 (some c) (:rank c)))

;; ---------------------------------------------------------------------------
;; The worklist invariant

(a/defn covers [w :- World, e :- EdgeRow, j :- RJ] Bool
  (Bool.and (Nat.beq (:node j) (:creditor e)) (Nat.blt (comp-rank w (:debtor e)) (:need j))))
(a/defn pend-ok [w :- World, todo :- (List RJ), e :- EdgeRow] Bool
  (Bool.or (rank-edge-ok w e) (tbl-any (covers w e) todo)))
(a/defn raise-inv [w :- World, todo :- (List RJ)] Bool (tbl-all (pend-ok w todo) (:edges w)))

(a/defn raise-todo [w :- World, j :- RJ, t :- (List RJ)] (List RJ)
  (List.append RJ t (raise-jobs (+ (:need j) 1) (dep-creditors (:edges w) (:node j)))))

(a/defn rank-below [limit :- Nat, c :- CompRow] Bool (Nat.blt (:rank c) limit))
(a/defn rank-layer [w :- World, n :- Nat] Nat (tbl-count (rank-below n) (:comps w)))
