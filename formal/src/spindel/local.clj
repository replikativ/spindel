(ns ^:ansatz/lean spindel.local
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.local."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits]
            [spindel.reach]
            [spindel.retain :refer :all]
            [spindel.rule]
            [spindel.engine :refer :all]
            [spindel.inv]
            [spindel.inv.acyclic]
            [spindel.inv.copier]
            [spindel.inv.i14]
            [spindel.inv.rank]
            [spindel.inv.rank-step]))

(a/load-init!)

(a/defn loc1-task [w :- World, t :- TaskRow] Bool (Bool.or (Bool.not (scope-local w (:owner t))) (:local t)))
(a/defn loc1-run [w :- World, r :- RunRow] Bool (Bool.or (Bool.not (run-of-local w r)) (scope-local w (:scope r))))
(a/defn loc1 [w :- World] Bool (Bool.and (tbl-all (loc1-task w) (:tasks w)) (tbl-all (loc1-run w) (:runs w))))
(a/defn loc2-fork [w :- World, f :- ForkRow] Bool (Bool.not (scope-local w (:owner f))))
(a/defn loc2 [w :- World] Bool (tbl-all (loc2-fork w) (:forks w)))

;; Every edge on a private resource must be credited to an activation of the
;; owning run. Cancelling those activations erases all such edges.
(a/defn resource-waiters-owned [w :- World, rid :- Nat, x :- Nat] Prop
  (forall [e :- EdgeRow]
    (=> (List.Mem e (:edges w)) (= (:debtor e) x)
        (Exists (fn [a :- ActRow]
          (And (List.Mem a (:acts w)) (And (= (:run a) rid) (= (:id a) (:creditor e)))))))))
