(ns ^:ansatz/lean spindel.inv.members.complete
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.members.complete."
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
            [spindel.inv.members.await-post :refer :all]
            [spindel.inv.members.dispatch :refer :all]))

;; ===========================================================================
;; Undo of exemptions after a settle
;; ===========================================================================

;; ---- no current holder: no activation holds a current run of x
(a/defn current-members-nh [w :- World, x :- Nat] Prop
  (forall [a :- ActRow, r :- RunRow] (=> (List.Mem a (:acts w)) (List.Mem r (:runs w)) (= (:id r) (:run a)) (= (:of r) x) (= (tbl-any (current-members-cur (current-members-run-key r)) (:comps w)) true) False)))

;; ===========================================================================
;; The settle invariant bundle J (relative to B, the computations at the settle start)
;; ===========================================================================
(a/defn current-members-J [xm :- (List Nat), B :- (List CompRow), w :- World] Prop
  (And (forall [c :- Nat] (=> (= (tbl-all (hk-sif c) B) true) (= (tbl-all (hk-sif c) (:comps w)) true)))
   (And (forall [c :- Nat] (=> (= (tbl-all (hk-sif c) B) false) (current-members-nh w c)))
   (And (forall [y :- Nat] (=> (= (tbl-has comp-id y (:comps w)) true) (= (current-members-free xm w y) true)))
   (And (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (Or (= (Nat.beq (:kind e) ek-dep) true) (Or (= (tbl-has comp-id (:debtor e) (:comps w)) false) (Or (= (reach-mem (:debtor e) xm) true) (= (current-members-free xm w (:id e)) true))))))
        (forall [y :- Nat] (= (tbl-has comp-id y (:comps w)) (tbl-has comp-id y B))))))))

;; ===========================================================================
;; One settle step
;; ===========================================================================
(a/defn current-members-nsb [cs :- (List CompRow), y :- Nat] Bool (Bool.not (tbl-all (hk-sif y) cs)))
