(ns ^:ansatz/lean spindel.inv.members.cascade
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.members.cascade."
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
            [spindel.inv.marks-step :refer :all]
            [spindel.inv.members.bundle :refer :all]
            [spindel.inv.alive-runs :refer :all]
            [spindel.inv.members.fires :refer :all]
            [spindel.inv.members.track-take :refer :all]))

;; ===========================================================================
;; Part A. Edge kinds: every edge is a wait or dep edge, or a host observe edge (creditor 0)
;; ===========================================================================
(a/defn edge-kinds-one [e :- EdgeRow] Bool
  (Bool.or (Nat.beq (:kind e) ek-wait)
   (Bool.or (Nat.beq (:kind e) ek-dep) (Bool.and (Nat.beq (:kind e) ek-observe) (Nat.beq (:creditor e) 0)))))
(a/defn edge-kinds-rest [w :- World] Bool (tbl-all edge-kinds-one (:edges w)))
(a/defn edge-kinds [w :- World] Bool (Bool.and (well-formed w) (edge-kinds-rest w)))

;; ===========================================================================
;; Part B. Freeness monotonicity: w2 is an current-members-fm successor of w when its activations shrink (same run, fewer
;; members), its runs keep their keys and currency is only lost; freeness carries forward
;; ===========================================================================
(a/defn fm-in [m :- (List Nat), y :- Nat] Bool (reach-mem y m))
(a/defn fm-ab [b2 :- ActRow, b :- ActRow] Bool
  (Bool.and (Nat.beq (:run b) (:run b2)) (tbl-all (fm-in (act-contrib b)) (act-contrib b2))))
(a/defn fm-aa [as :- (List ActRow), b2 :- ActRow] Bool (tbl-any (fm-ab b2) as))
(a/defn fm-rr [rs :- (List RunRow), r2 :- RunRow] Bool (tbl-any (current-members-rkq r2) rs))
(a/defn current-members-fm [w :- World, w2 :- World] Prop
  (And (= (tbl-all (fm-aa (:acts w)) (:acts w2)) true)
   (And (= (tbl-all (fm-rr (:runs w)) (:runs w2)) true)
        (forall [k :- CurrentMembersRunKey] (=> (= (tbl-any (current-members-cur k) (:comps w2)) true) (= (tbl-any (current-members-cur k) (:comps w)) true))))))

;; ---- undo of a debtor exemption x: x no computation, free as a member id, and every edge on x is unarmed, a host
;; edge, or its debtor condition holds
(a/defn current-members-dx [cs :- (List CompRow), ts :- (List TaskRow), rs :- (List RunRow), e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:phase e) ph-armed))
   (Bool.or (Bool.and (Bool.not (Nat.beq (:kind e) ek-dep)) (Nat.beq (:creditor e) 0)) (current-members-m cs ts rs e))))

;; ---- fires keep the task and source tables (so a final debtor stays final)
(a/defn current-members-tsq [w :- World, w2 :- World] Prop (And (= (:tasks w2) (:tasks w)) (= (:sources w2) (:sources w))))

;; ---- a fire of y with a final debtor d leaves no armed wait/dep edge with id y and debtor d; the fold over
;; on-task(d) leaves none at all (S: the ids fired so far)
(a/defn current-members-q1 [d :- Nat, e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:debtor e) d))
   (Bool.or (Bool.not (Bool.or (Nat.beq (:kind e) ek-wait) (Nat.beq (:kind e) ek-dep))) (Bool.not (Nat.beq (:phase e) ph-armed)))))
(a/defn current-members-qk [d :- Nat, S :- (List Nat), e :- EdgeRow] Bool (Bool.or (Bool.not (reach-mem (:id e) S)) (current-members-q1 d e)))
(a/defn current-members-qg [d :- Nat, y :- Nat, g :- (=> EdgeRow EdgeRow), e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id e) y)) (current-members-q1 d (g e))))
(a/defn current-members-tt [e :- EdgeRow] Bool true)
(a/defn current-members-dne [d :- Nat, e :- EdgeRow] Bool (Bool.not (Nat.beq (:debtor e) d)))
(a/defn current-members-kobs [e :- EdgeRow] Bool (Nat.beq (:kind e) ek-observe))

;; every run of the input world is exempt from the job condition: the condition holds for any job list
(a/defn gk-all [w :- World, gk :- (List Nat)] (List Nat) (List.append Nat (tbl-ids run-id (:runs w)) gk))
