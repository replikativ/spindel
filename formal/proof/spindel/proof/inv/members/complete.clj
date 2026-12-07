(ns ^:ansatz/lean spindel.proof.inv.members.complete
  "T12 complete and settle for the h-mem2 bundle current-members (P11).

  Task half: the task is exempt while its run is made done; its result row is final, so every on-task edge
  fires and the exemption is undone (current-members-complete-task-x).

  Computation half: the completed computation C is exempt from its result row on. One settle (current-members-settle-step)
  runs under the list (d :: NS) ++ Lq, NS the creditors of d's marked out-edges that are not strong (a strong,
  i.e. running, creditor is never exempt: its holders' member facts would be lost). A delivered dep edge is
  re-armed, so the fact kept for a processed edge is that its id is free (current-members-se-fold). Exemptions are undone
  by current-members-undo2 / current-members-dis from: no current holder (current-members-nh), freeness, and per edge the debtor condition or a
  free id. The bundle current-members-J carries the facts that are stable along the frame current-members-fm. The loop empties the
  queue (current-members-settle-loop), then complete-body by cases, complete-raw and T12 (current-members-t12-complete; the result tag is
  ok or err, the step's guard)."
  (:require [ansatz.core :as a]
            [spindel.inv.members.complete :refer :all]
            [spindel.proof.pres.tree :as tree]
            [spindel.state :refer :all]
            [spindel.proof.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.proof.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.proof.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.proof.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.proof.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.proof.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.proof.engine :refer :all]
            [spindel.inv.rank :refer :all]
            [spindel.proof.inv.rank :refer :all]
            [spindel.inv.rank-step :refer :all]
            [spindel.proof.inv.rank-step :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.proof.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.proof.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.proof.inv :refer :all]
            [spindel.proof.pres.part :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.proof.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.proof.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.proof.inv.base :refer :all]
            [spindel.inv.comp-facts :refer :all]
            [spindel.proof.inv.comp-facts :refer :all]
            [spindel.inv.i10 :refer :all]
            [spindel.proof.inv.i10 :refer :all]
            [spindel.inv.alive-runs :refer :all]
            [spindel.proof.inv.alive-runs :refer :all]
            [spindel.inv.marks-step :refer :all]
            [spindel.proof.inv.marks-step :refer :all]
            [spindel.inv.marks :refer :all]
            [spindel.proof.inv.marks :refer :all]
            [spindel.inv.members.bundle :refer :all]
            [spindel.proof.inv.members.bundle :refer :all]
            [spindel.inv.members.track-take :refer :all]
            [spindel.proof.inv.members.track-take :refer :all]
            [spindel.inv.members.cascade :refer :all]
            [spindel.proof.inv.members.cascade :refer :all]
            [spindel.inv.members.base :refer :all]
            [spindel.proof.inv.members.base :refer :all]
            [spindel.proof.inv.members.react :refer :all]
            [spindel.proof.inv.members.await-prep :refer :all]
            [spindel.inv.i5 :refer :all]
            [spindel.proof.inv.i5 :refer :all]
            [spindel.inv.i8 :refer :all]
            [spindel.proof.inv.i8 :refer :all]
            [spindel.inv.i1-runs :refer :all]
            [spindel.proof.inv.i1-runs :refer :all]
            [spindel.inv.members.fires :refer :all]
            [spindel.proof.inv.members.fires :refer :all]
            [spindel.inv.members.await-wire :refer :all]
            [spindel.proof.inv.members.await-wire :refer :all]
            [spindel.progress.l5 :refer :all]
            [spindel.proof.progress.l5 :refer :all]
            [spindel.inv.members.await-fill :refer :all]
            [spindel.proof.inv.members.await-fill :refer :all]
            [spindel.inv.members.await-post :refer :all]
            [spindel.proof.inv.members.await-post :refer :all]
            [spindel.proof.inv.members.await-guard :refer :all]
            [spindel.proof.inv.members.await-raw :refer :all]
            [spindel.inv.members.dispatch :refer :all]
            [spindel.proof.inv.members.dispatch :refer :all]
            [spindel.proof.inv.members.raw-lifts :refer :all]))

;; ---- the task half: a task's result row is final, so its on-task edges all fire and its exemption is undone
(a/theorem current-members-trr-final [w :- World, k :- Nat, t :- TaskRow, res :- RunResult]
  (=> (= (well-formed w) true) (= (task-find w k) (Option.some TaskRow t)) (= (Nat.beq (:tag res) res-none) false)
      (= (deb-final (task-upd w k (task-result-row res)) k) true))
  (intros hs ht hn)
  (have th := (tbl-find-has TaskRow task-id k t (:tasks w) ht))
  (have e1 (= (source-find (task-upd w k (task-result-row res)) k) (source-find w k))) (rfl)
  (have e2 (= (task-find (task-upd w k (task-result-row res)) k) (Option.some TaskRow (task-result-row res t))))
  (exact (tbl-find-upd-same TaskRow task-id k (task-result-row res) (task-result-row-id res) (:tasks w) t ht))
  (have tg (= (Nat.beq (:tag (:result (task-result-row res t))) res-none) false)) (exact hn)
  (cases hsf (source-find w k))
  (case [some s]
    (have sh := (tbl-find-has SourceRow source-id k s (:sources w) hsf))
    (have z := (current-members-source-not-task w k hs sh)) (rw [th] at z) (cases z))
  (case [none] (simp only [deb-final e1 hsf e2 tg Bool.not_false])))
(a/theorem current-members-tsq-cancel-res [w :- World, r :- RunRow] (current-members-tsq w (cancel-res w r))
  (exact (And.intro (fold-tasks res-cancel (fn [w2 :- World, x2 :- Nat] (Eq.refl (:tasks w2))) (:resources r) w)
                    (fold-sources res-cancel (fn [w2 :- World, x2 :- Nat] (Eq.refl (:sources w2))) (:resources r) w))))
(a/theorem current-members-complete-task-x [xm :- (List Nat), w :- World, r :- RunRow, t0 :- TaskRow, res :- RunResult]
  (=> (= (comp-find w (:of r)) (Option.none CompRow)) (= (task-find w (:of r)) (Option.some TaskRow t0))
      (= (Nat.beq (:tag res) res-none) false) (= (current-members-free xm w (:of r)) true) (= (edge-kinds w) true) (= (current-members (List.cons Nat (:of r) xm) w) true)
      (= (current-members xm (:world (complete-task w r (:of r) res))) true))
  (intros hc ht hn fr0 he h)
  (have hs := (current-members-well-formed _ w h))
  (have hs1 := (well-formed-task-upd w (:of r) (task-result-row res) (task-result-row-id res) hs))
  (have hs2 := (well-formed-cancel-res (task-upd w (:of r) (task-result-row res)) r hs1))
  (have H7 := (current-members-nat-fold (List.cons Nat (:of r) xm) (fire-edge res) (current-members-fire-edge (List.cons Nat (:of r) xm) res) (tbl-scan edge-id (on-task (:of r)) (:edges w)) (cancel-res (task-upd w (:of r) (task-result-row res)) r)
                (current-members-cancel-res (List.cons Nat (:of r) xm) (task-upd w (:of r) (task-result-row res)) r (current-members-task-upd-m (List.cons Nat (:of r) xm) w (:of r) (task-result-row res) (task-result-row-id res)
                  (fn [q :- TaskRow] (Eq.refl (:run q))) h))))
  (have hcx (= (tbl-has comp-id (:of r) (:comps (nat-fold (fire-edge res) (cancel-res (task-upd w (:of r) (task-result-row res)) r) (tbl-scan edge-id (on-task (:of r)) (:edges w))))) false))
  (rw [hk-fold-fire-has]) (rw [hk-comps-cancel-res])
  (exact (tbl-find-none-has CompRow comp-id (:of r) (:comps w) hc))
  (have hfr := (fm-free xm w (nat-fold (fire-edge res) (cancel-res (task-upd w (:of r) (task-result-row res)) r) (tbl-scan edge-id (on-task (:of r)) (:edges w))) (:of r)
                 (fm-trans _ _ _ (fm-task-upd w (:of r) (task-result-row res)) (fm-trans _ _ _ (fm-cancel-res (task-upd w (:of r) (task-result-row res)) r) (fm-fire-fold res (tbl-scan edge-id (on-task (:of r)) (:edges w)) (cancel-res (task-upd w (:of r) (task-result-row res)) r)))) fr0))
  (have eE (= (:edges (cancel-res (task-upd w (:of r) (task-result-row res)) r)) (:edges w))) (exact (edges-res-fold (:resources r) (task-upd w (:of r) (task-result-row res))))
  (have hd1 := (current-members-trr-final w (:of r) t0 res hs ht hn))
  (have hd2 (= (deb-final (cancel-res (task-upd w (:of r) (task-result-row res)) r) (:of r)) true)) (exact (Eq.trans (tsq-final (task-upd w (:of r) (task-result-row res)) (cancel-res (task-upd w (:of r) (task-result-row res)) r) (:of r) (current-members-tsq-cancel-res (task-upd w (:of r) (task-result-row res)) r)) hd1))
  (have A6 := (qk-fold res (:of r) (tbl-scan edge-id (on-task (:of r)) (:edges w)) (cancel-res (task-upd w (:of r) (task-result-row res)) r) (List.nil Nat) hs2 hd2 (qk-nil (:of r) _)))
  (have B6 := (ek-nat-fold (fire-edge res) (ek-fire-edge res) (tbl-scan edge-id (on-task (:of r)) (:edges w)) (cancel-res (task-upd w (:of r) (task-result-row res)) r)))
  (simp only [hk-ek] at B6)
  (have C6 (= (tbl-all (current-members-q1 (:of r)) (:edges (nat-fold (fire-edge res) (cancel-res (task-upd w (:of r) (task-result-row res)) r) (tbl-scan edge-id (on-task (:of r)) (:edges w))))) true))
  (apply all-of-mem) (intros e me)
  (cases hq (current-members-q1 (:of r) e))
  (case [true] (rfl))
  (case [false]
    (have hq2 := hq)
    (simp only [current-members-q1 Bool.or_eq_false_iff] at hq2)
    (have de := (bnot-false _ (And.left hq2)))
    (have kd := (bnot-false _ (And.left (And.right hq2))))
    (have tb := (tbl-all-mem EdgeRow _ e _ B6 me))
    (simp only [hk-back] at tb)
    (apply (any-elim EdgeRow (hk-kk e) _ _ tb))
    (intros e0 m0 k0)
    (rw [eE] at m0)
    (simp only [hk-kk Bool.and_eq_true] at k0)
    (have i0 := (Nat.eq_of_beq_eq_true (And.left k0)))
    (have j0 := (Nat.eq_of_beq_eq_true (And.left (And.right k0))))
    (have d0 := (Nat.eq_of_beq_eq_true (And.left (And.right (And.right (And.right k0))))))
    (have ot (= (on-task (:of r) e0) true))
    (simp only [on-task]) (rw [d0 j0]) (rw [(Nat.eq_of_beq_eq_true de)])
    (simp only [Nat.beq_refl Bool.true_and]) (simp only [Bool.or_eq_true] at kd) (simp only [Bool.or_eq_true]) (exact (Or.inl kd))
    (have ml := (scan-mem EdgeRow edge-id (on-task (:of r)) e0 _ m0 ot))
    (have ml2 (= (reach-mem (:id e) (List.append Nat (tbl-scan edge-id (on-task (:of r)) (:edges w)) (List.nil Nat))) true))
    (rw [reach-mem-append]) (rw [← i0]) (simp only [edge-id] at ml) (simp only [ml Bool.true_or])
    (have qk := (tbl-all-mem EdgeRow _ e _ A6 me))
    (simp only [current-members-qk ml2 hq Bool.not_true Bool.false_or] at qk) (cases qk))
  (have E7 := (edge-kinds-nat-fold (fire-edge res) (edge-kinds-fire-edge res) (tbl-scan edge-id (on-task (:of r)) (:edges w)) (cancel-res (task-upd w (:of r) (task-result-row res)) r)
                (edge-kinds-cancel-res (task-upd w (:of r) (task-result-row res)) r (edge-kinds-task-upd w (:of r) (task-result-row res) (task-result-row-id res) he))))
  (have hdx (forall [e :- EdgeRow] (=> (List.Mem e (:edges (nat-fold (fire-edge res) (cancel-res (task-upd w (:of r) (task-result-row res)) r) (tbl-scan edge-id (on-task (:of r)) (:edges w))))) (= (:debtor e) (:of r))
                                       (= (current-members-dx (:comps (nat-fold (fire-edge res) (cancel-res (task-upd w (:of r) (task-result-row res)) r) (tbl-scan edge-id (on-task (:of r)) (:edges w)))) (:tasks (nat-fold (fire-edge res) (cancel-res (task-upd w (:of r) (task-result-row res)) r) (tbl-scan edge-id (on-task (:of r)) (:edges w)))) (:runs (nat-fold (fire-edge res) (cancel-res (task-upd w (:of r) (task-result-row res)) r) (tbl-scan edge-id (on-task (:of r)) (:edges w)))) e) true))))
  (intros e me de)
  (exact (current-members-dx-of _ _ _ (:of r) e de (tbl-all-mem EdgeRow _ e _ (edge-kinds-rest-of _ E7) me) (tbl-all-mem EdgeRow _ e _ C6 me)))
  (simp only [complete-task])
  (exact (current-members-intro xm _ (current-members-well-formed _ _ H7) (current-members-undo-d xm _ (:of r) hcx hdx (current-members-well-formed _ _ H7) hfr (current-members-rest-of _ _ H7)))))

;; ===========================================================================
;; The computation half: settle. A delivered dep edge is re-armed (dep-consumed), so the fact tracked for a
;; processed edge is "its id is free" (no obligated activation has it as a contributing member).
;; ===========================================================================

;; ---- after a fire, the fired dep edge's id is free
(a/theorem current-members-free-inval [xm :- (List Nat), w :- World, e :- EdgeRow]
  (=> (List.Mem e (:edges w)) (= (Nat.beq (:kind e) ek-dep) true) (= (current-members-rest xm w) true)
      (= (current-members-free xm (invalidate w e) (:id e)) true))
  (intros me hk hr)
  (show (= (current-members-free xm (edge-upd (comp-upd w (:creditor e) comp-inc-epoch) (:id e) (edge-set-phase ph-fired)) (:id e)) true))
  (rw [current-members-free-edge-upd]) (exact (current-members-free-inc xm w e hr me hk)))
(a/theorem current-members-free-deliver [xm :- (List Nat), w :- World, e :- EdgeRow, a :- ActRow]
  (=> (List.Mem a (:acts w)) (= (current-members-freeb xm w (:id e) (:id a)) true)
      (= (current-members-free xm (deliver-dep w e a) (:id e)) true))
  (intros ma fb0)
  (cases hd (deb-final w (:debtor e)))
  (case [false]
    (simp only [deliver-dep dep-consumed hd])
    (have fb1 := (current-members-freeb-frame xm w (edge-upd w (:id e) (edge-rearm (deb-value w (:debtor e)) (deb-version w (:debtor e)))) (:id e) (:id a)
                   (Eq.refl (:acts w)) (Eq.refl (:runs w))
                   (fn [k :- CurrentMembersRunKey, q :- (= (tbl-any (current-members-cur k) (:comps w)) true)] q) fb0))
    (have ma1 (List.Mem a (:acts (edge-upd w (:id e) (edge-rearm (deb-value w (:debtor e)) (deb-version w (:debtor e))))))) (exact ma)
    (exact (current-members-free-fill xm (edge-upd w (:id e) (edge-rearm (deb-value w (:debtor e)) (deb-version w (:debtor e)))) a (:id e) (deb-result w (:debtor e)) ma1 fb1)))
  (case [true]
    (simp only [deliver-dep dep-consumed hd])
    (have hcb (forall [k :- CurrentMembersRunKey] (=> (= (tbl-any (current-members-cur k) (:comps (remove-edge w (:id e)))) true) (= (tbl-any (current-members-cur k) (:comps w)) true))))
    (intros k q) (exact (current-members-cur-remove-edge w (:id e) k q))
    (have fb1 := (current-members-freeb-frame xm w (remove-edge w (:id e)) (:id e) (:id a) (current-members-acts-remove-edge w (:id e)) (runs-remove-edge w (:id e)) hcb fb0))
    (have ma1 (List.Mem a (:acts (remove-edge w (:id e))))) (rw [current-members-acts-remove-edge]) (exact ma)
    (exact (current-members-free-fill xm (remove-edge w (:id e)) a (:id e) (deb-result w (:debtor e)) ma1 fb1))))
(a/theorem current-members-free-fire-dep [xm :- (List Nat), w :- World, e :- EdgeRow]
  (=> (= (edge-find w (:id e)) (Option.some EdgeRow e)) (= (Nat.beq (:kind e) ek-dep) true) (= (current-members xm w) true)
      (= (current-members-free xm (fire-dep w e) (:id e)) true))
  (intros hf hk h)
  (have me := (tbl-find-mem EdgeRow edge-id (:id e) e (:edges w) hf))
  (have hr := (current-members-rest-of xm w h))
  (cases ha (act-with-member (:id e) (:acts w)))
  (case [none] (simp only [fire-dep ha]) (exact (current-members-free-inval xm w e me hk hr)))
  (case [some a]
    (cases hc (Bool.and (run-current-of w (:run a) (:creditor e)) (deb-avail w (:debtor e))))
    (case [false] (simp only [fire-dep ha hc]) (exact (current-members-free-inval xm w e me hk hr)))
    (case [true]
      (simp only [fire-dep ha hc])
      (exact (current-members-free-deliver xm w e a (act-with-member-mem (:id e) (:acts w) a ha) (current-members-freeb-of xm w e a hr me ha))))))

;; ---- a dep edge that is not (armed and member-current) is free: an obligated activation's member edge is
;; armed, its creditor the run's computation, the activation the first with this member, the run current
(a/theorem current-members-free-nmc [xm :- (List Nat), w :- World, e :- EdgeRow]
  (=> (= (edge-find w (:id e)) (Option.some EdgeRow e)) (= (Nat.beq (:kind e) ek-dep) true) (= (current-members xm w) true)
      (= (Bool.and (Nat.beq (:phase e) ph-armed) (member-current w e)) false)
      (= (current-members-free xm w (:id e)) true))
  (intros hf hk h hn)
  (have me := (tbl-find-mem EdgeRow edge-id (:id e) e (:edges w) hf))
  (have hs := (current-members-well-formed xm w h))
  (have hr := (current-members-rest-of xm w h))
  (apply (current-members-free-by xm w (:id e)))
  (intros b r mb mr ir hxo hcur hmem hxx)
  (have u := (current-members-r-use xm w b r hr mb mr ir))
  (have ob := (And.right u))
  (have hxok (= (reach-mem (:of (current-members-run-key r)) xm) false)) (exact hxo)
  (simp only [current-members-ob hxok hcur Bool.not_true Bool.false_or Bool.and_eq_true] at ob)
  (have hx := (tbl-all-mem Nat _ (:id e) (act-contrib b) (And.right ob) (Iff.mp (reach-mem-iff (:id e) (act-contrib b)) hmem)))
  (simp only [current-members-x hxx Bool.false_or Bool.and_eq_true] at hx)
  (have ek := (tbl-all-mem EdgeRow _ e (:edges w) (And.right hx) me))
  (simp only [current-members-eok Nat.beq_refl Bool.not_true Bool.false_or Bool.and_eq_true] at ek)
  (have sk := (And.left ek))
  (simp only [current-members-s Bool.and_eq_true] at sk)
  (have arm := (And.left sk))
  (have cr := (And.left (And.right sk)))
  (simp only [hk Bool.not_true Bool.false_or] at cr)
  (have fst := (And.right (And.right (And.right sk))))
  (cases ha (act-with-member (:id e) (:acts w)))
  (case [none] (simp only [ha opt-test] at fst) (cases fst))
  (case [some a1]
    (simp only [ha opt-test current-members-first] at fst)
    (have m1 := (act-with-member-mem (:id e) (:acts w) a1 ha))
    (have ua := (uniq-all ActRow act-id (fn [q :- ActRow] (Nat.beq (:run q) (:run b))) b (:acts w) (current-members-acts-nodup w hs) mb (Nat.beq_refl (:run b))))
    (have u1 := (tbl-all-mem ActRow _ a1 (:acts w) ua m1))
    (have fst2 (= (Nat.beq (act-id a1) (act-id b)) true)) (exact fst)
    (simp only [same-id-then fst2 Bool.not_true Bool.false_or] at u1)
    (have ra (= (:run a1) (:id r))) (exact (Eq.trans (Nat.eq_of_beq_eq_true u1) (Eq.symm ir)))
    (have rc := (current-members-cur-run-current xm w b r hs hr mb mr ir hcur))
    (have mc (= (member-current w e) true))
    (simp only [member-current ha run-current-of]) (rw [ra])
    (cases hq (run-find w (:id r)))
    (case [none]
      (have z := (tbl-find-none-has RunRow run-id (:id r) (:runs w) hq))
      (have z2 := (has-of-mem RunRow run-id r (:runs w) mr))
      (have z3 (= (tbl-has run-id (:id r) (:runs w)) true)) (exact z2)
      (rw [z] at z3) (cases z3))
    (case [some r2]
      (have p2 := (find-run-mem w (:id r) r2 hq))
      (have ur := (uniq-all RunRow run-id (fn [q :- RunRow] (Nat.beq (:of q) (:of r))) r (:runs w) (runs-nodup w hs) mr (Nat.beq_refl (:of r))))
      (have u2 := (tbl-all-mem RunRow _ r2 (:runs w) ur (And.left p2)))
      (have i2 (= (Nat.beq (run-id r2) (run-id r)) true)) (show (= (Nat.beq (:id r2) (:id r)) true)) (rw [(And.right p2)]) (exact (Nat.beq_refl _))
      (simp only [same-id-then i2 Bool.not_true Bool.false_or] at u2)
      (have o2 (= (Nat.beq (:of r2) (:creditor e)) true))
      (rw [(Nat.eq_of_beq_eq_true u2)]) (rw [beq-comm]) (exact cr)
      (simp only [o2 rc Bool.and_self]))
    (rw [arm mc] at hn) (cases hn)))

;; ---- the frame current-members-fm through a settle
(a/theorem current-members-fm-unmark [w :- World, x :- Nat] (current-members-fm w (unmark-edge w x))
  (cases hf (edge-find w x))
  (case [none] (simp only [unmark-edge hf]) (exact (fm-refl w)))
  (case [some e]
    (cases hm (:marked e))
    (case [false] (simp only [unmark-edge hf hm]) (exact (fm-refl w)))
    (case [true]
      (simp only [unmark-edge hf hm])
      (exact (fm-trans _ _ _ (fm-edge-upd w x (edge-set-marked false))
               (fm-comp-upd (edge-upd w x (edge-set-marked false)) (:creditor e) comp-dec-pending comp-dec-pending-id
                 (fn [c :- CompRow] (Nat.le_refl (:epoch c)))))))))
(a/theorem current-members-fm-settle-fire [ver :- Nat, w :- World, e :- EdgeRow] (current-members-fm w (settle-fire ver w e))
  (cases hp (Nat.beq (:phase e) ph-armed))
  (case [false] (simp only [settle-fire hp]) (exact (fm-refl w)))
  (case [true]
    (cases hc (Bool.or (edge-behind ver e) (member-current w e)))
    (case [false] (simp only [settle-fire hp hc]) (exact (fm-refl w)))
    (case [true] (simp only [settle-fire hp hc]) (exact (fm-fire-dep w e)))))
(a/theorem current-members-fm-settle-edge [ch :- Bool, ver :- Nat, w :- World, x :- Nat] (current-members-fm w (settle-edge ch ver w x))
  (cases hf (edge-find w x))
  (case [none] (simp only [settle-edge hf]) (exact (fm-refl w)))
  (case [some e]
    (have se := (settle-edge-eq ch ver w x e hf)) (simp only [se])
    (exact (fm-trans _ _ _ (current-members-fm-settle-fire ver w e) (current-members-fm-unmark (settle-fire ver w e) x)))))
(a/theorem current-members-fm-settle-one [w :- World, d :- Nat, ch :- Bool] (current-members-fm w (settle-one w d ch))
  (simp only [settle-one settle-host])
  (exact (fm-trans _ _ _ (fm-nat-fold (settle-edge ch (deb-version w d)) (current-members-fm-settle-edge ch (deb-version w d)) (tbl-scan edge-id (out-dep d) (:edges w)) w)
           (fm-fire-fold _ _ _))))

;; ---- strong is closed under the row edits of a settle
(a/theorem current-members-sif-inc [d :- Nat, c :- CompRow] (=> (= (hk-sif d c) true) (= (hk-sif d (comp-inc-epoch c)) true))
  (intro h)
  (cases hi (Nat.beq (:id c) d))
  (case [false] (have i2 (= (Nat.beq (:id (comp-inc-epoch c)) d) false)) (exact hi) (simp only [hk-sif i2 Bool.not_false Bool.true_or]))
  (case [true]
    (have i2 (= (Nat.beq (:id (comp-inc-epoch c)) d) true)) (exact hi)
    (simp only [hk-sif hi Bool.not_true Bool.false_or hk-strong Bool.or_eq_true] at h)
    (simp only [hk-sif i2 Bool.not_true Bool.false_or hk-strong Bool.or_eq_true])
    (cases h)
    (case [inl z] (apply Or.inl) (exact z))
    (case [inr z]
      (apply Or.inr)
      (have l := (comp-facts-lt-of _ _ z))
      (apply comp-facts-blt-of) (omega))))
(a/theorem current-members-sif-dec [d :- Nat, c :- CompRow] (=> (= (hk-sif d c) true) (= (hk-sif d (comp-dec-pending c)) true))
  (intro h) (exact h))
(a/theorem current-members-sif-setp [d :- Nat, c :- CompRow, n :- Nat] (=> (= (hk-sif d c) true) (= (hk-sif d (comp-set-pending n c)) true))
  (intro h) (exact h))
(a/theorem current-members-sif-settle-fire [d :- Nat, ver :- Nat, w :- World, e :- EdgeRow]
  (=> (= (tbl-all (hk-sif d) (:comps w)) true) (= (tbl-all (hk-sif d) (:comps (settle-fire ver w e))) true))
  (intro h)
  (cases hp (Nat.beq (:phase e) ph-armed))
  (case [false] (simp only [settle-fire hp]) (exact h))
  (case [true]
    (cases hc (Bool.or (edge-behind ver e) (member-current w e)))
    (case [false] (simp only [settle-fire hp hc]) (exact h))
    (case [true] (simp only [settle-fire hp hc]) (exact (hk-cs-fire-dep (hk-sif d) (current-members-sif-inc d) (current-members-sif-dec d) (current-members-sif-setp d) w e h)))))

;; ---- one settle-edge keeps current-members (the unmarked creditor is safe) and leaves the edge's id free
(a/theorem current-members-settle-edge [xm :- (List Nat), ch :- Bool, ver :- Nat, w :- World, x :- Nat]
  (=> (forall [e :- EdgeRow] (=> (= (edge-find w x) (Option.some EdgeRow e)) (= (Nat.beq (:kind e) ek-dep) true)))
      (forall [e :- EdgeRow, e2 :- EdgeRow] (=> (= (edge-find w x) (Option.some EdgeRow e)) (= (edge-find (settle-fire ver w e) x) (Option.some EdgeRow e2))
                                               (= (:marked e2) true) (= (hk-safe xm (:comps (settle-fire ver w e)) (:creditor e2)) true)))
      (= (current-members xm w) true) (= (current-members xm (settle-edge ch ver w x)) true))
  (intros hkind hsafe h)
  (cases hf (edge-find w x))
  (case [none] (simp only [settle-edge hf]) (exact h))
  (case [some e]
    (have se := (settle-edge-eq ch ver w x e hf)) (simp only [se])
    (have ie (= (:id e) x)) (exact (tbl-find-id EdgeRow edge-id x e (:edges w) hf))
    (have hf2 (= (edge-find w (:id e)) (Option.some EdgeRow e))) (rw [ie]) (exact hf)
    (have h1 (= (current-members xm (settle-fire ver w e)) true))
    (cases hp (Nat.beq (:phase e) ph-armed))
    (case [false] (simp only [settle-fire hp]) (exact h))
    (case [true]
      (cases hc (Bool.or (edge-behind ver e) (member-current w e)))
      (case [false] (simp only [settle-fire hp hc]) (exact h))
      (case [true] (simp only [settle-fire hp hc]) (exact (current-members-fire-dep xm w e hf2 (hkind e hf) h))))
    (have hu (forall [e2 :- EdgeRow] (=> (= (edge-find (settle-fire ver w e) x) (Option.some EdgeRow e2)) (= (:marked e2) true)
                                         (= (hk-safe xm (:comps (settle-fire ver w e)) (:creditor e2)) true))))
    (intros e2 q1 q2) (exact (hsafe e e2 hf q1 q2))
    (exact (current-members-unmark-edge xm (settle-fire ver w e) x hu h1))))
(a/theorem current-members-settle-edge-free [xm :- (List Nat), ch :- Bool, ver :- Nat, w :- World, x :- Nat]
  (=> (forall [e :- EdgeRow] (=> (= (edge-find w x) (Option.some EdgeRow e)) (= (Nat.beq (:kind e) ek-dep) true)))
      (= (current-members xm w) true) (= (current-members-free xm (settle-edge ch ver w x) x) true))
  (intros hkind h)
  (cases hf (edge-find w x))
  (case [none]
    (simp only [settle-edge hf])
    (exact (current-members-free-noedge xm w x (current-members-rest-of xm w h) (tbl-find-none-has EdgeRow edge-id x (:edges w) hf))))
  (case [some e]
    (have se := (settle-edge-eq ch ver w x e hf)) (simp only [se])
    (have ie (= (:id e) x)) (exact (tbl-find-id EdgeRow edge-id x e (:edges w) hf))
    (have hf2 (= (edge-find w (:id e)) (Option.some EdgeRow e))) (rw [ie]) (exact hf)
    (have hk := (hkind e hf))
    (have f1 (= (current-members-free xm (settle-fire ver w e) (:id e)) true))
    (cases hp (Nat.beq (:phase e) ph-armed))
    (case [false]
      (simp only [settle-fire hp])
      (have hn (= (Bool.and (Nat.beq (:phase e) ph-armed) (member-current w e)) false)) (simp only [hp Bool.false_and])
      (exact (current-members-free-nmc xm w e hf2 hk h hn)))
    (case [true]
      (cases hc (Bool.or (edge-behind ver e) (member-current w e)))
      (case [false]
        (simp only [settle-fire hp hc])
        (have hc2 := hc) (simp only [Bool.or_eq_false_iff] at hc2)
        (have hn (= (Bool.and (Nat.beq (:phase e) ph-armed) (member-current w e)) false)) (simp only [(And.right hc2) Bool.and_false])
        (exact (current-members-free-nmc xm w e hf2 hk h hn)))
      (case [true] (simp only [settle-fire hp hc]) (exact (current-members-free-fire-dep xm w e hf2 hk h))))
    (rw [ie] at f1)
    (exact (fm-free xm (settle-fire ver w e) (unmark-edge (settle-fire ver w e) x) x (current-members-fm-unmark (settle-fire ver w e) x) f1))))

;; ---- an edge found under a scanned id is a dep edge on d
(a/theorem current-members-xin-kind [W :- World, Wk :- World, x :- Nat, d :- Nat, e :- EdgeRow]
  (=> (= (nat-nodup (tbl-ids edge-id (:edges W))) true) (= (hk-ek (:edges W) (:edges Wk)) true) (= (hk-xin d (:edges W) x) true)
      (= (edge-find Wk x) (Option.some EdgeRow e))
      (And (= (Nat.beq (:kind e) ek-dep) true) (= (:debtor e) d)))
  (intros hn hek hx hf)
  (have me := (tbl-find-mem EdgeRow edge-id x e (:edges Wk) hf))
  (have ie (= (:id e) x)) (exact (tbl-find-id EdgeRow edge-id x e (:edges Wk) hf))
  (simp only [hk-ek] at hek)
  (have b := (tbl-all-mem EdgeRow (hk-back (:edges W)) e (:edges Wk) hek me))
  (simp only [hk-back] at b)
  (apply (any-elim EdgeRow (hk-kk e) _ (:edges W) b))
  (intros e1 m1 k1)
  (simp only [hk-kk Bool.and_eq_true] at k1)
  (have i1 := (Nat.eq_of_beq_eq_true (And.left k1)))
  (have kd1 := (Nat.eq_of_beq_eq_true (And.left (And.right k1))))
  (have d1 := (Nat.eq_of_beq_eq_true (And.left (And.right (And.right (And.right k1))))))
  (simp only [hk-xin] at hx)
  (apply (any-elim EdgeRow (hk-sq edge-id (out-dep d) x) _ (:edges W) hx))
  (intros e2 m2 h2)
  (simp only [hk-sq Bool.and_eq_true] at h2)
  (have u := (uniq-all EdgeRow edge-id (out-dep d) e2 (:edges W) hn m2 (And.right h2)))
  (have ur := (tbl-all-mem EdgeRow _ e1 (:edges W) u m1))
  (have i2 (= (:id e2) x)) (exact (Nat.eq_of_beq_eq_true (And.left h2)))
  (have i3 (= (Nat.beq (edge-id e1) (edge-id e2)) true))
  (show (= (Nat.beq (:id e1) (:id e2)) true)) (rw [i1]) (rw [ie]) (rw [i2]) (exact (Nat.beq_refl _))
  (simp only [same-id-then i3 Bool.not_true Bool.false_or] at ur)
  (simp only [out-dep Bool.and_eq_true] at ur)
  (apply And.intro)
  (rw [← kd1]) (exact (And.left ur))
  (rw [← d1]) (exact (Nat.eq_of_beq_eq_true (And.right ur))))

;; ---- the fold over d's out-dep edges: current-members under a list Lst holding d and every creditor of a marked out-edge
;; that is not strong at the start W; every processed edge id ends free
(a/theorem current-members-se-step [ch :- Bool, ver :- Nat, d :- Nat, Lst :- (List Nat), W :- World, Wk :- World, y :- Nat]
  (=> (= (nat-nodup (tbl-ids edge-id (:edges W))) true) (= (hk-ek (:edges W) (:edges Wk)) true)
      (= (hk-xin d (:edges W) y) true) (= (reach-mem d Lst) true)
      (forall [c :- Nat] (=> (= (reach-mem c (tbl-scan edge-cred (out-marked d) (:edges W))) true)
                             (Or (= (reach-mem c Lst) true) (= (tbl-all (hk-sif c) (:comps W)) true))))
      (forall [c :- Nat] (=> (= (tbl-all (hk-sif c) (:comps W)) true) (= (tbl-all (hk-sif c) (:comps Wk)) true)))
      (= (current-members Lst Wk) true)
      (And (= (current-members Lst (settle-edge ch ver Wk y)) true) (= (current-members-free Lst (settle-edge ch ver Wk y) y) true)))
  (intros hn hek hx hd hps hsf h)
  (have hkind (forall [e :- EdgeRow] (=> (= (edge-find Wk y) (Option.some EdgeRow e)) (= (Nat.beq (:kind e) ek-dep) true))))
  (intros e hf) (exact (And.left (current-members-xin-kind W Wk y d e hn hek hx hf)))
  (have hsafe (forall [e :- EdgeRow, e2 :- EdgeRow]
                (=> (= (edge-find Wk y) (Option.some EdgeRow e)) (= (edge-find (settle-fire ver Wk e) y) (Option.some EdgeRow e2))
                    (= (:marked e2) true) (= (hk-safe Lst (:comps (settle-fire ver Wk e)) (:creditor e2)) true))))
  (intros e e2 hf hf3 hm)
  (have ek1 := (hk-ek-trans _ _ _ hek (ek-settle-fire ver Wk e)))
  (have z := (hk-unm-safe (List.nil Nat) W (settle-fire ver Wk e) y d e2 hn ek1 hx hf3 hm))
  (simp only [hk-safe Bool.or_eq_true] at z) (simp only [hk-safe Bool.or_eq_true])
  (cases z)
  (case [inr s] (exact (Or.inr s)))
  (case [inl m]
    (rw [reach-mem-append] at m)
    (have empty (= (reach-mem (:creditor e2) (List.nil Nat)) false)) (rfl)
    (simp only [reach-mem-cons empty Bool.or_false Bool.or_eq_true] at m)
    (cases m)
    (case [inl q] (rw [(Nat.eq_of_beq_eq_true q)]) (exact (Or.inl hd)))
    (case [inr q]
      (have o := (hps (:creditor e2) q))
      (cases o)
      (case [inl o1] (exact (Or.inl o1)))
      (case [inr o1] (exact (Or.inr (current-members-sif-settle-fire (:creditor e2) ver Wk e (hsf (:creditor e2) o1)))))))
  (exact (And.intro (current-members-settle-edge Lst ch ver Wk y hkind hsafe h) (current-members-settle-edge-free Lst ch ver Wk y hkind h))))
(a/theorem current-members-sif-step [ch :- Bool, ver :- Nat, W :- World, Wk :- World, y :- Nat]
  (=> (forall [c :- Nat] (=> (= (tbl-all (hk-sif c) (:comps W)) true) (= (tbl-all (hk-sif c) (:comps Wk)) true)))
      (forall [c :- Nat] (=> (= (tbl-all (hk-sif c) (:comps W)) true) (= (tbl-all (hk-sif c) (:comps (settle-edge ch ver Wk y))) true))))
  (intros hsf c s)
  (exact (hk-cs-settle-edge (hk-sif c) (current-members-sif-inc c) (current-members-sif-dec c) (current-members-sif-setp c) ch ver Wk y (hsf c s))))
(a/theorem current-members-free-step [Lst :- (List Nat), ch :- Bool, ver :- Nat, Wk :- World, y :- Nat, P :- (List Nat)]
  (=> (forall [x :- Nat] (=> (= (reach-mem x P) true) (= (current-members-free Lst Wk x) true)))
      (= (current-members-free Lst (settle-edge ch ver Wk y) y) true)
      (forall [x :- Nat] (=> (= (reach-mem x (List.cons Nat y P)) true) (= (current-members-free Lst (settle-edge ch ver Wk y) x) true))))
  (intros hP fr x hx2)
  (simp only [reach-mem-cons Bool.or_eq_true] at hx2)
  (cases hx2)
  (case [inl q] (rw [(Nat.eq_of_beq_eq_true q)]) (exact fr))
  (case [inr q] (exact (fm-free Lst Wk (settle-edge ch ver Wk y) x (current-members-fm-settle-edge ch ver Wk y) (hP x q)))))
(a/theorem current-members-se-fold [ch :- Bool, ver :- Nat, d :- Nat, Lst :- (List Nat), W :- World, xs :- (List Nat)]
  (forall [Wk :- World, P :- (List Nat)]
    (=> (= (nat-nodup (tbl-ids edge-id (:edges W))) true) (= (hk-ek (:edges W) (:edges Wk)) true)
        (= (tbl-all (hk-xin d (:edges W)) xs) true)
        (= (reach-mem d Lst) true)
        (forall [c :- Nat] (=> (= (reach-mem c (tbl-scan edge-cred (out-marked d) (:edges W))) true)
                             (Or (= (reach-mem c Lst) true) (= (tbl-all (hk-sif c) (:comps W)) true))))
        (forall [c :- Nat] (=> (= (tbl-all (hk-sif c) (:comps W)) true) (= (tbl-all (hk-sif c) (:comps Wk)) true)))
        (forall [x :- Nat] (=> (= (reach-mem x P) true) (= (current-members-free Lst Wk x) true)))
        (= (current-members Lst Wk) true)
        (And (= (current-members Lst (nat-fold (settle-edge ch ver) Wk xs)) true)
             (forall [x :- Nat] (=> (= (reach-mem x (List.append Nat xs P)) true)
                                    (= (current-members-free Lst (nat-fold (settle-edge ch ver) Wk xs) x) true))))))
  (induction xs)
  (case [nil] (intros Wk P hn hek hx hd hps hsf hP h) (simp only [nat-fold List.append]) (exact (And.intro h hP)))
  (case [cons y t ih]
    (intros Wk P hn hek hx hd hps hsf hP h)
    (simp only [tbl-all Bool.and_eq_true] at hx)
    (have ek2 := (hk-ek-trans _ _ _ hek (ek-settle-edge ch ver Wk y)))
    (have s := (current-members-se-step ch ver d Lst W Wk y hn hek (And.left hx) hd hps hsf h))
    (have r := (ih (settle-edge ch ver Wk y) (List.cons Nat y P) hn ek2 (And.right hx) hd hps (current-members-sif-step ch ver W Wk y hsf)
                 (current-members-free-step Lst ch ver Wk y P hP (And.right s)) (And.left s)))
    (simp only [nat-fold])
    (apply And.intro) (exact (And.left r))
    (intros x hx3)
    (apply (And.right r x))
    (simp only [reach-mem-append reach-mem-cons Bool.or_eq_true] at hx3)
    (simp only [reach-mem-append reach-mem-cons Bool.or_eq_true])
    (cases hx3)
    (case [inl z] (cases z) (case [inl z1] (exact (Or.inr (Or.inl z1)))) (case [inr z1] (exact (Or.inl z1))))
    (case [inr z] (exact (Or.inr (Or.inr z))))))
(a/theorem current-members-nh-use [w :- World, x :- Nat] (=> (current-members-nh w x) (forall [a :- ActRow, r :- RunRow] (=> (List.Mem a (:acts w)) (List.Mem r (:runs w)) (= (:id r) (:run a)) (= (:of r) x) (= (tbl-any (current-members-cur (current-members-run-key r)) (:comps w)) true) False)))
  (intro h) (simp only [current-members-nh] at h) (exact h))
(a/theorem current-members-nh-mk [w :- World, x :- Nat] (=> (forall [a :- ActRow, r :- RunRow] (=> (List.Mem a (:acts w)) (List.Mem r (:runs w)) (= (:id r) (:run a)) (= (:of r) x) (= (tbl-any (current-members-cur (current-members-run-key r)) (:comps w)) true) False)) (current-members-nh w x))
  (intro h) (simp only [current-members-nh]) (exact h))
(a/theorem current-members-nh-fm [w :- World, w2 :- World, x :- Nat] (=> (current-members-fm w w2) (current-members-nh w x) (current-members-nh w2 x))
  (intros hf h)
  (apply current-members-nh-mk)
  (intros b2 r2 mb2 mr2 ir ho hc)
  (have q := (tbl-all-mem ActRow _ b2 _ (fm-acts-of w w2 hf) mb2)) (simp only [fm-aa] at q)
  (apply (any-elim ActRow (fm-ab b2) _ (:acts w) q)) (intros b mb kb)
  (have q2 := (tbl-all-mem RunRow _ r2 _ (fm-runs-of w w2 hf) mr2)) (simp only [fm-rr] at q2)
  (apply (any-elim RunRow (current-members-rkq r2) _ (:runs w) q2)) (intros r mr kr)
  (have e := (current-members-run-key-eq r r2 kr))
  (simp only [fm-ab Bool.and_eq_true] at kb)
  (have rb := (Nat.eq_of_beq_eq_true (And.left kb)))
  (have i1 (= (:id r) (:run b)))
  (have i2 (= (:id r) (:id r2))) (exact (congrArg (fn [z :- CurrentMembersRunKey] (:id z)) e))
  (rw [i2 ir rb])
  (have o0 (= (:of r) (:of r2))) (exact (congrArg (fn [z :- CurrentMembersRunKey] (:of z)) e))
  (have c1 (= (tbl-any (current-members-cur (current-members-run-key r)) (:comps w)) true)) (rw [e]) (exact (fm-cur-of w w2 (current-members-run-key r2) hf hc))
  (exact (current-members-nh-use w x h b r mb mr i1 (Eq.trans o0 ho) c1)))
;; a computation that completed this epoch has no current holder (comp-facts: no alive run of this epoch)
(a/theorem current-members-nh-done [xm :- (List Nat), w :- World, c :- CompRow]
  (=> (= (comp-facts w) true) (= (acts-alive w) true) (= (current-members-rest xm w) true) (List.Mem c (:comps w))
      (= (Nat.beq (:done-epoch c) (:epoch c)) true) (current-members-nh w (:id c)))
  (intros hg haa hr mc de)
  (have hs := (comp-facts-well-formed w hg))
  (apply current-members-nh-mk)
  (intros a r ma mr ir ho hc)
  (simp only [acts-alive] at haa)
  (have al0 := (tbl-all-mem RunRow _ r (:runs w) (tbl-all-mem ActRow _ a (:acts w) haa ma) mr))
  (have ib (= (Nat.beq (:id r) (:run a)) true)) (rw [ir]) (exact (Nat.beq_refl _))
  (simp only [run-ok-for ib Bool.not_true Bool.false_or] at al0)
  (have e1 := (tbl-all-mem CompRow _ c (:comps w) (And.left (current-members-r-use xm w a r hr ma mr ir)) mc))
  (have ob (= (Nat.beq (:id c) (:of r)) true)) (rw [ho]) (exact (Nat.beq_refl _))
  (simp only [current-members-e1 current-members-run-key ob Bool.not_true Bool.false_or] at e1)
  (have l1 := (comp-facts-le-of _ _ e1))
  (apply (any-elim CompRow (current-members-cur (current-members-run-key r)) _ (:comps w) hc))
  (intros c2 mc2 hq)
  (simp only [current-members-cur current-members-run-key Bool.and_eq_true] at hq)
  (have u := (comp-facts-same-id w c2 (fn [q :- CompRow] (Nat.ble (:epoch q) (:epoch r))) hs mc2 (And.right hq)))
  (have u2 := (tbl-all-mem CompRow _ c (:comps w) u mc))
  (have ic (= (Nat.beq (comp-id c) (:id c2)) true))
  (show (= (Nat.beq (:id c) (:id c2)) true)) (rw [(Nat.eq_of_beq_eq_true (And.left hq))]) (exact ob)
  (simp only [same-id-then ic Bool.not_true Bool.false_or] at u2)
  (have l2 := (comp-facts-le-of _ _ u2))
  (have ee (= (:epoch r) (:epoch c))) (omega)
  (have p := (gdk-parts _ _ _ (comp-facts-rest-of w hg)))
  (have qa := (And.right p)) (rw [all-gdkeys] at qa)
  (have pc := (comp-facts-c-parts _ _ _ (tbl-all-mem CompRow (fn [x :- CompRow] (comp-facts-c (:runs w) (:next-id w) (gdkey x))) c (:comps w) qa mc)))
  (have cd := (And.right (And.right (And.right pc))))
  (simp only [comp-facts-cde gdkey de Bool.not_true Bool.false_or] at cd)
  (have nq := (tbl-all-mem RunRow _ r (:runs w) cd mr))
  (have ob2 (= (Nat.beq (:of r) (:id c)) true)) (rw [ho]) (exact (Nat.beq_refl _))
  (have eb (= (Nat.beq (:epoch r) (:epoch c)) true)) (rw [ee]) (exact (Nat.beq_refl _))
  (simp only [comp-facts-ncur gdkey ob2 eb al0 Bool.and_self Bool.not_true] at nq)
  (cases nq))

;; ---- freeness is monotone in the list; ids of the dropped prefix with no current holder can be removed
(a/theorem current-members-free-mono [xm :- (List Nat), ym :- (List Nat), w :- World, x :- Nat]
  (=> (forall [d :- Nat] (=> (= (reach-mem d xm) true) (= (reach-mem d ym) true))) (= (current-members-free xm w x) true) (= (current-members-free ym w x) true))
  (intros sub h)
  (apply current-members-free-by)
  (intros b r mb mr ir hxo hcur hmem hxx)
  (cases q (reach-mem (:of r) xm))
  (case [true] (have z := (sub (:of r) q)) (rw [hxo] at z) (cases z))
  (case [false]
    (cases q2 (reach-mem x xm))
    (case [true] (have z := (sub x q2)) (rw [hxx] at z) (cases z))
    (case [false]
      (have o1 (= (reach-mem (:of (current-members-run-key r)) xm) false)) (exact q)
      (exact (current-members-free-use xm w x b r h mb mr ir o1 hcur hmem q2)))))
(a/theorem current-members-free-drop [S :- (List Nat), L :- (List Nat), w :- World, x :- Nat]
  (=> (forall [s :- Nat] (=> (= (reach-mem s S) true) (Or (= (reach-mem s L) true) (current-members-nh w s))))
      (= (reach-mem x S) false) (= (current-members-free (List.append Nat S L) w x) true) (= (current-members-free L w x) true))
  (intros hS hxs h)
  (apply current-members-free-by)
  (intros b r mb mr ir hxo hcur hmem hxx)
  (have x1 (= (reach-mem x (List.append Nat S L)) false)) (rw [reach-mem-append]) (simp only [hxs hxx Bool.or_self])
  (cases q (reach-mem (:of r) S))
  (case [true]
    (have o := (hS (:of r) q))
    (cases o)
    (case [inl o1] (rw [hxo] at o1) (cases o1))
    (case [inr o1] (exact (current-members-nh-use w (:of r) o1 b r mb mr ir (Eq.refl (:of r)) hcur))))
  (case [false]
    (have o1 (= (reach-mem (:of (current-members-run-key r)) (List.append Nat S L)) false))
    (show (= (reach-mem (:of r) (List.append Nat S L)) false)) (rw [reach-mem-append]) (simp only [q hxo Bool.or_self])
    (exact (current-members-free-use (List.append Nat S L) w x b r h mb mr ir o1 hcur hmem x1))))

;; ---- undo of a computation's exemption x (generalizes h16-undo-c): no current holder of x, x free as a member
;; id, and every edge on x satisfies its debtor condition or has a free id
(a/theorem current-members-undo2 [xm :- (List Nat), w :- World, x :- Nat]
  (=> (current-members-nh w x)
      (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (= (:debtor e) x)
                                 (Or (= (current-members-dx (:comps w) (:tasks w) (:runs w) e) true) (= (current-members-free xm w (:id e)) true))))
      (= (well-formed w) true) (= (current-members-free xm w x) true) (= (current-members-rest (List.cons Nat x xm) w) true) (= (current-members-rest xm w) true))
  (intros hcx hdx hsw hfr h)
  (simp only [current-members-rest] at h) (simp only [current-members-rest])
  (have ga (forall [a :- ActRow] (=> (List.Mem a (:acts w)) (= (current-members-a (List.cons Nat x xm) w a) true) (= (current-members-a xm w a) true))))
  (intros a ma ha)
  (simp only [current-members-a Bool.and_eq_true] at ha) (simp only [current-members-a Bool.and_eq_true])
  (apply And.intro) (exact (And.left ha))
  (have gr (forall [r :- RunRow] (=> (List.Mem r (:runs w)) (= (current-members-rr (List.cons Nat x xm) w a r) true) (= (current-members-rr xm w a r) true))))
  (intros r mr hr)
  (simp only [current-members-rr] at hr) (simp only [current-members-rr])
  (cases hi (Nat.beq (:id (current-members-run-key r)) (:run a)))
  (case [false] (simp only [current-members-r hi Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [current-members-r hi Bool.not_true Bool.false_or Bool.and_eq_true] at hr) (simp only [current-members-r hi Bool.not_true Bool.false_or Bool.and_eq_true])
    (apply And.intro) (exact (And.left hr))
    (apply And.intro) (exact (And.left (And.right hr)))
    (have ob := (And.right (And.right hr)))
    (simp only [current-members-ob Bool.or_eq_true Bool.and_eq_true] at ob) (simp only [current-members-ob Bool.or_eq_true Bool.and_eq_true])
    (cases hxo (reach-mem (:of (current-members-run-key r)) xm))
    (case [true] (exact (Or.inl (rfl))))
    (case [false]
      (apply Or.inr)
      (cases hcur (tbl-any (current-members-cur (current-members-run-key r)) (:comps w)))
      (case [false] (exact (Or.inl (rfl))))
      (case [true]
        (apply Or.inr)
        (have nox (= (Nat.beq (:of (current-members-run-key r)) x) false))
        (cases hb (Nat.beq (:of (current-members-run-key r)) x)) (rfl)
        (have ir0 (= (:id r) (:run a))) (simp only [current-members-run-key] at hi) (exact (Nat.eq_of_beq_eq_true hi))
        (have of0 (= (:of r) x)) (exact (Nat.eq_of_beq_eq_true hb))
        (exact (False.elim (current-members-nh-use w x hcx a r ma mr ir0 of0 hcur)))
        (cases ob)
        (case [inl q] (rw [(current-members-rm-cons-ne _ x xm q nox)] at hxo) (cases hxo))
        (case [inr q]
          (cases q)
          (case [inl q2] (rw [hcur] at q2) (cases q2))
          (case [inr q2]
            (apply And.intro) (exact (And.left q2))
            (have gx (forall [y :- Nat] (=> (List.Mem y (act-contrib a)) (= (current-members-x (List.cons Nat x xm) w a (current-members-run-key r) y) true) (= (current-members-x xm w a (current-members-run-key r) y) true))))
            (intros y my hx)
            (simp only [current-members-x Bool.or_eq_true Bool.and_eq_true] at hx) (simp only [current-members-x Bool.or_eq_true Bool.and_eq_true])
            (cases hyx (Nat.beq y x))
            (case [true]
              (have ey := (Nat.eq_of_beq_eq_true hyx))
              (cases hxx (reach-mem y xm))
              (case [true] (exact (Or.inl (rfl))))
              (case [false]
                (rw [ey] at hxx my)
                (have ir (= (:id r) (:run a))) (simp only [current-members-run-key] at hi) (exact (Nat.eq_of_beq_eq_true hi))
                (exact (False.elim (current-members-free-use xm w x a r hfr ma mr ir hxo hcur (Iff.mpr (reach-mem-iff x (act-contrib a)) my) hxx)))))
            (case [false]
              (cases hx)
              (case [inl q3] (exact (Or.inl (current-members-rm-cons-ne _ x xm q3 hyx))))
              (case [inr q3]
                (cases hyy (reach-mem y xm))
                (case' [true]) (exact (Or.inl (rfl)))
                (apply Or.inr)
                (apply And.intro) (exact (And.left q3))
                (have ge (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (= (current-members-eok (List.cons Nat x xm) w a (current-members-run-key r) y e) true) (= (current-members-eok xm w a (current-members-run-key r) y e) true))))
                (intros e me he)
                (simp only [current-members-eok Bool.or_eq_true Bool.and_eq_true] at he) (simp only [current-members-eok Bool.or_eq_true Bool.and_eq_true])
                (cases he)
                (case [inl q4] (exact (Or.inl q4)))
                (case [inr q4]
                  (cases hey (Nat.beq (:id e) y))
                  (case' [false]) (apply Or.inl) (simp only [Bool.not_false])
                  (apply Or.inr)
                  (apply And.intro) (exact (And.left q4))
                  (have q5 := (And.right q4))
                  (cases q5)
                  (case [inl q6]
                    (cases hdb (Nat.beq (:debtor e) x))
                    (case [false] (exact (Or.inl (current-members-rm-cons-ne _ x xm q6 hdb))))
                    (case [true]
                      (have dx0 := (hdx e me (Nat.eq_of_beq_eq_true hdb)))
                      (cases dx0)
                      (case' [inr fe])
                      (have ir9 (= (:id r) (:run a))) (simp only [current-members-run-key] at hi) (exact (Nat.eq_of_beq_eq_true hi))
                      (have ey := (Nat.eq_of_beq_eq_true hey))
                      (have m1 (= (reach-mem (:id e) (act-contrib a)) true)) (rw [ey]) (exact (Iff.mpr (reach-mem-iff y (act-contrib a)) my))
                      (have x1 (= (reach-mem (:id e) xm) false)) (rw [ey]) (exact hyy)
                      (exact (False.elim (current-members-free-use xm w (:id e) a r fe ma mr ir9 hxo hcur m1 x1)))
                      (rename_i dx)
                      (have sk := (And.left q4))
                      (simp only [current-members-s Bool.and_eq_true] at sk)
                      (simp only [current-members-dx Bool.or_eq_true Bool.and_eq_true] at dx)
                      (cases dx)
                      (case [inl d1] (rw [(And.left sk)] at d1) (cases d1))
                      (case [inr d1]
                        (cases d1)
                        (case [inl d2]
                          (have c3 := (And.left (And.right (And.right sk))))
                          (simp only [(bnot-true _ (And.left d2)) Bool.false_or] at c3)
                          (have c0 := (Nat.eq_of_beq_eq_true (And.right d2)))
                          (have ca := (Nat.eq_of_beq_eq_true c3))
                          (have ap := (current-members-act-id-pos w a hsw ma))
                          (rw [← ca c0] at ap) (simp only [Nat.beq_refl] at ap) (cases ap))
                        (case [inr d2] (exact (Or.inr d2))))))
                  (case [inr q6] (exact (Or.inr q6))))
                (exact (tbl-all-mem-mono EdgeRow _ _ (:edges w) ge (And.right q3)))))
            (exact (tbl-all-mem-mono Nat _ _ (act-contrib a) gx (And.right q2))))))))
  (exact (tbl-all-mem-mono RunRow _ _ (:runs w) gr (And.right ha)))
  (exact (tbl-all-mem-mono ActRow _ _ (:acts w) ga h)))

;; ---- discharge: an exempt id leaves the list when it stays listed, or it can be undone
(a/theorem current-members-dis-step [d :- Nat, t :- (List Nat), L :- (List Nat), w :- World]
  (=> (= (well-formed w) true)
      (Or (= (reach-mem d L) true)
          (And (current-members-nh w d) (And (= (current-members-free L w d) true) (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (= (:debtor e) d) (Or (= (current-members-dx (:comps w) (:tasks w) (:runs w) e) true) (= (current-members-free L w (:id e)) true)))))))
      (= (current-members-rest (List.cons Nat d (List.append Nat t L)) w) true) (= (current-members-rest (List.append Nat t L) w) true))
  (intros hs o h)
  (cases o)
  (case [inl inL]
    (apply (current-members-rest-xm (List.cons Nat d (List.append Nat t L)) (List.append Nat t L) w _ h))
    (intros y hy)
    (simp only [reach-mem-cons Bool.or_eq_true] at hy)
    (cases hy)
    (case [inl z] (rw [(Nat.eq_of_beq_eq_true z)]) (exact (rm-app-r d t L inL)))
    (case [inr z] (exact z)))
  (case [inr p]
    (have sub (forall [y :- Nat] (=> (= (reach-mem y L) true) (= (reach-mem y (List.append Nat t L)) true))))
    (intros y hy) (exact (rm-app-r y t L hy))
    (have ep (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (= (:debtor e) d) (Or (= (current-members-dx (:comps w) (:tasks w) (:runs w) e) true) (= (current-members-free (List.append Nat t L) w (:id e)) true)))))
    (intros e me de)
    (have z := ((And.right (And.right p)) e me de))
    (cases z)
    (case [inl z1] (exact (Or.inl z1)))
    (case [inr z1] (exact (Or.inr (current-members-free-mono L (List.append Nat t L) w (:id e) sub z1))))
    (exact (current-members-undo2 (List.append Nat t L) w d (And.left p) ep hs (current-members-free-mono L (List.append Nat t L) w d sub (And.left (And.right p))) h))))
(a/theorem current-members-dis [L :- (List Nat), w :- World, S :- (List Nat)]
  (=> (= (well-formed w) true)
      (forall [d :- Nat] (=> (= (reach-mem d S) true)
        (Or (= (reach-mem d L) true)
            (And (current-members-nh w d) (And (= (current-members-free L w d) true) (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (= (:debtor e) d) (Or (= (current-members-dx (:comps w) (:tasks w) (:runs w) e) true) (= (current-members-free L w (:id e)) true)))))))))
      (= (current-members-rest (List.append Nat S L) w) true) (= (current-members-rest L w) true))
  (induction S)
  (case [nil] (intros hs hd h) (simp only [List.append] at h) (exact h))
  (case [cons d t ih]
    (intros hs hd h)
    (have h1 (= (current-members-rest (List.cons Nat d (List.append Nat t L)) w) true)) (exact h)
    (have h2 := (current-members-dis-step d t L w hs (hd d (current-members-rm-head2 d t)) h1))
    (exact (ih hs (fn [y :- Nat, hy :- (= (reach-mem y t) true)] (hd y (hk-rm-cons y d t hy))) h2))))
(a/theorem current-members-J-of [xm :- (List Nat), B :- (List CompRow), w :- World] (=> (current-members-J xm B w)
  (And (forall [c :- Nat] (=> (= (tbl-all (hk-sif c) B) true) (= (tbl-all (hk-sif c) (:comps w)) true)))
   (And (forall [c :- Nat] (=> (= (tbl-all (hk-sif c) B) false) (current-members-nh w c)))
   (And (forall [y :- Nat] (=> (= (tbl-has comp-id y (:comps w)) true) (= (current-members-free xm w y) true)))
   (And (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (Or (= (Nat.beq (:kind e) ek-dep) true) (Or (= (tbl-has comp-id (:debtor e) (:comps w)) false) (Or (= (reach-mem (:debtor e) xm) true) (= (current-members-free xm w (:id e)) true))))))
        (forall [y :- Nat] (= (tbl-has comp-id y (:comps w)) (tbl-has comp-id y B))))))))
  (intro h) (simp only [current-members-J] at h) (exact h))
(a/theorem current-members-J-mk [xm :- (List Nat), B :- (List CompRow), w :- World] (=>
  (And (forall [c :- Nat] (=> (= (tbl-all (hk-sif c) B) true) (= (tbl-all (hk-sif c) (:comps w)) true)))
   (And (forall [c :- Nat] (=> (= (tbl-all (hk-sif c) B) false) (current-members-nh w c)))
   (And (forall [y :- Nat] (=> (= (tbl-has comp-id y (:comps w)) true) (= (current-members-free xm w y) true)))
   (And (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (Or (= (Nat.beq (:kind e) ek-dep) true) (Or (= (tbl-has comp-id (:debtor e) (:comps w)) false) (Or (= (reach-mem (:debtor e) xm) true) (= (current-members-free xm w (:id e)) true))))))
        (forall [y :- Nat] (= (tbl-has comp-id y (:comps w)) (tbl-has comp-id y B)))))))
  (current-members-J xm B w))
  (intro h) (simp only [current-members-J]) (exact h))
(a/theorem current-members-J-move [xm :- (List Nat), B :- (List CompRow), w :- World, w2 :- World]
  (=> (current-members-fm w w2) (= (hk-ek (:edges w) (:edges w2)) true)
      (forall [y :- Nat] (= (tbl-has comp-id y (:comps w2)) (tbl-has comp-id y (:comps w))))
      (forall [c :- Nat] (=> (= (tbl-all (hk-sif c) (:comps w)) true) (= (tbl-all (hk-sif c) (:comps w2)) true)))
      (current-members-J xm B w) (current-members-J xm B w2))
  (intros hf hek hhas hsif hj0)
  (have hj := (current-members-J-of xm B w hj0))
  (apply current-members-J-mk)
  (apply And.intro)
  (intros c s) (exact (hsif c ((And.left hj) c s)))
  (apply And.intro)
  (intros c s) (exact (current-members-nh-fm w w2 c hf ((And.left (And.right hj)) c s)))
  (apply And.intro)
  (intros y hy) (exact (fm-free xm w w2 y hf ((And.left (And.right (And.right hj))) y (Eq.trans (Eq.symm (hhas y)) hy))))
  (apply And.intro)
  (intros e2 me2)
  (simp only [hk-ek] at hek)
  (have b := (tbl-all-mem EdgeRow (hk-back (:edges w)) e2 (:edges w2) hek me2))
  (simp only [hk-back] at b)
  (apply (any-elim EdgeRow (hk-kk e2) _ (:edges w) b))
  (intros e1 m1 k1)
  (simp only [hk-kk Bool.and_eq_true] at k1)
  (have i1 := (Nat.eq_of_beq_eq_true (And.left k1)))
  (have kd1 := (Nat.eq_of_beq_eq_true (And.left (And.right k1))))
  (have d1 := (Nat.eq_of_beq_eq_true (And.left (And.right (And.right (And.right k1))))))
  (have z := ((And.left (And.right (And.right (And.right hj)))) e1 m1))
  (cases z)
  (case [inl z1] (apply Or.inl) (rw [← kd1]) (exact z1))
  (case [inr z1]
    (apply Or.inr)
    (cases z1)
    (case [inl z2] (apply Or.inl) (rw [(hhas (:debtor e2))]) (rw [← d1]) (exact z2))
    (case [inr z2]
      (apply Or.inr)
      (cases z2)
      (case [inl z3] (apply Or.inl) (rw [← d1]) (exact z3))
      (case [inr z3] (apply Or.inr) (rw [← i1]) (exact (fm-free xm w w2 (:id e1) hf z3)))))
  (intro y) (exact (Eq.trans (hhas y) ((And.right (And.right (And.right (And.right hj)))) y))))

;; ---- the frames of one settle
(a/theorem current-members-has-unmark [w :- World, x :- Nat, y :- Nat] (= (tbl-has comp-id y (:comps (unmark-edge w x))) (tbl-has comp-id y (:comps w)))
  (cases hf (edge-find w x))
  (case [none] (simp only [unmark-edge hf]))
  (case [some e]
    (cases hm (:marked e))
    (case [false] (simp only [unmark-edge hf hm]))
    (case [true]
      (simp only [unmark-edge hf hm comp-upd edge-upd set-edges set-comps])
      (exact (tbl-has-upd CompRow comp-id (:creditor e) y comp-dec-pending comp-dec-pending-id (:comps w))))))
(a/theorem current-members-has-settle-edge [ch :- Bool, ver :- Nat, w :- World, x :- Nat, y :- Nat]
  (= (tbl-has comp-id y (:comps (settle-edge ch ver w x))) (tbl-has comp-id y (:comps w)))
  (cases hf (edge-find w x))
  (case [none] (simp only [settle-edge hf]))
  (case [some e]
    (have se := (settle-edge-eq ch ver w x e hf)) (simp only [se])
    (rw [current-members-has-unmark])
    (cases hp (Nat.beq (:phase e) ph-armed))
    (case [false] (simp only [settle-fire hp]))
    (case [true]
      (cases hc (Bool.or (edge-behind ver e) (member-current w e)))
      (case [false] (simp only [settle-fire hp hc]))
      (case [true] (simp only [settle-fire hp hc]) (exact (hk-has-fire-dep w e y))))))
(a/theorem current-members-has-settle-one [w :- World, d :- Nat, ch :- Bool, y :- Nat]
  (= (tbl-has comp-id y (:comps (settle-one w d ch))) (tbl-has comp-id y (:comps w)))
  (simp only [settle-one settle-host])
  (rw [(hk-fold-has (fire-edge (deb-result (nat-fold (settle-edge ch (deb-version w d)) w (tbl-scan edge-id (out-dep d) (:edges w))) d))
         (hk-has-fire-edge (deb-result (nat-fold (settle-edge ch (deb-version w d)) w (tbl-scan edge-id (out-dep d) (:edges w))) d)))])
  (exact (hk-fold-has (settle-edge ch (deb-version w d)) (current-members-has-settle-edge ch (deb-version w d)) (tbl-scan edge-id (out-dep d) (:edges w)) w y)))
(a/theorem current-members-ek-settle-one [w :- World, d :- Nat, ch :- Bool] (= (hk-ek (:edges w) (:edges (settle-one w d ch))) true)
  (simp only [settle-one settle-host])
  (exact (hk-ek-trans _ _ _ (ek-nat-fold (settle-edge ch (deb-version w d)) (ek-settle-edge ch (deb-version w d)) (tbl-scan edge-id (out-dep d) (:edges w)) w)
           (ek-nat-fold (fire-edge _) (ek-fire-edge _) _ _))))
(a/theorem current-members-J-settle-one [xm :- (List Nat), B :- (List CompRow), w :- World, d :- Nat, ch :- Bool]
  (=> (current-members-J xm B w) (current-members-J xm B (settle-one w d ch)))
  (intro hj)
  (exact (current-members-J-move xm B w (settle-one w d ch) (current-members-fm-settle-one w d ch) (current-members-ek-settle-one w d ch)
           (current-members-has-settle-one w d ch)
           (fn [c :- Nat, s :- (= (tbl-all (hk-sif c) (:comps w)) true)]
             (hk-cs-settle-one (hk-sif c) (current-members-sif-inc c) (current-members-sif-dec c) (current-members-sif-setp c) w d ch s))
           hj)))
(a/theorem current-members-rm-filter-of [q :- (=> Nat Bool), y :- Nat, xs :- (List Nat)]
  (=> (= (reach-mem y (tbl-filter q xs)) true) (And (= (reach-mem y xs) true) (= (q y) true)))
  (induction xs)
  (case [nil] (intro h) (simp [tbl-filter reach-mem] at h))
  (case [cons h t ih]
    (intro hm)
    (cases hc (q h))
    (case [false]
      (simp only [tbl-filter hc] at hm)
      (have p := (ih hm))
      (exact (And.intro (hk-rm-cons y h t (And.left p)) (And.right p))))
    (case [true]
      (simp only [tbl-filter hc reach-mem-cons Bool.or_eq_true] at hm)
      (cases hm)
      (case [inl z]
        (apply And.intro)
        (simp only [reach-mem-cons z Bool.true_or])
        (rw [(Nat.eq_of_beq_eq_true z)]) (exact hc))
      (case [inr z]
        (have p := (ih z))
        (exact (And.intro (hk-rm-cons y h t (And.left p)) (And.right p)))))))
(a/theorem current-members-ns-has [cs :- (List CompRow), y :- Nat] (=> (= (tbl-all (hk-sif y) cs) false) (= (tbl-has comp-id y cs) true))
  (intro h)
  (cases q (tbl-has comp-id y cs))
  (case [true] (rfl))
  (case [false]
    (have z := (hk-safe-nocomp (List.nil Nat) cs y q))
    (simp only [hk-safe reach-mem Bool.false_or] at z)
    (rw [h] at z) (cases z)))
;; the undo premises of one id d: its dep edges are the caller's, every other edge on a computation has a free id
(a/theorem current-members-dis-one [xm :- (List Nat), B :- (List CompRow), L :- (List Nat), w :- World, d :- Nat]
  (=> (current-members-J xm B w) (forall [y :- Nat] (=> (= (reach-mem y xm) true) (= (reach-mem y L) true))) (current-members-nh w d)
      (= (tbl-has comp-id d (:comps w)) true) (= (reach-mem d L) false)
      (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (= (:debtor e) d) (= (Nat.beq (:kind e) ek-dep) true)
                                 (Or (= (current-members-dx (:comps w) (:tasks w) (:runs w) e) true) (= (current-members-free L w (:id e)) true))))
      (And (current-members-nh w d) (And (= (current-members-free L w d) true) (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (= (:debtor e) d) (Or (= (current-members-dx (:comps w) (:tasks w) (:runs w) e) true) (= (current-members-free L w (:id e)) true)))))))
  (intros hj0 sub hnh hhas hdl hdep)
  (have hj := (current-members-J-of xm B w hj0))
  (apply And.intro) (exact hnh)
  (apply And.intro) (exact (current-members-free-mono xm L w d sub ((And.left (And.right (And.right hj))) d hhas)))
  (intros e me de)
  (cases hk (Nat.beq (:kind e) ek-dep))
  (case [true] (exact (hdep e me de hk)))
  (case [false]
    (have z := ((And.left (And.right (And.right (And.right hj)))) e me))
    (cases z)
    (case [inl z1] (rw [hk] at z1) (cases z1))
    (case [inr z1]
      (cases z1)
      (case [inl z2] (rw [de] at z2) (rw [hhas] at z2) (cases z2))
      (case [inr z2]
        (cases z2)
        (case [inl z3] (rw [de] at z3) (have q := (sub d z3)) (rw [hdl] at q) (cases q))
        (case [inr z3] (exact (Or.inr (current-members-free-mono xm L w (:id e) sub z3))))))))
;; a dep edge on a waiting computation satisfies its debtor condition
(a/theorem current-members-dep-wait [w :- World, e :- EdgeRow]
  (=> (= (well-formed w) true) (= (tbl-has comp-id (:debtor e) (:comps w)) true) (= (tbl-all (hk-wif (:debtor e)) (:comps w)) true)
      (= (Nat.beq (:kind e) ek-dep) true) (= (current-members-dx (:comps w) (:tasks w) (:runs w) e) true))
  (intros hs hh hw hk)
  (have tk (= (tbl-all (current-members-tk (:runs w) (:debtor e)) (:tasks w)) true))
  (apply all-of-mem) (intros t mt)
  (cases it (Nat.beq (:id t) (:debtor e)))
  (case [false] (simp only [current-members-tk it Bool.not_false Bool.true_or]))
  (case [true]
    (have z0 (= (tbl-has task-id (:id t) (:tasks w)) true)) (exact (has-of-mem TaskRow task-id t (:tasks w) mt))
    (have z := (hk-task-not-comp w (:id t) hs z0))
    (rw [(Nat.eq_of_beq_eq_true it)] at z) (rw [hh] at z) (cases z))
  (simp only [current-members-dx current-members-m tk hh hw hk Bool.and_self Bool.not_true Bool.false_or Bool.false_and Bool.or_true Bool.true_and]))
;; a creditor of a marked out-edge that is not ready after the settle is waiting
(a/theorem current-members-cred-wif [W :- World, d :- Nat, ch :- Bool, y :- Nat]
  (=> (= (comp-facts W) true) (= (i7-idle W) true) (= (reach-mem y (tbl-scan edge-cred (out-marked d) (:edges W))) true) (= (ready-id (settle-one W d ch) y) false)
      (= (tbl-all (hk-wif y) (:comps (settle-one W d ch))) true))
  (intros hg h7 z hr)
  (have hs := (comp-facts-well-formed W hg))
  (have a := (hk-scan-any EdgeRow edge-cred (out-marked d) y (:edges W) z))
  (apply (any-elim EdgeRow (hk-sq edge-cred (out-marked d) y) _ (:edges W) a))
  (intros e me he)
  (simp only [hk-sq out-marked out-dep Bool.and_eq_true] at he)
  (have ec := (Nat.eq_of_beq_eq_true (And.left he)))
  (have aw := (cred-awake-mem W e hs (i7-idle-rest-of W h7) me))
  (simp only [cred-awake awake] at aw)
  (have ec2 (= (:creditor e) y)) (exact ec)
  (rw [ec2] at aw)
  (have aw1 := (hk-cs-settle-one (not-idle-if-id y) (hk-aw-inc y) (hk-aw-dec y) (hk-aw-setp y) W d ch aw))
  (have aw2 (= (awake (:comps (settle-one W d ch)) y) true)) (simp only [awake]) (exact aw1)
  (exact (hk-wif-nready _ y (comp-facts-settle-one W d ch hg) aw2 hr)))

(a/theorem current-members-settle-step [xm :- (List Nat), Lq :- (List Nat), B :- (List CompRow), W :- World, d :- Nat, ch :- Bool]
  (=> (= (comp-facts W) true) (= (i7-idle W) true) (current-members-J xm B W)
      (forall [y :- Nat] (=> (= (reach-mem y xm) true) (= (reach-mem y Lq) true)))
      (= (tbl-all (hk-sif d) B) false)
      (= (current-members (List.cons Nat d Lq) W) true)
      (= (current-members (List.append Nat (settle-next W (settle-one W d ch) d) Lq) (settle-one W d ch)) true))
  (intros hg h7 hj0 sub hdn h)
  (have hs := (comp-facts-well-formed W hg))
  (have hn := (l5-edge-nodup W hs))
  (have hjW := (current-members-J-of xm B W hj0))
  (have J2 := (current-members-J-settle-one xm B W d ch hj0))
  (have hj2 := (current-members-J-of xm B (settle-one W d ch) J2))
  (have g2 := (comp-facts-settle-one W d ch hg))
  (have hs2 := (comp-facts-well-formed (settle-one W d ch) g2))
  (have h0 := (current-members-intro (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq) W hs
                (current-members-rest-xm (List.cons Nat d Lq) (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq) W
                  (fn [y :- Nat, hy :- (= (reach-mem y (List.cons Nat d Lq)) true)] (rm-app-cons y d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W))) Lq hy))
                  (current-members-rest-of _ W h))))
  (have hdL (= (reach-mem d (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq)) true)) (exact (rm-app-cons d d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W))) Lq (current-members-rm-head2 d Lq)))
  (have hps (forall [c :- Nat] (=> (= (reach-mem c (tbl-scan edge-cred (out-marked d) (:edges W))) true)
                                   (Or (= (reach-mem c (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq)) true) (= (tbl-all (hk-sif c) (:comps W)) true)))))
  (intros c hc)
  (cases q (tbl-all (hk-sif c) (:comps W)))
  (case [true] (exact (Or.inr (rfl))))
  (case [false]
    (apply Or.inl)
    (have nb (= (current-members-nsb (:comps W) c) true)) (simp only [current-members-nsb q Bool.not_false])
    (exact (rm-app-l c (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq (hk-rm-cons c d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W))) (hk-rm-filter (current-members-nsb (:comps W)) c (tbl-scan edge-cred (out-marked d) (:edges W)) hc nb)))))
  (have hP0 (forall [x :- Nat] (=> (= (reach-mem x (List.nil Nat)) true) (= (current-members-free (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq) W x) true))))
  (intros x hx) (simp [reach-mem] at hx)
  (have fold := (current-members-se-fold ch (deb-version W d) d (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq) W (tbl-scan edge-id (out-dep d) (:edges W)) W (List.nil Nat) hn (hk-ek-refl _) (hk-scan-xin d (:edges W)) hdL hps
                  (fn [c :- Nat, s :- (= (tbl-all (hk-sif c) (:comps W)) true)] s) hP0 h0))
  (have h2 (= (current-members (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq) (settle-one W d ch)) true))
  (simp only [settle-one settle-host])
  (exact (current-members-nat-fold (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq) (fire-edge _) (current-members-fire-edge (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq) _) _ _ (And.left fold)))
  (have fx (forall [x :- Nat] (=> (= (reach-mem x (tbl-scan edge-id (out-dep d) (:edges W))) true) (= (current-members-free (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq) (settle-one W d ch) x) true))))
  (intros x hx)
  (simp only [settle-one settle-host])
  (exact (fm-free (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq) (nat-fold (settle-edge ch (deb-version W d)) W (tbl-scan edge-id (out-dep d) (:edges W))) _ x (fm-fire-fold _ _ _) ((And.right fold) x (rm-app-l x (tbl-scan edge-id (out-dep d) (:edges W)) (List.nil Nat) hx))))
  (have nhd := ((And.left (And.right hj2)) d hdn))
  (have nhc (forall [c :- Nat] (=> (= (reach-mem c (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) true) (current-members-nh (settle-one W d ch) c))))
  (intros c hc)
  (have p := (current-members-rm-filter-of (current-members-nsb (:comps W)) c (tbl-scan edge-cred (out-marked d) (:edges W)) hc))
  (have nb := (And.right p)) (simp only [current-members-nsb] at nb)
  (have sw := (bnot-true _ nb))
  (cases q (tbl-all (hk-sif c) B))
  (case [true] (have z := ((And.left hjW) c q)) (rw [sw] at z) (cases z))
  (case [false] (exact ((And.left (And.right hj2)) c q)))
  (have SL (forall [s :- Nat] (=> (= (reach-mem s (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W))))) true) (Or (= (reach-mem s Lq) true) (current-members-nh (settle-one W d ch) s)))))
  (intros s hs1) (apply Or.inr)
  (simp only [reach-mem-cons Bool.or_eq_true] at hs1)
  (cases hs1)
  (case [inl z] (rw [(Nat.eq_of_beq_eq_true z)]) (exact nhd))
  (case [inr z] (exact (nhc s z)))
  (have subq (forall [y :- Nat] (=> (= (reach-mem y Lq) true) (= (reach-mem y (List.append Nat (settle-next W (settle-one W d ch) d) Lq)) true))))
  (intros y hy) (exact (rm-app-r y (settle-next W (settle-one W d ch) d) Lq hy))
  (have subx (forall [y :- Nat] (=> (= (reach-mem y xm) true) (= (reach-mem y (List.append Nat (settle-next W (settle-one W d ch) d) Lq)) true))))
  (intros y hy) (exact (rm-app-r y (settle-next W (settle-one W d ch) d) Lq (sub y hy)))
  ;; the dep edges on d after the settle have free ids
  (have FD (forall [e :- EdgeRow] (=> (List.Mem e (:edges (settle-one W d ch))) (= (:debtor e) d) (= (Nat.beq (:kind e) ek-dep) true)
                                      (Or (= (current-members-dx (:comps (settle-one W d ch)) (:tasks (settle-one W d ch)) (:runs (settle-one W d ch)) e) true) (= (current-members-free (List.append Nat (settle-next W (settle-one W d ch) d) Lq) (settle-one W d ch) (:id e)) true)))))
  (intros e me de hk)
  (apply Or.inr)
  (have ek := (current-members-ek-settle-one W d ch)) (simp only [hk-ek] at ek)
  (have b := (tbl-all-mem EdgeRow (hk-back (:edges W)) e (:edges (settle-one W d ch)) ek me)) (simp only [hk-back] at b)
  (apply (any-elim EdgeRow (hk-kk e) _ (:edges W) b))
  (intros e1 m1 k1)
  (simp only [hk-kk Bool.and_eq_true] at k1)
  (have i1 := (Nat.eq_of_beq_eq_true (And.left k1)))
  (have kd1 := (Nat.eq_of_beq_eq_true (And.left (And.right k1))))
  (have d1 := (Nat.eq_of_beq_eq_true (And.left (And.right (And.right (And.right k1))))))
  (have od (= (out-dep d e1) true)) (simp only [out-dep]) (rw [kd1 d1 de]) (simp only [hk Nat.beq_refl Bool.and_self])
  (have sc (= (reach-mem (:id e1) (tbl-scan edge-id (out-dep d) (:edges W))) true)) (exact (hk-scan-mem EdgeRow edge-id (out-dep d) e1 (:edges W) m1 od))
  (have fr1 := (fx (:id e1) sc))
  (have eh (= (tbl-has edge-id (:id e1) (:edges W)) true)) (exact (has-of-mem EdgeRow edge-id e1 (:edges W) m1))
  (have xn (= (reach-mem (:id e1) (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W))))) false))
  (cases q (reach-mem (:id e1) (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W))))))
  (case [false] (rfl))
  (case [true]
    (simp only [reach-mem-cons Bool.or_eq_true] at q)
    (cases q)
    (case [inl q1]
      (have nd := (tbl-all-mem EdgeRow _ e1 (:edges W) (current-members-edge-not-debtor W (:id e1) hs eh) m1))
      (simp only [current-members-ndx] at nd)
      (have nd2 := (bnot-true _ nd))
      (have dd (= (Nat.beq (:debtor e1) (:id e1)) true)) (rw [(Eq.trans d1 de)]) (rw [(Nat.eq_of_beq_eq_true q1)]) (exact (Nat.beq_refl _))
      (rw [dd] at nd2) (cases nd2))
    (case [inr q1]
      (have p := (current-members-rm-filter-of (current-members-nsb (:comps W)) (:id e1) (tbl-scan edge-cred (out-marked d) (:edges W)) q1))
      (have nb := (And.right p)) (simp only [current-members-nsb] at nb)
      (have ch2 := (current-members-ns-has (:comps W) (:id e1) (bnot-true _ nb)))
      (have z := (current-members-edge-not-comp W (:id e1) hs eh))
      (rw [ch2] at z) (cases z)))
  (have fr2 := (current-members-free-drop (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq (settle-one W d ch) (:id e1) SL xn fr1))
  (rw [← i1]) (exact (current-members-free-mono Lq (List.append Nat (settle-next W (settle-one W d ch) d) Lq) (settle-one W d ch) (:id e1) subq fr2))
  (have hd1 := (current-members-ns-has B d hdn))
  (have hasd (= (tbl-has comp-id d (:comps (settle-one W d ch))) true)) (rw [((And.right (And.right (And.right (And.right hj2)))) d)]) (exact hd1)
  (have hrest2 (= (current-members-rest (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) (List.append Nat (settle-next W (settle-one W d ch) d) Lq)) (settle-one W d ch)) true))
  (apply (current-members-rest-xm (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq) (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) (List.append Nat (settle-next W (settle-one W d ch) d) Lq)) (settle-one W d ch) _ (current-members-rest-of (List.append Nat (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) Lq) (settle-one W d ch) h2)))
  (intros y hy)
  (rw [reach-mem-append] at hy) (rw [reach-mem-append])
  (simp only [Bool.or_eq_true] at hy) (simp only [Bool.or_eq_true])
  (cases hy)
  (case [inl z] (exact (Or.inl z)))
  (case [inr z] (exact (Or.inr (rm-app-r y (settle-next W (settle-one W d ch) d) Lq z))))
  (have hfin (= (current-members-rest (List.append Nat (settle-next W (settle-one W d ch) d) Lq) (settle-one W d ch)) true))
  (apply (current-members-dis (List.append Nat (settle-next W (settle-one W d ch) d) Lq) (settle-one W d ch) (List.cons Nat d (tbl-filter (current-members-nsb (:comps W)) (tbl-scan edge-cred (out-marked d) (:edges W)))) hs2 _ hrest2))
  (intros y hy)
  (cases inL (reach-mem y (List.append Nat (settle-next W (settle-one W d ch) d) Lq)))
  (case [true] (exact (Or.inl (rfl))))
  (case [false]
    (apply Or.inr)
    (simp only [reach-mem-cons Bool.or_eq_true] at hy)
    (cases hy)
    (case [inl z]
      (have ey := (Nat.eq_of_beq_eq_true z))
      (rw [ey]) (rw [ey] at inL)
      (exact (current-members-dis-one xm B (List.append Nat (settle-next W (settle-one W d ch) d) Lq) (settle-one W d ch) d J2 subx nhd hasd inL FD)))
    (case [inr z]
      (have p := (current-members-rm-filter-of (current-members-nsb (:comps W)) y (tbl-scan edge-cred (out-marked d) (:edges W)) z))
      (have hc := (And.left p))
      (have nb := (And.right p)) (simp only [current-members-nsb] at nb)
      (have hy1 := (current-members-ns-has (:comps W) y (bnot-true _ nb)))
      (have hy2 (= (tbl-has comp-id y (:comps (settle-one W d ch))) true)) (rw [current-members-has-settle-one]) (exact hy1)
      (have hr (= (ready-id (settle-one W d ch) y) false))
      (cases q (ready-id (settle-one W d ch) y))
      (case [false] (rfl))
      (case [true]
        (have f := (hk-rm-filter (ready-id (settle-one W d ch)) y (tbl-scan edge-cred (out-marked d) (:edges W)) hc q))
        (have f1 (= (reach-mem y (settle-next W (settle-one W d ch) d)) true)) (simp only [settle-next]) (exact f)
        (have f2 := (rm-app-l y (settle-next W (settle-one W d ch) d) Lq f1))
        (rw [inL] at f2) (cases f2))
      (have wif := (current-members-cred-wif W d ch y hg h7 hc hr))
      (have hdepy (forall [e :- EdgeRow] (=> (List.Mem e (:edges (settle-one W d ch))) (= (:debtor e) y) (= (Nat.beq (:kind e) ek-dep) true)
                                             (Or (= (current-members-dx (:comps (settle-one W d ch)) (:tasks (settle-one W d ch)) (:runs (settle-one W d ch)) e) true) (= (current-members-free (List.append Nat (settle-next W (settle-one W d ch) d) Lq) (settle-one W d ch) (:id e)) true)))))
      (intros e me de hk)
      (apply Or.inl)
      (apply (current-members-dep-wait (settle-one W d ch) e hs2 _ _ hk))
      (rw [de]) (exact hy2)
      (rw [de]) (exact wif)
      (exact (current-members-dis-one xm B (List.append Nat (settle-next W (settle-one W d ch) d) Lq) (settle-one W d ch) y J2 subx (nhc y z) hy2 inL hdepy))))
  (exact (current-members-intro (List.append Nat (settle-next W (settle-one W d ch) d) Lq) (settle-one W d ch) hs2 hfin)))

;; ===========================================================================
;; The settle loop and settle
;; ===========================================================================
(a/theorem current-members-ready-ns [W :- World, y :- Nat] (=> (= (ready-id W y) true) (= (tbl-all (hk-sif y) (:comps W)) false))
  (intro hr)
  (cases q (tbl-all (hk-sif y) (:comps W)))
  (case [false] (rfl))
  (case [true]
    (cases hf (comp-find W y))
    (case [none] (simp only [ready-id hf opt-test] at hr) (cases hr))
    (case [some c]
      (simp only [ready-id hf opt-test settle-ready comp-live Bool.and_eq_true] at hr)
      (have mc := (tbl-find-mem CompRow comp-id y c (:comps W) hf))
      (have ic (= (:id c) y)) (exact (tbl-find-id CompRow comp-id y c (:comps W) hf))
      (have ic2 (= (Nat.beq (:id c) y) true)) (rw [ic]) (exact (Nat.beq_refl y))
      (have s := (tbl-all-mem CompRow _ c (:comps W) q mc))
      (simp only [hk-sif ic2 Bool.not_true Bool.false_or hk-strong Bool.or_eq_true] at s)
      (cases s)
      (case [inl z] (have ni := (bnot-true _ (And.left (And.left hr)))) (rw [z] at ni) (cases ni))
      (case [inr z]
        (have l := (comp-facts-lt-of _ _ z))
        (have e := (Nat.eq_of_beq_eq_true (And.left (And.right (And.left hr)))))
        (omega)))))
(a/theorem current-members-q-next [xm :- (List Nat), B :- (List CompRow), W :- World, d :- Nat, ch :- Bool, t :- (List Nat)]
  (=> (current-members-J xm B (settle-one W d ch))
      (forall [y :- Nat] (=> (= (reach-mem y t) true) (= (tbl-all (hk-sif y) B) false)))
      (forall [y :- Nat] (=> (= (reach-mem y (List.append Nat t (settle-next W (settle-one W d ch) d))) true) (= (tbl-all (hk-sif y) B) false))))
  (intros hj0 hq y hy)
  (have hj := (current-members-J-of xm B (settle-one W d ch) hj0))
  (rw [reach-mem-append] at hy) (simp only [Bool.or_eq_true] at hy)
  (cases hy)
  (case [inl z] (exact (hq y z)))
  (case [inr z]
    (simp only [settle-next] at z)
    (have p := (current-members-rm-filter-of (ready-id (settle-one W d ch)) y (tbl-scan edge-cred (out-marked d) (:edges W)) z))
    (have ns := (current-members-ready-ns (settle-one W d ch) y (And.right p)))
    (cases q (tbl-all (hk-sif y) B))
    (case [false] (rfl))
    (case [true] (have s := ((And.left hj) y q)) (rw [ns] at s) (cases s))))
(a/theorem current-members-settle-loop [xm :- (List Nat), B :- (List CompRow), fuel :- (List Nat)]
  (forall [W :- World, q :- (List Nat)]
    (=> (= (comp-facts W) true) (= (i7-idle W) true) (current-members-J xm B W)
        (forall [y :- Nat] (=> (= (reach-mem y q) true) (= (tbl-all (hk-sif y) B) false)))
        (= (current-members (List.append Nat q xm) W) true) (= (:rest (settle-loop fuel W q)) (List.nil Nat))
        (= (current-members xm (:world (settle-loop fuel W q))) true)))
  (induction fuel)
  (case [nil]
    (intros W q hg h7 hj hq h hr)
    (simp only [settle-loop] at hr)
    (simp only [settle-loop])
    (rw [hr] at h) (exact h))
  (case [cons f0 f ih]
    (intros W q hg h7 hj hq h hr)
    (cases q)
    (case [nil] (simp only [settle-loop]) (exact h))
    (case [cons d t]
      (simp only [settle-loop] at hr)
      (simp only [settle-loop])
      (have h1 (= (current-members (List.cons Nat d (List.append Nat t xm)) W) true)) (exact h)
      (have s := (current-members-settle-step xm (List.append Nat t xm) B W d false hg h7 hj
                   (fn [y :- Nat, hy :- (= (reach-mem y xm) true)] (rm-app-r y t xm hy)) (hq d (current-members-rm-head2 d t)) h1))
      (apply (ih (settle-one W d false) (List.append Nat t (settle-next W (settle-one W d false) d)) (comp-facts-settle-one W d false hg) (i7-idle-settle-one W d false h7)
                 (current-members-J-settle-one xm B W d false hj)
                 (current-members-q-next xm B W d false t (current-members-J-settle-one xm B W d false hj)
                   (fn [y :- Nat, hy :- (= (reach-mem y t) true)] (hq y (hk-rm-cons y d t hy)))) _ hr))
      (exact (current-members-intro _ _ (current-members-well-formed _ _ s)
               (current-members-rest-xm _ _ _ (fn [y :- Nat, hy :- (= (reach-mem y (List.append Nat (settle-next W (settle-one W d false) d) (List.append Nat t xm))) true)]
                                   (rm-swap3 y _ t xm hy)) (current-members-rest-of _ _ s)))))))

;; ---- settle: the completed computation C is exempt on entry; ready, it settles and the queue empties; not
;; ready, it is waiting
(a/theorem current-members-settle-x [xm :- (List Nat), W :- World, C :- Nat, ch :- Bool]
  (=> (= (comp-facts W) true) (= (i7-idle W) true) (= (awake (:comps W) C) true) (current-members-J xm (:comps W) W) (current-members-nh W C)
      (= (tbl-has comp-id C (:comps W)) true) (= (current-members (List.cons Nat C xm) W) true)
      (= (current-members xm (settle W C ch)) true))
  (intros hg h7 ha hj hnh hhas h)
  (have hs := (comp-facts-well-formed W hg))
  (cases hr (ready-id W C))
  (case [false]
    (simp only [settle hr])
    (have hfin (= (current-members-rest xm W) true))
    (apply (current-members-dis xm W (List.cons Nat C (List.nil Nat)) hs _ (current-members-rest-of _ W h)))
    (intros y hy)
    (simp only [reach-mem-cons reach-mem Bool.or_false] at hy)
    (have ey := (Nat.eq_of_beq_eq_true hy)) (rw [ey])
    (cases inL (reach-mem C xm))
    (case [true] (exact (Or.inl (rfl))))
    (case [false]
      (apply Or.inr)
      (have wif := (hk-wif-nready W C hg ha hr))
      (have hdep (forall [e :- EdgeRow] (=> (List.Mem e (:edges W)) (= (:debtor e) C) (= (Nat.beq (:kind e) ek-dep) true)
                                            (Or (= (current-members-dx (:comps W) (:tasks W) (:runs W) e) true) (= (current-members-free xm W (:id e)) true)))))
      (intros e me de hk)
      (apply Or.inl)
      (apply (current-members-dep-wait W e hs _ _ hk))
      (rw [de]) (exact hhas)
      (rw [de]) (exact wif)
      (exact (current-members-dis-one xm (:comps W) xm W C hj (fn [y2 :- Nat, hy2 :- (= (reach-mem y2 xm) true)] hy2) hnh hhas inL hdep)))
    (exact (current-members-intro xm W hs hfin)))
  (case [true]
    (simp only [settle hr settle-res])
    (have J2 := (current-members-J-settle-one xm (:comps W) W C ch hj))
    (have s := (current-members-settle-step xm xm (:comps W) W C ch hg h7 hj (fn [y2 :- Nat, hy2 :- (= (reach-mem y2 xm) true)] hy2) (current-members-ready-ns W C hr) h))
    (have hnil (forall [y :- Nat] (=> (= (reach-mem y (List.nil Nat)) true) (= (tbl-all (hk-sif y) (:comps W)) false))))
    (intros y hy) (simp [reach-mem] at hy)
    (have hqn := (current-members-q-next xm (:comps W) W C ch (List.nil Nat) J2 hnil))
    (have rn := (hk-rest-nil W C ch (settle-done-ok W C ch hs)))
    (simp only [settle-res] at rn)
    (exact (current-members-settle-loop xm (:comps W) (settle-fuel W) (settle-one W C ch) (settle-next W (settle-one W C ch) C)
             (comp-facts-settle-one W C ch hg) (i7-idle-settle-one W C ch h7) J2 hqn s rn))))

;; ---- the base facts of J at a world where current-members holds without exemption of the ids in question
(a/theorem current-members-CD-base [xm :- (List Nat), w :- World]
  (=> (= (current-members xm w) true)
      (And (forall [y :- Nat] (=> (= (tbl-has comp-id y (:comps w)) true) (= (current-members-free xm w y) true)))
           (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (Or (= (Nat.beq (:kind e) ek-dep) true) (Or (= (tbl-has comp-id (:debtor e) (:comps w)) false) (Or (= (reach-mem (:debtor e) xm) true) (= (current-members-free xm w (:id e)) true))))))))
  (intro h)
  (have hs := (current-members-well-formed xm w h))
  (have hr := (current-members-rest-of xm w h))
  (apply And.intro)
  (intros y hy)
  (apply (current-members-free-noedge xm w y hr))
  (cases q (tbl-has edge-id y (:edges w)))
  (case [false] (rfl))
  (case [true] (have z := (current-members-edge-not-comp w y hs q)) (rw [hy] at z) (cases z))
  (intros e me)
  (cases hk (Nat.beq (:kind e) ek-dep))
  (case [true] (exact (Or.inl (rfl))))
  (case [false]
    (apply Or.inr)
    (cases hh (tbl-has comp-id (:debtor e) (:comps w)))
    (case [false] (exact (Or.inl (rfl))))
    (case [true]
      (apply Or.inr)
      (cases hx (reach-mem (:debtor e) xm))
      (case [true] (exact (Or.inl (rfl))))
      (case [false]
        (apply Or.inr)
        (apply (current-members-free-by xm w (:id e)))
        (intros b r mb mr ir hxo hcur hmem hxx)
        (have u := (current-members-r-use xm w b r hr mb mr ir))
        (have ob := (And.right u))
        (have hxok (= (reach-mem (:of (current-members-run-key r)) xm) false)) (exact hxo)
        (simp only [current-members-ob hxok hcur Bool.not_true Bool.false_or Bool.and_eq_true] at ob)
        (have hx2 := (tbl-all-mem Nat _ (:id e) (act-contrib b) (And.right ob) (Iff.mp (reach-mem-iff (:id e) (act-contrib b)) hmem)))
        (simp only [current-members-x hxx Bool.false_or Bool.and_eq_true] at hx2)
        (have ek := (tbl-all-mem EdgeRow _ e (:edges w) (And.right hx2) me))
        (simp only [current-members-eok Nat.beq_refl Bool.not_true Bool.false_or Bool.and_eq_true] at ek)
        (have m := (And.right ek))
        (simp only [hx Bool.false_or current-members-m hh Bool.not_true hk Bool.false_and Bool.and_false] at m)
        (cases m)))))

;; ===========================================================================
;; T12: complete-body and complete-raw
;; ===========================================================================

;; ---- i10-current-exempt at the world after complete-body (the four cases of i10's cmp-* lemmas, without the tail)
(a/theorem current-members-i10-current-exempt-body [gxz :- (List Nat), gkz :- (List Nat), w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (List.Mem r (:runs w)) (= (i10-current-exempt gxz gkz w) true) (= (i10-current-exempt gxz gkz (:world (complete-body (run-upd w (:id r) run-complete-row) r res chg))) true))
  (intros mr h)
  (have hs := (i10-current-exempt-well-formed gxz gkz w h))
  (have ef (= (comp-find (run-upd w (:id r) run-complete-row) (:of r)) (comp-find w (:of r)))) (rfl)
  (have et (= (task-find (run-upd w (:id r) run-complete-row) (:of r)) (task-find w (:of r)))) (rfl)
  (cases hc (comp-find w (:of r)))
  (case [none]
    (have h0 := (i10-current-exempt-kill gxz gkz w (:id r) run-complete-row run-complete-row-id (run-complete-i10-current-run-key (:released w)) (kill-none gxz gkz w r hs mr hc) h))
    (cases hk (task-find w (:of r)))
    (case [none] (simp only [complete-body ef hc et hk]) (exact h0))
    (case [some k]
      (simp only [complete-body ef hc et hk complete-task])
      (exact (i10-current-exempt-nat-fold gxz gkz (fire-edge res) (i10-current-exempt-fire-edge gxz gkz res) _ _
               (i10-current-exempt-cancel-res gxz gkz _ r (i10-current-exempt-task-upd gxz gkz _ (:id k) (task-result-row res) (task-result-row-id res)
                                              (fn [t :- TaskRow] (Eq.refl (i10-current-task-key t))) h0))))))
  (case [some c]
    (cases he (Nat.beq (:epoch r) (:epoch c)))
    (case [false]
      (have h0 := (i10-current-exempt-kill gxz gkz w (:id r) run-complete-row run-complete-row-id (run-complete-i10-current-run-key (:released w)) (kill-stale gxz gkz w r c hs mr hc he) h))
      (simp only [complete-body ef hc he]) (exact h0))
    (case [true]
      (have mc := (tbl-find-mem CompRow comp-id (:of r) c (:comps w) hc))
      (have ec (= (:id c) (:of r))) (exact (tbl-find-id CompRow comp-id (:of r) c (:comps w) hc))
      (have h0 := (i10-current-exempt-kill (List.cons Nat (:of r) gxz) gkz w (:id r) run-complete-row run-complete-row-id (run-complete-i10-current-run-key (:released w))
                    (kill-cur gxz gkz w r hs mr) (i10-current-exempt-gx-cons gxz gkz (:of r) w h)))
      (have h0c (= (i10-current-exempt (List.cons Nat (:id c) gxz) gkz (run-upd w (:id r) run-complete-row)) true)) (rw [ec]) (exact h0)
      (have ee (= (:epoch c) (:epoch r))) (exact (Eq.symm (Nat.eq_of_beq_eq_true he)))
      (have mc0 (List.Mem c (:comps (run-upd w (:id r) run-complete-row)))) (exact mc)
      (simp only [complete-body ef hc he complete-comp])
      (exact (i10-current-exempt-settle gxz gkz _ (:id c) _ (i10-current-exempt-drop-edges gxz gkz _ (keep-completed-edge c) (i10-current-exempt-cancel-res gxz gkz _ r (i10-current-exempt-result gxz gkz (run-upd w (:id r) run-complete-row) c res chg (:epoch r) h0c mc0 ee))))))))

;; ---- a row edit of computation x with x exempt: only identity, pending and the epoch bound are needed
(a/theorem current-members-all-upd-other [P :- (=> CompRow Bool), x :- Nat, f :- (=> CompRow CompRow), cs :- (List CompRow)]
  (=> (forall [c :- CompRow] (=> (= (Nat.beq (comp-id c) x) true) (= (P (f c)) true))) (= (tbl-all P cs) true)
      (= (tbl-all P (tbl-upd comp-id x f cs)) true))
  (induction cs)
  (case [nil] (intros hp h) (simp only [tbl-upd tbl-all]))
  (case [cons hd t ih]
    (intros hp h)
    (simp only [tbl-all Bool.and_eq_true] at h)
    (cases hx (Nat.beq (comp-id hd) x))
    (case [true] (simp only [tbl-upd hx tbl-all Bool.and_eq_true]) (exact (And.intro (hp hd hx) (ih hp (And.right h)))))
    (case [false] (simp only [tbl-upd hx tbl-all Bool.and_eq_true]) (exact (And.intro (And.left h) (ih hp (And.right h)))))))
(a/theorem current-members-comp-upd-x [xm :- (List Nat), w :- World, x :- Nat, f :- (=> CompRow CompRow),
                           hid :- (forall [c :- CompRow] (= (comp-id (f c)) (comp-id c))),
                           hp :- (forall [c :- CompRow] (= (:pending (f c)) (:pending c))),
                           hep :- (forall [c :- CompRow] (<= (:epoch c) (:epoch (f c))))]
  (=> (= (current-members xm w) true) (= (current-members (List.cons Nat x xm) (comp-upd w x f)) true))
  (intro h)
  (have hs := (current-members-well-formed xm w h))
  (have h0 := (current-members-rest-of _ w (current-members-xm-cons xm x w h)))
  (have a1 (forall [y :- Nat] (=> (< y (:next-id w)) (= (tbl-has comp-id y (:comps (comp-upd w x f))) true) (= (tbl-has comp-id y (:comps w)) true))))
  (intros y hy q) (exact (Eq.trans (Eq.symm (tbl-has-upd CompRow comp-id x y f hid (:comps w))) q))
  (have a2 (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y (List.cons Nat x xm)) false) (= (tbl-all (hk-wif y) (:comps w)) true)
                                 (= (tbl-all (hk-wif y) (:comps (comp-upd w x f))) true))))
  (intros y hy hx q)
  (simp only [reach-mem-cons Bool.or_eq_false_iff] at hx)
  (have hpw (forall [c :- CompRow] (=> (= (Nat.beq (comp-id c) x) true) (= (hk-wif y (f c)) true))))
  (intros c hc)
  (have i1 (= (Nat.beq (:id (f c)) y) false))
  (have e1 (= (:id (f c)) (:id c))) (exact (hid c))
  (rw [e1]) (have e2 (= (:id c) x)) (exact (Nat.eq_of_beq_eq_true hc)) (rw [e2]) (rw [beq-comm]) (exact (And.left hx))
  (simp only [hk-wif i1 Bool.not_false Bool.true_or])
  (exact (current-members-all-upd-other (hk-wif y) x f (:comps w) hpw q))
  (have a5 (forall [k2 :- CurrentMembersRunKey] (=> (< (:of k2) (:next-id w)) (= (reach-mem (:of k2) (List.cons Nat x xm)) false) (= (tbl-all (current-members-cs k2) (:comps w)) true)
                                  (= (tbl-all (current-members-cs k2) (:comps (comp-upd w x f))) true))))
  (intros k2 hy hx q)
  (simp only [reach-mem-cons Bool.or_eq_false_iff] at hx)
  (have hpw (forall [c :- CompRow] (=> (= (Nat.beq (comp-id c) x) true) (= (current-members-cs k2 (f c)) true))))
  (intros c hc)
  (have i1 (= (Nat.beq (:id (f c)) (:of k2)) false))
  (have e1 (= (:id (f c)) (:id c))) (exact (hid c))
  (rw [e1]) (have e2 (= (:id c) x)) (exact (Nat.eq_of_beq_eq_true hc)) (rw [e2]) (rw [beq-comm]) (exact (And.left hx))
  (simp only [current-members-cs i1 Bool.not_false Bool.true_or])
  (exact (current-members-all-upd-other (current-members-cs k2) x f (:comps w) hpw q))
  (have hrk (forall [r2 :- RunRow] (=> (List.Mem r2 (:runs (comp-upd w x f)))
                                       (Or (= (Nat.ble (:next-id w) (:id r2)) true) (= (tbl-any (current-members-rkq r2) (:runs w)) true)))))
  (intros r2 m) (exact (Or.inr (any-elim-of RunRow (current-members-rkq r2) r2 (:runs w) m (current-members-rkq-refl r2))))
  (exact (current-members-intro _ _ (well-formed-comp-upd w x f hid hp hs)
           (current-members-rest-rel-x (List.cons Nat x xm) w (comp-upd w x f) (current-members-db-of w hs) a1 a2
             (fn [y :- Nat, hy :- (< y (:next-id w)), hx :- (= (reach-mem y (List.cons Nat x xm)) false), q :- (= (tbl-all (current-members-tk (:runs w) y) (:tasks w)) true)] q)
             (rfl)
             (current-members-hef-all (List.cons Nat x xm) w (:edges w) (fn [y :- Nat, q :- (= (tbl-has edge-id y (:edges w)) true)] q))
             (current-members-heb-of (List.cons Nat x xm) w (:edges w) (current-members-heb-refl (:edges w))) (Nat.le_refl _)
             (current-members-c2-upd w x f hid hep) (current-members-c3-upd w x f hid hep) a5 hrk h0))))

;; ---- a computation that is not strong has no current holder
(a/theorem current-members-nh-ns [xm :- (List Nat), W :- World, c :- Nat]
  (=> (= (comp-facts W) true) (= (acts-alive W) true) (= (current-members-rest xm W) true) (= (tbl-all (hk-sif c) (:comps W)) false) (current-members-nh W c))
  (intros hg haa hr hns)
  (have hs := (comp-facts-well-formed W hg))
  (apply current-members-nh-mk)
  (intros a r ma mr ir ho hc)
  (apply (any-elim CompRow (current-members-cur (current-members-run-key r)) _ (:comps W) hc))
  (intros c2 mc2 hq)
  (simp only [current-members-cur current-members-run-key Bool.and_eq_true] at hq)
  (have ic (= (:id c2) c)) (exact (Eq.trans (Nat.eq_of_beq_eq_true (And.left hq)) ho))
  (cases st (hk-strong c2))
  (case [true]
    (have u := (comp-facts-same-id W c2 hk-strong hs mc2 st))
    (have t (= (tbl-all (hk-sif c) (:comps W)) true))
    (apply (tbl-all-mono CompRow _ (hk-sif c) _ (:comps W) u))
    (intros q hq2)
    (cases hx (Nat.beq (:id q) c))
    (case [false] (simp only [hk-sif hx Bool.not_false Bool.true_or]))
    (case [true]
      (have hx2 (= (Nat.beq (comp-id q) (:id c2)) true)) (rw [ic]) (exact hx)
      (simp only [same-id-then hx2 Bool.not_true Bool.false_or] at hq2)
      (simp only [hk-sif hx hq2 Bool.not_true Bool.false_or]))
    (rw [hns] at t) (cases t))
  (case [false]
    (have p := (gdk-parts _ _ _ (comp-facts-rest-of W hg)))
    (have qa := (And.right p)) (rw [all-gdkeys] at qa)
    (have pc := (comp-facts-c-parts _ _ _ (tbl-all-mem CompRow (fn [x :- CompRow] (comp-facts-c (:runs W) (:next-id W) (gdkey x))) c2 (:comps W) qa mc2)))
    (have dl := (And.left pc)) (simp only [comp-facts-dle gdkey Bool.and_eq_true] at dl)
    (have l1 := (comp-facts-le-of _ _ (And.left dl)))
    (cases hde (Nat.beq (:done-epoch c2) (:epoch c2)))
    (case [false]
      (have ne := (Nat.ne_of_beq_eq_false hde))
      (have lt (= (Nat.blt (:done-epoch c2) (:epoch c2)) true)) (apply comp-facts-blt-of) (omega)
      (simp only [hk-strong lt Bool.or_true] at st) (cases st))
    (case [true]
      (have n1 := (current-members-nh-done xm W c2 hg haa hr mc2 hde))
      (exact (current-members-nh-use W (:id c2) n1 a r ma mr ir (Eq.trans ho (Eq.symm ic)) hc)))))

;; ---- J at the settle start, and the move of its base facts
(a/theorem current-members-J-init [xm :- (List Nat), xm2 :- (List Nat), W :- World]
  (=> (= (comp-facts W) true) (= (acts-alive W) true) (= (current-members-rest xm2 W) true)
      (forall [y :- Nat] (=> (= (tbl-has comp-id y (:comps W)) true) (= (current-members-free xm W y) true)))
      (forall [e :- EdgeRow] (=> (List.Mem e (:edges W)) (Or (= (Nat.beq (:kind e) ek-dep) true) (Or (= (tbl-has comp-id (:debtor e) (:comps W)) false) (Or (= (reach-mem (:debtor e) xm) true) (= (current-members-free xm W (:id e)) true))))))
      (current-members-J xm (:comps W) W))
  (intros hg haa hr hC hD)
  (apply current-members-J-mk)
  (apply And.intro) (intros c s) (exact s)
  (apply And.intro) (intros c s) (exact (current-members-nh-ns xm2 W c hg haa hr s))
  (apply And.intro) (exact hC)
  (apply And.intro) (exact hD)
  (intro y) (rfl))
(a/theorem current-members-CD-move [xm :- (List Nat), w :- World, w2 :- World]
  (=> (current-members-fm w w2) (forall [e :- EdgeRow] (=> (List.Mem e (:edges w2)) (List.Mem e (:edges w))))
      (forall [y :- Nat] (= (tbl-has comp-id y (:comps w2)) (tbl-has comp-id y (:comps w))))
      (And (forall [y :- Nat] (=> (= (tbl-has comp-id y (:comps w)) true) (= (current-members-free xm w y) true)))
           (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (Or (= (Nat.beq (:kind e) ek-dep) true) (Or (= (tbl-has comp-id (:debtor e) (:comps w)) false) (Or (= (reach-mem (:debtor e) xm) true) (= (current-members-free xm w (:id e)) true)))))))
      (And (forall [y :- Nat] (=> (= (tbl-has comp-id y (:comps w2)) true) (= (current-members-free xm w2 y) true)))
           (forall [e :- EdgeRow] (=> (List.Mem e (:edges w2)) (Or (= (Nat.beq (:kind e) ek-dep) true) (Or (= (tbl-has comp-id (:debtor e) (:comps w2)) false) (Or (= (reach-mem (:debtor e) xm) true) (= (current-members-free xm w2 (:id e)) true))))))))
  (intros hf he hhas hcd)
  (apply And.intro)
  (intros y hy) (exact (fm-free xm w w2 y hf ((And.left hcd) y (Eq.trans (Eq.symm (hhas y)) hy))))
  (intros e2 me2)
  (have z := ((And.right hcd) e2 (he e2 me2)))
  (cases z)
  (case [inl z1] (exact (Or.inl z1)))
  (case [inr z1]
    (apply Or.inr)
    (cases z1)
    (case [inl z2] (apply Or.inl) (rw [(hhas (:debtor e2))]) (exact z2))
    (case [inr z2]
      (apply Or.inr)
      (cases z2)
      (case [inl z3] (exact (Or.inl z3)))
      (case [inr z3] (exact (Or.inr (fm-free xm w w2 (:id e2) hf z3)))))))
(a/theorem current-members-fold-acts [f :- (=> World Nat World), hf :- (forall [w :- World, x :- Nat] (= (:acts (f w x)) (:acts w))), xs :- (List Nat)]
  (forall [w :- World] (= (:acts (nat-fold f w xs)) (:acts w)))
  (induction xs)
  (case [nil] (intro w) (simp only [nat-fold]))
  (case [cons y t ih] (intro w) (simp only [nat-fold]) (exact (Eq.trans (ih (f w y)) (hf w y)))))
(a/theorem current-members-fold-runs [f :- (=> World Nat World), hf :- (forall [w :- World, x :- Nat] (= (:runs (f w x)) (:runs w))), xs :- (List Nat)]
  (forall [w :- World] (= (:runs (nat-fold f w xs)) (:runs w)))
  (induction xs)
  (case [nil] (intro w) (simp only [nat-fold]))
  (case [cons y t ih] (intro w) (simp only [nat-fold]) (exact (Eq.trans (ih (f w y)) (hf w y)))))
(a/theorem current-members-aa-cancel-res [w :- World, r :- RunRow] (=> (= (acts-alive w) true) (= (acts-alive (cancel-res w r)) true))
  (intro h)
  (simp only [acts-alive] at h)
  (simp only [acts-alive cancel-res])
  (rw [(current-members-fold-acts res-cancel (fn [w2 :- World, x2 :- Nat] (Eq.refl (:acts w2))) (:resources r) w)])
  (rw [(current-members-fold-runs res-cancel (fn [w2 :- World, x2 :- Nat] (Eq.refl (:runs w2))) (:resources r) w)])
  (exact h))

;; ---- the computation case of complete-body (w is the world after the run is made done)
(a/theorem current-members-settle-prefix [xm :- (List Nat), W :- World, c :- CompRow, changed :- Bool]
  (=> (= (comp-facts W) true) (= (i7-idle W) true) (= (awake (:comps W) (:id c)) true) (= (acts-alive W) true)
      (And (forall [y :- Nat] (=> (= (tbl-has comp-id y (:comps W)) true) (= (current-members-free xm W y) true)))
           (forall [e :- EdgeRow] (=> (List.Mem e (:edges W)) (Or (= (Nat.beq (:kind e) ek-dep) true) (Or (= (tbl-has comp-id (:debtor e) (:comps W)) false) (Or (= (reach-mem (:debtor e) xm) true) (= (current-members-free xm W (:id e)) true)))))))
      (current-members-nh W (:id c)) (= (tbl-has comp-id (:id c) (:comps W)) true)
      (= (current-members (List.cons Nat (:id c) xm) W) true)
      (= (current-members xm (settle (drop-edges W (keep-completed-edge c)) (:id c) changed)) true))
  (intros g1 s1 a1 aa1 cd0 nh has0 h1)
  (have free (forall [e :- EdgeRow] (=> (List.Mem e (:edges W)) (= ((keep-completed-edge c) e) false) (= (current-members-free (List.cons Nat (:id c) xm) W (:id e)) true))))
  (intros e m hp)
  (have dep := (dropped-prefix-dep c e hp))
  (apply (current-members-free-by (List.cons Nat (:id c) xm) W (:id e)))
  (intros b q mb mq hid hx cur mem nx)
  (have ob := (current-members-ob-use (List.cons Nat (:id c) xm) W b q (:id e) e (current-members-rest-of (List.cons Nat (:id c) xm) W h1) mb mq hid hx cur mem nx m (rfl)))
  (have shape := (And.left ob))
  (simp only [current-members-s Bool.and_eq_true] at shape)
  (have same := (And.left (And.right shape)))
  (simp only [(And.left dep) Nat.beq_refl Bool.not_true Bool.false_or Nat.beq_eq] at same)
  (exact (current-members-nh-use W (:id c) nh b q mb mq hid (Eq.trans (Eq.symm same) (And.right dep)) cur))
  (have h2 := (current-members-drop-edges (List.cons Nat (:id c) xm) W (keep-completed-edge c) (completed-drop-ok xm W c) free h1))
  (have fm := (fm-drop-edges W (keep-completed-edge c)))
  (have has2 (forall [y :- Nat] (= (tbl-has comp-id y (:comps (drop-edges W (keep-completed-edge c)))) (tbl-has comp-id y (:comps W)))))
  (intro y) (exact (has-resync _ _ y))
  (have cd2 := (current-members-CD-move xm W (drop-edges W (keep-completed-edge c)) fm
                (fn [e :- EdgeRow, m :- (List.Mem e (:edges (drop-edges W (keep-completed-edge c))))] (filter-mem EdgeRow (keep-completed-edge c) e (:edges W) m))
                has2 cd0))
  (have g2 := (comp-facts-drop-edges W (keep-completed-edge c) g1))
  (have j2 := (current-members-J-init xm (List.cons Nat (:id c) xm) (drop-edges W (keep-completed-edge c)) g2 aa1 (current-members-rest-of _ _ h2) (And.left cd2) (And.right cd2)))
  (exact (current-members-settle-x xm (drop-edges W (keep-completed-edge c)) (:id c) changed g2 (i7-idle-drop-edges W (keep-completed-edge c) s1)
           (Eq.trans (awake-resync _ _ _) a1) j2 (current-members-nh-fm W _ (:id c) fm nh)
           (Eq.trans (has2 (:id c)) has0) h2)))

(a/theorem current-members-complete-comp-x [xm :- (List Nat), w :- World, r :- RunRow, c :- CompRow, res :- RunResult, chg :- Bool]
  (=> (= (Bool.or (Bool.not (comp-facts-cce w r)) (tbl-all (comp-facts-noal (:of r) (:epoch r)) (:runs w))) true)
      (= (comp-facts w) true) (= (i7-idle w) true) (= (awake (:comps w) (:of r)) true) (= (acts-alive w) true)
      (= (comp-find w (:of r)) (Option.some CompRow c)) (= (Nat.beq (:epoch r) (:epoch c)) true)
      (And (forall [y :- Nat] (=> (= (tbl-has comp-id y (:comps w)) true) (= (current-members-free xm w y) true)))
           (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (Or (= (Nat.beq (:kind e) ek-dep) true) (Or (= (tbl-has comp-id (:debtor e) (:comps w)) false) (Or (= (reach-mem (:debtor e) xm) true) (= (current-members-free xm w (:id e)) true)))))))
      (= (current-members xm w) true)
      (= (current-members xm (:world (complete-comp w r c res chg))) true))
  (intros hpre hg h7 ha haa hc he hcd h)
  (have ic (= (:id c) (:of r))) (exact (tbl-find-id CompRow comp-id (:of r) c (:comps w) hc))
  (have hc2 (= (comp-find w (:id c)) (Option.some CompRow c))) (rw [ic]) (exact hc)
  (have g1 := (comp-facts-cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r (hk-comp-facts-result w r c res chg hpre hg hc he)))
  (have s1 := (i7-idle-cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r (i7-idle-comp-upd-m w (:id c) (comp-result-row res chg (:epoch r)) (comp-result-row-id res chg (:epoch r))
                                   (comp-result-row-pending res chg (:epoch r)) (comp-result-row-nsl res chg (:epoch r)) (comp-result-row-kcl res chg (:epoch r)) h7)))
  (have hx1 := (current-members-comp-upd-x xm w (:id c) (comp-result-row res chg (:epoch r)) (comp-result-row-id res chg (:epoch r)) (comp-result-row-pending res chg (:epoch r))
                 (fn [q :- CompRow] (Nat.le_refl (:epoch q))) h))
  (have h1 := (current-members-cancel-res (List.cons Nat (:id c) xm) (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r hx1))
  (have a1 (= (awake (:comps (cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r)) (:id c)) true))
  (rw [hk-comps-cancel-res]) (simp only [awake comp-upd set-comps]) (simp only [awake] at ha) (rw [ic])
  (exact (hk-cs-upd (not-idle-if-id (:of r)) (comp-result-row res chg (:epoch r)) (hk-aw-result (:of r) res chg (:epoch r)) (:of r) (:comps w) ha))
  (have haa1 (= (acts-alive (comp-upd w (:id c) (comp-result-row res chg (:epoch r)))) true)) (exact haa)
  (have aa1 := (current-members-aa-cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r haa1))
  (have hhas (forall [y :- Nat] (= (tbl-has comp-id y (:comps (cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r))) (tbl-has comp-id y (:comps w)))))
  (intro y) (rw [hk-comps-cancel-res]) (exact (tbl-has-upd CompRow comp-id (:id c) y (comp-result-row res chg (:epoch r)) (comp-result-row-id res chg (:epoch r)) (:comps w)))
  (have hee (= (:edges (cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r)) (:edges w))) (exact (edges-res-fold (:resources r) (comp-upd w (:id c) (comp-result-row res chg (:epoch r)))))
  (have sub (forall [e :- EdgeRow] (=> (List.Mem e (:edges (cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r))) (List.Mem e (:edges w)))))
  (rw [hee]) (intros e m) (exact m)
  (have cd0 := (current-members-CD-move xm w (cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r)
                 (fm-trans _ _ _ (fm-comp-upd w (:id c) (comp-result-row res chg (:epoch r)) (comp-result-row-id res chg (:epoch r)) (fn [q :- CompRow] (Nat.le_refl (:epoch q))))
                                 (fm-cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r))
                 sub hhas hcd))

  (have fr (= (comp-find (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) (:id c)) (Option.some CompRow ((comp-result-row res chg (:epoch r)) c))))
  (exact (tbl-find-upd-same CompRow comp-id (:id c) (comp-result-row res chg (:epoch r)) (comp-result-row-id res chg (:epoch r)) (:comps w) c hc2))
  (have mc1 := (tbl-find-mem CompRow comp-id (:id c) ((comp-result-row res chg (:epoch r)) c) (:comps (comp-upd w (:id c) (comp-result-row res chg (:epoch r)))) fr))
  (have mc0 (List.Mem ((comp-result-row res chg (:epoch r)) c) (:comps (cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r)))) (rw [hk-comps-cancel-res]) (exact mc1)
  (have de (= (Nat.beq (:done-epoch ((comp-result-row res chg (:epoch r)) c)) (:epoch ((comp-result-row res chg (:epoch r)) c))) true)) (exact he)
  (have n1 := (current-members-nh-done (List.cons Nat (:id c) xm) (cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r) ((comp-result-row res chg (:epoch r)) c) g1 aa1 (current-members-rest-of _ _ h1) mc0 de))
  (have nh (current-members-nh (cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r) (:id c))) (exact n1)
  (have has0 (= (tbl-has comp-id (:id c) (:comps (cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r))) true)) (rw [(hhas (:id c))]) (exact (tbl-find-has CompRow comp-id (:id c) c (:comps w) hc2))
  (simp only [complete-comp])
  (exact (current-members-settle-prefix xm _ c _ g1 s1 a1 aa1 cd0 nh has0 h1)))

;; ---- the facts of the world after the run is made done (as in marks-waiting-complete-raw-x)
(a/theorem current-members-pre-facts [w :- World, r :- RunRow]
  (=> (= (Bool.or (Bool.not (comp-facts-cce w r)) (tbl-all (comp-facts-u1 r) (:runs w))) true) (= (comp-facts w) true) (= (i7-idle w) true) (List.Mem r (:runs w)) (= (run-alive r) true)
      (And (= (comp-facts (run-upd w (:id r) run-complete-row)) true) (And (= (Bool.or (Bool.not (comp-facts-cce (run-upd w (:id r) run-complete-row) r)) (tbl-all (comp-facts-noal (:of r) (:epoch r)) (:runs (run-upd w (:id r) run-complete-row)))) true) (And (= (i7-idle (run-upd w (:id r) run-complete-row)) true) (= (awake (:comps (run-upd w (:id r) run-complete-row)) (:of r)) true)))))
  (intros hpre hg h7 mr hal)
  (have h0 := (comp-facts-run-upd-m w (:id r) run-complete-row run-complete-row-id run-complete-row-grm hg))
  (have ce (= (comp-facts-cce (run-upd w (:id r) run-complete-row) r) (comp-facts-cce w r))) (rfl)
  (have p2 (= (Bool.or (Bool.not (comp-facts-cce (run-upd w (:id r) run-complete-row) r)) (tbl-all (comp-facts-noal (:of r) (:epoch r)) (:runs (run-upd w (:id r) run-complete-row)))) true))
  (cases hc (comp-facts-cce w r))
  (case [false] (simp only [ce hc Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [hc Bool.not_true Bool.false_or] at hpre)
    (simp only [ce hc Bool.not_true Bool.false_or])
    (exact (comp-facts-noal-upd r (:runs w) hpre)))
  (have s0 := (i7-idle-run-upd-m w (:id r) run-complete-row run-complete-row-id run-complete-row-dwn run-complete-row-snk h7))
  (have p := (i7-idle-keys-ok-parts _ _ _ (i7-idle-rest-of w h7)))
  (have a := (tbl-all-mem RunRow _ r (:runs w) (And.left p) mr))
  (simp only [a7-one hal Bool.not_true Bool.false_or] at a)
  (have a0 (= (awake (:comps (run-upd w (:id r) run-complete-row)) (:of r)) true)) (exact a)
  (exact (And.intro h0 (And.intro p2 (And.intro s0 a0)))))

;; ---- current-members after complete-body, by the cases of the completed run's owner
(a/theorem current-members-complete-pre [xm :- (List Nat), gx :- (List Nat), gk :- (List Nat), w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (List.Mem r (:runs w)) (= (run-alive r) true) (= (tbl-any (act-of-run (:id r)) (:acts w)) false)
      (= (Bool.or (Bool.not (comp-facts-cce w r)) (tbl-all (comp-facts-u1 r) (:runs w))) true) (= (Nat.beq (:tag res) res-none) false)
      (= (i10-current-exempt gx gk w) true) (= (acts-parked w) true) (= (comp-facts w) true) (= (i7-idle w) true) (= (edge-kinds w) true) (= (current-members xm w) true)
      (= (current-members xm (:world (complete-body (run-upd w (:id r) run-complete-row) r res chg))) true))
  (intros mr hal hna hpre hn hg10 hga hg h7 he h)
  (have hs := (current-members-well-formed xm w h))
  (have tf := (current-members-tof-g gx gk w r hg10 mr))
  (have pf := (current-members-pre-facts w r hpre hg h7 mr hal))
  (have ef (= (comp-find (run-upd w (:id r) run-complete-row) (:of r)) (comp-find w (:of r)))) (rfl)
  (have et (= (task-find (run-upd w (:id r) run-complete-row) (:of r)) (task-find w (:of r)))) (rfl)
  (cases hc (comp-find w (:of r)))
  (case [none]
    (cases ht (task-find w (:of r)))
    (case [none]
      (have htk (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (reach-mem (:id t) xm) true))))
      (intros t mt et2)
      (have z := (has-of-mem TaskRow task-id t (:tasks w) mt))
      (have z2 := (tbl-find-none-has TaskRow task-id (:of r) (:tasks w) ht))
      (have ei (= (task-id t) (:of r))) (exact (tf t mt et2))
      (rw [ei z2] at z) (cases z)
      (have hk := (current-members-run-kill xm w (:id r) run-complete-row run-complete-row-id (fn [q :- RunRow] (Eq.refl (:of q))) (fn [q :- RunRow] (Eq.refl (:epoch q))) htk h))
      (simp only [complete-body ef hc et ht]) (exact hk))
    (case [some t0]
      (have it0 (= (:id t0) (:of r))) (exact (tbl-find-id TaskRow task-id (:of r) t0 (:tasks w) ht))
      (cases hxk (reach-mem (:of r) xm))
      (case [true]
        (have htk (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (reach-mem (:id t) xm) true))))
        (intros t mt et2) (rw [(tf t mt et2)]) (exact hxk)
        (have hk := (current-members-run-kill xm w (:id r) run-complete-row run-complete-row-id (fn [q :- RunRow] (Eq.refl (:of q))) (fn [q :- RunRow] (Eq.refl (:epoch q))) htk h))
        (simp only [complete-body ef hc et ht complete-task])
        (exact (current-members-nat-fold xm (fire-edge res) (current-members-fire-edge xm res) _ _
                 (current-members-cancel-res xm _ r (current-members-task-upd-m xm (run-upd w (:id r) run-complete-row) (:id t0) (task-result-row res) (task-result-row-id res)
                                          (fn [q :- TaskRow] (Eq.refl (:run q))) hk)))))
      (case [false]
        (have htk (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (reach-mem (:id t) (List.cons Nat (:of r) xm)) true))))
        (intros t mt et2) (rw [(tf t mt et2)]) (exact (current-members-rm-head2 (:of r) xm))
        (have hk := (current-members-run-kill (List.cons Nat (:of r) xm) w (:id r) run-complete-row run-complete-row-id (fn [q :- RunRow] (Eq.refl (:of q)))
                      (fn [q :- RunRow] (Eq.refl (:epoch q))) htk (current-members-xm-cons xm (:of r) w h)))
        (have ht2 := (tbl-find-has TaskRow task-id (:of r) t0 (:tasks w) ht))
        (have ne (= (tbl-has edge-id (:of r) (:edges w)) false))
        (cases q (tbl-has edge-id (:of r) (:edges w)))
        (case [false] (rfl))
        (case [true] (have z := (current-members-edge-not-task w (:of r) hs q)) (rw [ht2] at z) (cases z))
        (have fr0 := (current-members-free-noedge xm w (:of r) (current-members-rest-of xm w h) ne))
        (have frW := (fm-free xm w (run-upd w (:id r) run-complete-row) (:of r) (fm-run-upd w (:id r) run-complete-row (fn [q :- RunRow] (Eq.refl (current-members-run-key q)))) fr0))
        (have ekW := (edge-kinds-run-upd w (:id r) run-complete-row run-complete-row-id he))
        (have hcW (= (comp-find (run-upd w (:id r) run-complete-row) (:of r)) (Option.none CompRow))) (exact hc)
        (have htW (= (task-find (run-upd w (:id r) run-complete-row) (:of r)) (Option.some TaskRow t0))) (exact ht)
        (simp only [complete-body ef hc et ht])
        (rw [it0])
        (exact (current-members-complete-task-x xm (run-upd w (:id r) run-complete-row) r t0 res hcW htW hn frW ekW hk)))))
  (case [some c]
    (have chs := (tbl-find-has CompRow comp-id (:of r) c (:comps w) hc))
    (have htk (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (reach-mem (:id t) xm) true))))
    (intros t mt et2)
    (have z := (hk-task-not-comp w (:id t) hs (has-of-mem TaskRow task-id t (:tasks w) mt)))
    (have z2 (= (tbl-has comp-id (:id t) (:comps w)) true)) (rw [(tf t mt et2)]) (exact chs)
    (rw [z2] at z) (cases z)
    (have hk := (current-members-run-kill xm w (:id r) run-complete-row run-complete-row-id (fn [q :- RunRow] (Eq.refl (:of q))) (fn [q :- RunRow] (Eq.refl (:epoch q))) htk h))
    (cases hep (Nat.beq (:epoch r) (:epoch c)))
    (case [false] (simp only [complete-body ef hc hep]) (exact hk))
    (case [true]
      (simp only [complete-body ef hc hep])
      (have aaW := (acts-parked-acts-alive (run-upd w (:id r) run-complete-row) (acts-parked-run-upd-free w (:id r) run-complete-row run-complete-row-id hna hga)))
      (have cdW := (current-members-CD-move xm w (run-upd w (:id r) run-complete-row) (fm-run-upd w (:id r) run-complete-row (fn [q :- RunRow] (Eq.refl (current-members-run-key q)))) (fn [e :- EdgeRow, m :- (List.Mem e (:edges w))] m)
                     (fn [y :- Nat] (Eq.refl (tbl-has comp-id y (:comps w)))) (current-members-CD-base xm w h)))
      (have hcW (= (comp-find (run-upd w (:id r) run-complete-row) (:of r)) (Option.some CompRow c))) (exact hc)
      (exact (current-members-complete-comp-x xm (run-upd w (:id r) run-complete-row) r c res chg (And.left (And.right pf)) (And.left pf) (And.left (And.right (And.right pf)))
               (And.right (And.right (And.right pf))) aaW hcW hep cdW hk)))))

;; ---- complete-raw and T12
(tree/restate! H3 '[well-formed-retire-after])
(a/theorem current-members-complete-raw-x [xm :- (List Nat), hx :- (List Nat), gx :- (List Nat), gk :- (List Nat), w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (List.Mem r (:runs w)) (= (run-alive r) true) (= (tbl-any (act-of-run (:id r)) (:acts w)) false)
      (= (Bool.or (Bool.not (comp-facts-cce w r)) (tbl-all (comp-facts-u1 r) (:runs w))) true) (= (Nat.beq (:tag res) res-none) false)
      (= (i10-current-exempt gx gk w) true) (= (acts-parked w) true) (= (comp-facts w) true) (= (i7-idle w) true) (= (marks-waiting hx w) true) (= (edge-kinds w) true) (= (current-members xm w) true)
      (= (current-members xm (complete-raw w r res chg)) true))
  (intros mr hal hna hpre hn hg10 hga hg h7 hk he h)
  (have pf := (current-members-pre-facts w r hpre hg h7 mr hal))
  (have B := (current-members-complete-pre xm gx gk w r res chg mr hal hna hpre hn hg10 hga hg h7 he h))
  (have kb := (marks-waiting-complete-body-x hx (run-upd w (:id r) run-complete-row) r res chg (And.left (And.right pf)) (And.left pf) (And.left (And.right (And.right pf)))
                (And.right (And.right (And.right pf))) (marks-waiting-run-upd hx w (:id r) run-complete-row run-complete-row-id hk)))
  (have gb := (current-members-i10-current-exempt-body gx gk w r res chg mr hg10))
  (have eb := (edge-kinds-complete-body (run-upd w (:id r) run-complete-row) r res chg (edge-kinds-run-upd w (:id r) run-complete-row run-complete-row-id he)))
  (simp only [complete-raw])
  (exact (current-members-finalize-if-final xm hx _ (:of r) (marks-waiting-run-cascade hx _ _ (marks-waiting-retire-after hx _ (:id r) kb))
           (current-members-run-cascade-g xm hx gx gk _ _ (i10-current-exempt-retire-after gx gk _ (:id r) gb) (marks-waiting-retire-after hx _ (:id r) kb)
             (edge-kinds-retire-after _ (:id r) eb) (current-members-retire-after xm _ (:id r) B)))))
;; T12 complete keeps current-members (the result tag is ok or err: the step's guard `complete-refused`)
(a/theorem current-members-t12-complete [xm :- (List Nat), hx :- (List Nat), gx :- (List Nat), gk :- (List Nat), w :- World, st :- Nat, tag :- Nat, v :- Nat, chg :- Bool]
  (=> (= (res-tag-ok tag) true) (= (i10-current w) true) (= (i10-current-exempt gx gk w) true) (= (acts-parked w) true) (= (comp-facts w) true) (= (i7-idle w) true)
      (= (marks-waiting hx w) true) (= (edge-kinds w) true) (= (current-members xm w) true)
      (= (current-members xm (:world (t12-complete w st tag v chg))) true))
  (intros htag hg10r hg10 hga hg h7 hk he h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t12-complete ht refuse]) (exact h))
  (case [some r]
    (cases hn (run-normal r))
    (case [false] (simp only [t12-complete ht hn refuse]) (exact h))
    (case [true]
      (have mr := (And.left (tok-facts w st r ht)))
      (simp only [t12-complete ht hn accept])
      ;; §4.3: then the worker's router obligation
      (exact (current-members-oblig-done xm hx _ (:of r) (RunResult.mk tag v)
               (marks-waiting-complete-raw-x hx w r (RunResult.mk tag v) chg (comp-facts-u1-of-i10-current w r hg10r mr) hg h7 mr (normal-alive r hn) hk)
               (current-members-complete-raw-x xm hx gx gk w r (RunResult.mk tag v) chg mr (normal-alive r hn) (acts-parked-free-of-tok w st r hga ht)
                 (comp-facts-u1-of-i10-current w r hg10r mr) (tag-ok-none tag htag) hg10 hga hg h7 hk he h))))))
