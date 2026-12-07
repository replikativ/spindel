(ns ^:ansatz/lean spindel.proof.inv.members.raw
  "release-world for the h-mem2 bundle current-members (P11): the dropped host edges are no member edges; and the
  assembly over the 38 items: transition, host-guarded-transition and raw keep current-members on a world that satisfies chain-to-edge-kinds (current-members-raw)."
  (:require [ansatz.core :as a]
            [spindel.inv.members.raw :refer :all]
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
            [spindel.proof.inv.members.raw-lifts :refer :all]
            [spindel.inv.members.complete :refer :all]
            [spindel.proof.inv.members.complete :refer :all]))

;; ---- a host edge (observe, or a wait of creditor 0) is no member edge: its id is free
(a/theorem current-members-host-free [xm :- (List Nat), w :- World, e :- EdgeRow]
  (=> (= (edge-kinds w) true) (= (current-members xm w) true) (List.Mem e (:edges w)) (= (not-host e) false) (= (current-members-free xm w (:id e)) true))
  (intros he h me hnh)
  (have hs := (current-members-well-formed xm w h))
  (have hr := (current-members-rest-of xm w h))
  (simp only [not-host] at hnh)
  (have hh := (bnot-false _ hnh))
  (have eb := (tbl-all-mem EdgeRow _ e (:edges w) (edge-kinds-rest-of w he) me))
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
  (have c3 := (And.left (And.right (And.right sk))))
  (have ap := (current-members-act-id-pos w b hs mb))
  (cases kd (Nat.beq (:kind e) ek-dep))
  (case [true]
    (have k1 := (Nat.eq_of_beq_eq_true kd))
    (simp only [host-cred] at hh) (rw [k1] at hh) (cases hh))
  (case [false]
    (simp only [kd Bool.false_or] at c3)
    (have ca := (Nat.eq_of_beq_eq_true c3))
    (have c0 (= (:creditor e) 0))
    (simp only [host-cred Bool.or_eq_true Bool.and_eq_true] at hh)
    (cases hh)
    (case [inl ob1]
      (have nw (= (Nat.beq (:kind e) ek-wait) false)) (rw [(Nat.eq_of_beq_eq_true ob1)])
      (simp only [edge-kinds-one nw kd Bool.false_or Bool.and_eq_true] at eb)
      (exact (Nat.eq_of_beq_eq_true (And.right eb))))
    (case [inr wt] (exact (Nat.eq_of_beq_eq_true (And.right wt))))
    (rw [← ca c0] at ap) (simp only [Nat.beq_refl] at ap) (cases ap)))

;; ---- release-world: every marked edge is a dep edge, so it stays; the dropped edges are host edges
(a/theorem current-members-dok-host [xm :- (List Nat), hx :- (List Nat), cs :- (List CompRow), e :- EdgeRow]
  (=> (= (hk-e hx cs e) true) (= (hk-dok xm cs not-host e) true))
  (intro he)
  (cases hm (:marked e))
  (simp only [hk-dok hm Bool.not_false Bool.true_or Bool.or_true])
  (have p := (hk-e-marked hx cs e he hm))
  (have k1 := (Nat.eq_of_beq_eq_true (And.left p)))
  (simp only [hk-dok not-host host-cred])
  (rw [k1]))
(tree/restate! H3 '[well-formed-set-base])
(a/theorem current-members-revoke-roots [xm :- (List Nat), hx :- (List Nat), w :- World]
  (=> (= (marks-waiting hx w) true) (= (edge-kinds w) true) (= (current-members xm w) true) (= (current-members xm (revoke-roots w)) true))
  (intros hk he h)
  (have h1 := (current-members-set-released xm w true h))
  (have k1 := (marks-waiting-set-released hx w true hk))
  (have e1 := (edge-kinds-set-released w true he))
  (have r := (marks-waiting-rest-of hx _ k1)) (simp only [marks-waiting-rest] at r)
  (have p := (tbl-all-mono EdgeRow (hk-e hx (:comps (set-released w true))) (hk-dok xm (:comps (set-released w true)) not-host)
               (fn [e :- EdgeRow, q :- (= (hk-e hx (:comps (set-released w true)) e) true)] (current-members-dok-host xm hx (:comps (set-released w true)) e q))
               (:edges (set-released w true)) r))
  (have fr (forall [e :- EdgeRow] (=> (List.Mem e (:edges (set-released w true))) (= (not-host e) false)
                                      (= (current-members-free xm (set-released w true) (:id e)) true))))
  (intros e me hp) (exact (current-members-host-free xm (set-released w true) e e1 h1 me hp))
  (simp only [revoke-roots])
  (exact (current-members-set-base xm _ 0 (current-members-set-pending-act xm _ 0 (current-members-set-pins xm _ _ (current-members-drop-edges xm (set-released w true) not-host p fr h1))))))
(tree/restate! H3 '[well-formed-zero-handles well-formed-done-res-cancel well-formed-nat-fold])
;; T21's wind-down closes (local closes, no cascade: the cancels are the cascade's jobs), carrying marks-waiting
(a/theorem current-members-close-scope-keep [xm :- (List Nat), hx :- (List Nat), keep :- (List Nat), w :- World, s :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (close-scope-keep keep w s)) true))
  (intros hk h)
  (cases hs (scope-has w s))
  (case [false] (simp only [close-scope-keep hs]) (exact h))
  (case [true]
    (simp only [close-scope-keep hs t16-close-with-subtree])
    (exact (current-members-remove-if-empty xm _ _ (current-members-close-local xm hx w _ hk h)))))
(a/theorem current-members-wind-fold [xm :- (List Nat), hx :- (List Nat), keep :- (List Nat), ss :- (List Nat)]
  (forall [w :- World] (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (nat-fold (close-scope-keep keep) w ss)) true)))
  (induction ss)
  (case [nil] (intros w hk h) (simp only [nat-fold]) (exact h))
  (case [cons s t ih]
    (intros w hk h) (simp only [nat-fold])
    (exact (ih _ (marks-waiting-close-scope-keep hx keep w s hk) (current-members-close-scope-keep xm hx keep w s hk h)))))
(a/theorem current-members-t21-release-world [xm :- (List Nat), hx :- (List Nat), gx :- (List Nat), gk :- (List Nat), w :- World]
  (=> (= (i10-current-exempt gx gk w) true) (= (marks-waiting hx w) true) (= (edge-kinds w) true) (= (current-members xm w) true)
      (= (current-members xm (:world (t21-release-world w))) true))
  (intros hg hk he h)
  (cases hr (:released w))
  (case [true] (simp only [t21-release-world hr refuse]) (exact h))
  (case [false]
    (simp only [t21-release-world hr accept release-world-raw])
    ;; the phase :release (r7), then wind-start: the done runs' resource cancels
    (have g0 := (i10-current-exempt-zero-handles gx gk _ (i10-current-exempt-revoke-roots gx gk _ (i10-current-exempt-set-winding gx gk w true hg))))
    (have k0 := (marks-waiting-zero-handles hx _ (marks-waiting-revoke-roots hx _ (marks-waiting-set-winding hx w true hk))))
    (have e0 := (edge-kinds-zero-handles _ (edge-kinds-revoke-roots _ (edge-kinds-set-winding w true he))))
    (have c0 := (current-members-zero-handles xm _ (current-members-revoke-roots xm hx _ (marks-waiting-set-winding hx w true hk)
                  (edge-kinds-set-winding w true he) (current-members-set-winding xm w true h))))
    (have g1 (= (i10-current-exempt gx gk (wind-start (set-winding w true))) true))
    (exact (i10-current-exempt-nat-fold gx gk done-res-cancel (i10-current-exempt-done-res-cancel gx gk) (tbl-ids run-id (:runs w)) _ g0))
    (have k1 (= (marks-waiting hx (wind-start (set-winding w true))) true))
    (exact (marks-waiting-nat-fold hx done-res-cancel (marks-waiting-done-res-cancel hx) (tbl-ids run-id (:runs w)) _ k0))
    (have e1 (= (edge-kinds (wind-start (set-winding w true))) true))
    (exact (edge-kinds-nat-fold done-res-cancel edge-kinds-done-res-cancel (tbl-ids run-id (:runs w)) _ e0))
    (have c1 (= (current-members xm (wind-start (set-winding w true))) true))
    (exact (current-members-nat-fold xm done-res-cancel (current-members-done-res-cancel xm) (tbl-ids run-id (:runs w)) _ c0))
    ;; wind-close: the local closes
    (have c2 (= (current-members xm (wind-close w (wind-start (set-winding w true)))) true))
    (simp only [wind-close]) (exact (current-members-wind-fold xm hx _ _ _ k1 c1))
    (have k2 := (marks-waiting-wind-close hx w _ k1))
    ;; the cascade, then the end-of-wind-down sweep (§4.3)
    (have c3 := (current-members-run-cascade-g xm hx gx gk _ (cancel-jobs (tbl-ids run-id (:runs w))) (i10-current-exempt-wind-close gx gk w _ g1)
                  k2 (edge-kinds-wind-close w _ e1) c2))
    (have k3 := (marks-waiting-run-cascade hx _ (cancel-jobs (tbl-ids run-id (:runs w))) k2))
    (exact (current-members-set-winding xm _ false (current-members-oblig-sweep xm hx _ k3 c3)))))

;; ===========================================================================
;; The assembly: every item keeps current-members (transition), through the host guard (host-guarded-transition) and post (raw)
;; ===========================================================================
(tree/restate! H3 '[well-formed-t1-create-nonstream well-formed-t1-create-nonstream-top well-formed-t19 well-formed-t-handle-drop well-formed-t-handle-new-own well-formed-t20-pin well-formed-t20-unpin well-formed-t3-create well-formed-t3-create-top well-formed-t4-spawn well-formed-t4-spawn-top well-formed-t5-start well-formed-t-schedule
            well-formed-t-handle-new well-formed-t-post well-formed-t-release well-formed-t-finalize well-formed-t-open-scope well-formed-t-detach well-formed-t-finally-enter
            well-formed-t-finally-exit well-formed-t-finally-leave
            well-formed-t1-create-source well-formed-t1-create-source-top well-formed-t-create-link well-formed-t-create-link-top well-formed-t-link-demand well-formed-require-root-open
            well-formed-t-own well-formed-t-owned-done well-formed-t-drain well-formed-t-reject well-formed-t27-rerun well-formed-inherit-raw])

;; ---- C0: a link's realization, an append, a stream close (marks-waiting: the realized link / closed stream is a source)
(a/theorem current-members-link-realize-raw [xm :- (List Nat), hx :- (List Nat), w :- World, l :- Nat, tag :- Nat, v :- Nat, n :- Nat]
  (=> (= (tbl-has comp-id l (:comps w)) false) (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (:world (link-realize-raw w l tag v n))) true))
  (intros hc hk h)
  (cases h1 (Nat.beq tag res-ok))
  (case [true]
    (cases h2 (Nat.beq n (:next-id w)))
    (case [false] (simp only [link-realize-raw h1 h2 refuse]) (exact h))
    (case [true]
      (simp only [link-realize-raw h1 h2 accept link-next-raw])
      (exact (current-members-realize-link xm hx (bump (source-ins w (new-link (:next-id w) root-scope-id 0))) l v false _ hc
               (marks-waiting-source-ins-fresh hx w (new-link (:next-id w) root-scope-id 0) (rfl) hk)
               (current-members-source-ins-fresh xm w (new-link (:next-id w) root-scope-id 0) (rfl) h)))))
  (case [false]
    (cases h2 (Nat.beq n 0))
    (case [false] (simp only [link-realize-raw h1 h2 refuse]) (exact h))
    (case [true]
      (cases h3 (Nat.beq tag res-none))
      (case [true] (simp only [link-realize-raw h1 h2 h3 accept]) (exact (current-members-realize-link xm hx w l 0 false 0 hc hk h)))
      (case [false]
        (cases h4 (Nat.beq tag res-err))
        (case [false] (simp only [link-realize-raw h1 h2 h3 h4 refuse]) (exact h))
        (case [true] (simp only [link-realize-raw h1 h2 h3 h4 accept]) (exact (current-members-realize-link xm hx w l v true 0 hc hk h)))))))
(a/theorem current-members-t-link-realize [xm :- (List Nat), hx :- (List Nat), w :- World, l :- Nat, tag :- Nat, v :- Nat, n :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (:world (t-link-realize w l tag v n))) true))
  (intros hk h)
  (cases hf (source-find w l)) (case' [some s]) (case' [none])
  (simp only [t-link-realize hf refuse]) (exact h)
  (have hc := (hk-source-not-comp w l (current-members-well-formed xm w h) (tbl-find-has SourceRow source-id l s (:sources w) hf)))
  (cases hg (link-idle w s))
  (simp only [t-link-realize hf hg refuse]) (exact h)
  (simp only [t-link-realize hf hg]) (exact (current-members-link-realize-raw xm hx w l tag v n hc hk h)))
(a/theorem current-members-t-append [xm :- (List Nat), hx :- (List Nat), w :- World, x :- Nat, v :- Nat, t :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (:world (t-append w x v t))) true))
  (intros hk h)
  (cases hf (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-append hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream s) (Bool.and (Nat.beq t (:next-id w)) (link-pending w (:tail s)))))
  (simp only [t-append hf hg refuse]) (exact h)
  (have hp (= (link-pending w (:tail s)) true)) (simp only [Bool.and_eq_true] at hg) (exact (And.right (And.right hg)))
  (have hc := (hk-source-not-comp w (:tail s) (current-members-well-formed xm w h) (link-pending-has w (:tail s) hp)))
  (simp only [t-append hf hg accept append-raw])
  (exact (current-members-realize-link xm hx (bump (source-ins (source-upd w x (stream-set-tail (:next-id w))) (new-link (:next-id w) root-scope-id x))) (:tail s) v false _ hc
           (marks-waiting-source-ins-fresh hx (source-upd w x (stream-set-tail (:next-id w))) (new-link (:next-id w) root-scope-id x) (rfl)
             (marks-waiting-source-upd hx w x (stream-set-tail (:next-id w)) (stream-set-tail-id _) hk))
           (current-members-source-ins-fresh xm (source-upd w x (stream-set-tail (:next-id w))) (new-link (:next-id w) root-scope-id x) (rfl)
             (current-members-source-upd xm w x (stream-set-tail (:next-id w)) (stream-set-tail-id _) h)))))
(a/theorem current-members-t-close [xm :- (List Nat), hx :- (List Nat), w :- World, x :- Nat, tag :- Nat, v :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (:world (t-close w x tag v))) true))
  (intros hk h)
  (cases hf (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-close hf refuse]) (exact h)
  (have hc := (hk-source-not-comp w x (current-members-well-formed xm w h) (tbl-find-has SourceRow source-id x s (:sources w) hf)))
  (cases hg (Bool.and (open-kind sk-stream s) (close-tag-ok tag)))
  (simp only [t-close hf hg refuse]) (exact h)
  (simp only [t-close hf hg accept close-raw])
  (exact (current-members-close-source xm hx (end-link w (:tail s) (Nat.beq tag res-err) v) x (Eq.trans (hk-has-end-link w (:tail s) _ v x) hc)
           (marks-waiting-end-link hx w (:tail s) _ v hk) (current-members-end-link xm hx w (:tail s) _ v hk h))))

;; ---- Z#77 T28 retire-run: each retired run completes (T12 on a task run without activation, h16) or retires
;; (T13); the bundles h16 reads are carried through the runs as h3ctx
(tree/restate! H3 '[well-formed-retire-pre])
(a/theorem h3ctx-parts [w :- World]
  (=> (= (h3ctx w) true)
      (And (= (acts-parked w) true) (And (= (comp-facts w) true) (And (= (i7-idle w) true) (And (= (i10-current-exempt (List.nil Nat) (List.nil Nat) w) true) (And (= (marks-waiting (List.nil Nat) w) true) (= (edge-kinds w) true)))))))
  (intro h) (simp only [h3ctx Bool.and_eq_true] at h) (exact h))
(a/theorem h3ctx-intro [w :- World]
  (=> (= (acts-parked w) true) (= (comp-facts w) true) (= (i7-idle w) true) (= (i10-current-exempt (List.nil Nat) (List.nil Nat) w) true) (= (marks-waiting (List.nil Nat) w) true) (= (edge-kinds w) true) (= (h3ctx w) true))
  (intros a b c d e f) (simp only [h3ctx a b c d e f Bool.and_self]))
(a/theorem h3ctx-retire-pre [w :- World, r :- RunRow] (=> (= (h3ctx w) true) (= (h3ctx (retire-pre w r)) true))
  (intro h) (have p := (h3ctx-parts w h))
  (exact (h3ctx-intro _ (acts-parked-retire-pre w r (And.left p)) (comp-facts-retire-pre w r (And.left (And.right p)))
           (i7-idle-retire-pre w r (And.left (And.right (And.right p)))) (i10-current-exempt-retire-pre (List.nil Nat) (List.nil Nat) w r (And.left (And.right (And.right (And.right p)))))
           (marks-waiting-retire-pre (List.nil Nat) w r (And.left (And.right (And.right (And.right (And.right p))))))
           (edge-kinds-retire-pre w r (And.right (And.right (And.right (And.right (And.right p)))))))))
(a/theorem h3ctx-retire-one [v :- Nat, w :- World, rid :- Nat] (=> (= (h3ctx w) true) (= (h3ctx (retire-one v w rid)) true))
  (intro h) (have p := (h3ctx-parts w h))
  (exact (h3ctx-intro _ (acts-parked-retire-one v w rid (And.left p)) (comp-facts-retire-one v w rid (And.left (And.right p)))
           (i7-idle-retire-one v w rid (And.left (And.right (And.right p)))) (i10-current-exempt-retire-one (List.nil Nat) (List.nil Nat) v w rid (And.left (And.right (And.right (And.right p)))))
           (marks-waiting-retire-one (List.nil Nat) v w rid (And.left (And.right p)) (And.left (And.right (And.right p))) (And.left (And.right (And.right (And.right (And.right p))))))
           (edge-kinds-retire-one v w rid (And.right (And.right (And.right (And.right (And.right p)))))))))
(a/theorem current-members-retire-one [xm :- (List Nat), v :- Nat, w :- World, rid :- Nat]
  (=> (= (h3ctx w) true) (= (current-members xm w) true) (= (current-members xm (retire-one v w rid)) true))
  (intros hc h)
  (cases hf (run-find w rid))
  (case [none] (simp only [retire-one hf]) (exact h))
  (case [some r]
    (have hp := (current-members-retire-pre xm w r h))
    (have p := (h3ctx-parts _ (h3ctx-retire-pre w r hc)))
    (cases hf1 (run-find (retire-pre w r) rid))
    (case [none] (simp only [retire-one hf hf1]) (exact hp))
    (case [some r1]
      (cases ha (Bool.and (run-alive r1) (run-of-local (retire-pre w r) r1)))
      (case [true] (simp only [retire-one hf hf1 ha])
        (have hnc := (local-run-nocomp _ r1 (comp-facts-well-formed _ (And.left (And.right p))) (bool-and-right _ _ ha)))
        (have pre (= (Bool.or (Bool.not (comp-facts-cce (retire-pre w r) r1)) (tbl-all (comp-facts-u1 r1) (:runs (retire-pre w r)))) true))
        (simp only [comp-facts-cce hnc Bool.not_false Bool.true_or])
        (exact (current-members-complete-raw-x xm (List.nil Nat) (List.nil Nat) (List.nil Nat) _ r1 _ _ (retire-r1-mem w r r1 rid hf1) (bool-and-left _ _ ha)
                 (retire-r1-noact w r r1 rid hf hf1) pre (task-final-res-tag _ _ v)
                 (And.left (And.right (And.right (And.right p)))) (And.left p) (And.left (And.right p)) (And.left (And.right (And.right p)))
                 (And.left (And.right (And.right (And.right (And.right p))))) (And.right (And.right (And.right (And.right (And.right p))))) hp)))
      (case [false] (simp only [retire-one hf hf1 ha t13-retire])
        (exact (current-members-run-cascade-g xm (List.nil Nat) (List.nil Nat) (List.nil Nat) _ _ (And.left (And.right (And.right (And.right p))))
                 (And.left (And.right (And.right (And.right (And.right p))))) (And.right (And.right (And.right (And.right (And.right p))))) hp))))))
(a/theorem current-members-t28-retire-local [xm :- (List Nat), w :- World, v :- Nat]
  (=> (= (h3ctx w) true) (= (current-members xm w) true) (= (current-members xm (:world (t28-retire-local w v))) true))
  (intros hc h)
  (cases hm (tbl-any (run-of-local w) (:runs w)))
  (case [false] (simp only [t28-retire-local hm refuse]) (exact h))
  (case [true] (simp only [t28-retire-local hm accept])
    (exact (nat-fold-pres2 h3ctx (current-members xm) (retire-one v) (h3ctx-retire-one v) (current-members-retire-one xm v) (local-order w) w hc h))))

;; §4.3: the router obligations owed through T28 run in a fork's `inherit 0` and at an instance's activation
(a/theorem current-members-inherit-owed [xm :- (List Nat), w :- World, z :- Nat]
  (=> (= (marks-waiting (List.nil Nat) w) true) (= (current-members xm w) true) (= (current-members xm (inherit-owed w z)) true))
  (intros hk h)
  (cases hz (Nat.beq z 0))
  (case [false] (simp only [inherit-owed hz]) (exact h))
  (case [true] (simp only [inherit-owed hz]) (exact (current-members-oblig-locals xm (List.nil Nat) w hk h))))
(a/theorem current-members-t-inherit [xm :- (List Nat), w :- World, z :- Nat]
  (=> (= (marks-waiting (List.nil Nat) w) true) (= (current-members xm w) true) (= (current-members xm (:world (t-inherit w z))) true))
  (intros hk h)
  (cases hr (:released w))
  (case [false] (simp only [t-inherit hr accept])
    (exact (current-members-inherit-owed xm _ z (marks-waiting-inherit-raw (List.nil Nat) w z hk) (current-members-inherit-raw xm w z h))))
  (case [true] (simp only [t-inherit hr refuse]) (exact h)))
(a/theorem current-members-t-resource-fire [xm :- (List Nat), w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (marks-waiting (List.nil Nat) w) true) (= (current-members xm w) true) (= (current-members xm (:world (t-resource-fire w z tag v))) true))
  (intros hk h)
  (cases hd (act-due w z))
  (case [false] (simp only [t-resource-fire hd]) (exact (current-members-t18-resource-fire xm w z tag v h)))
  (case [true]
    (cases ha (:accepted (t18-resource-fire (oblig-locals w) z tag v)))
    (case [false] (simp only [t-resource-fire hd ha refuse]) (exact h))
    (case [true] (simp only [t-resource-fire hd ha])
      (exact (current-members-t18-resource-fire xm _ z tag v (current-members-oblig-locals xm (List.nil Nat) w hk h))))))

(tree/restate! H3 '[well-formed-terminal-link well-formed-reply-rows well-formed-router-stream-rows well-formed-tick-if
                    well-formed-t-router-create well-formed-t-router-create-top well-formed-t-router-stage well-formed-t-router-ev])
;; ---- §4.3 routers: sub (enqueue: an append on the control stream's tail link, a source row; late and sealed:
;; settled replies), serve (a settled reply, a fresh stream), sealed (T settled); marks-waiting carried through
(a/theorem current-members-append-raw [xm :- (List Nat), hx :- (List Nat), w :- World, x :- Nat, v :- Nat, old :- Nat]
  (=> (= (tbl-has comp-id old (:comps w)) false) (= (marks-waiting hx w) true) (= (current-members xm w) true)
      (= (current-members xm (append-raw w x v old)) true))
  (intros hc hk h) (simp only [append-raw])
  (exact (current-members-realize-link xm hx (bump (source-ins (source-upd w x (stream-set-tail (:next-id w))) (new-link (:next-id w) root-scope-id x))) old v false _ hc
           (marks-waiting-source-ins-fresh hx (source-upd w x (stream-set-tail (:next-id w))) (new-link (:next-id w) root-scope-id x) (rfl)
             (marks-waiting-source-upd hx w x (stream-set-tail (:next-id w)) (stream-set-tail-id _) hk))
           (current-members-source-ins-fresh xm (source-upd w x (stream-set-tail (:next-id w))) (new-link (:next-id w) root-scope-id x) (rfl)
             (current-members-source-upd xm w x (stream-set-tail (:next-id w)) (stream-set-tail-id _) h)))))
(a/theorem current-members-sub-enqueue [xm :- (List Nat), hx :- (List Nat), w :- World, x :- RouterRow, d :- Nat, e :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (:world (sub-enqueue w x d e))) true))
  (intros hk h)
  (cases hf (source-find w (:ctl x)))
  (case [none] (simp only [sub-enqueue hf refuse]) (exact h))
  (case [some c]
    (cases hg (Bool.and (open-kind sk-stream c) (link-pending w (:tail c))))
    (case [false] (simp only [sub-enqueue hf hg refuse]) (exact h))
    (case [true]
      (simp only [sub-enqueue hf hg accept])
      (have hc (= (tbl-has comp-id (:tail c) (:comps (reply-rows w))) false))
      (exact (hk-source-not-comp w (:tail c) (current-members-well-formed xm w h) (link-pending-has w (:tail c) (bool-and-right _ _ hg))))
      (exact (current-members-router-upd xm _ (:id x) (router-enqueue-row d)
               (current-members-append-raw xm hx (reply-rows w) (:ctl x) e (:tail c) hc (marks-waiting-reply-rows hx w hk) (current-members-reply-rows xm w h)))))))
(a/theorem current-members-sub-sealed [xm :- (List Nat), hx :- (List Nat), w :- World, v :- Nat, a :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (sub-sealed w v a)) true))
  (intros hk h) (simp only [sub-sealed])
  (have k1 := (marks-waiting-end-link hx (terminal-link w) (:next-id w) true v (marks-waiting-terminal-link hx w hk)))
  (have h1 := (current-members-end-link xm hx (terminal-link w) (:next-id w) true v (marks-waiting-terminal-link hx w hk) (current-members-terminal-link xm w h)))
  (exact (current-members-alias-count xm _ (:next-id w)
           (current-members-settle-reply xm hx _ (+ (:next-id w) 1) a (marks-waiting-reply-rows hx _ k1) (current-members-reply-rows xm _ h1)))))
(a/theorem current-members-router-sub-raw [xm :- (List Nat), hx :- (List Nat), w :- World, x :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (:world (router-sub-raw w x d dec v a))) true))
  (intros hk h)
  (cases hf (router-find w x))
  (case [none] (simp only [router-sub-raw hf refuse]) (exact h))
  (case [some rx]
    (cases h2 (Nat.beq dec 2))
    (case [true]
      (cases hd (Nat.beq d (+ (:next-id w) 1)))
      (case [false] (simp only [router-sub-raw hf h2 hd refuse]) (exact h))
      (case [true] (simp only [router-sub-raw hf h2 hd accept]) (exact (current-members-sub-sealed xm hx w v a hk h))))
    (case [false]
      (cases hd (Nat.beq d (:next-id w)))
      (case [false] (simp only [router-sub-raw hf h2 hd refuse]) (exact h))
      (case [true]
        (cases h0 (Nat.beq dec 0))
        (case [true]
          (cases hs (Nat.beq (:state rx) rs-running))
          (case [false] (simp only [router-sub-raw hf h2 hd h0 hs refuse]) (exact h))
          (case [true] (simp only [router-sub-raw hf h2 hd h0 hs]) (exact (current-members-sub-enqueue xm hx w rx d v hk h))))
        (case [false]
          (cases h1 (Nat.beq dec 1))
          (case [false] (simp only [router-sub-raw hf h2 hd h0 h1 refuse]) (exact h))
          (case [true]
            (cases hs (Nat.beq (:state rx) rs-running))
            (case [true] (simp only [router-sub-raw hf h2 hd h0 h1 hs refuse]) (exact h))
            (case [false] (simp only [router-sub-raw hf h2 hd h0 h1 hs accept])
              (exact (current-members-alias-count xm _ (:t rx)
                       (current-members-settle-reply xm hx _ d v (marks-waiting-reply-rows hx w hk) (current-members-reply-rows xm w h)))))))))))
(a/theorem current-members-t-router-sub [xm :- (List Nat), hx :- (List Nat), w :- World, st :- Nat, x :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (:world (t-router-sub w st x d dec v a))) true))
  (intros hk h)
  (cases h0 (Nat.beq st 0))
  (case [true] (simp only [t-router-sub h0]) (exact (current-members-router-sub-raw xm hx w x d dec v a hk h)))
  (case [false]
    (cases ht (tok-run w st))
    (case [none] (simp only [t-router-sub h0 ht refuse]) (exact h))
    (case [some r] (simp only [t-router-sub h0 ht])
      (exact (current-members-tick-if xm _ (:id r) (current-members-router-sub-raw xm hx w x d dec v a hk h))))))
(a/theorem current-members-t-router-serve [xm :- (List Nat), hx :- (List Nat), w :- World, x :- Nat, d :- Nat, s :- Nat, v :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (:world (t-router-serve w x d s v))) true))
  (intros hk h)
  (cases hf (router-find w x))
  (case [none] (simp only [t-router-serve hf refuse]) (exact h))
  (case [some rx]
    (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.and (Nat.beq d (pending-head rx)) (Nat.blt 0 d))))
    (case [false] (simp only [t-router-serve hf hg refuse]) (exact h))
    (case [true]
      (cases hs (Nat.beq s (:next-id w)))
      (case [true] (simp only [t-router-serve hf hg hs accept])
        (exact (current-members-settle-reply xm hx _ d v
                 (marks-waiting-router-stream-rows hx _ (marks-waiting-router-upd hx w x (router-served-row s true) hk))
                 (current-members-router-stream-rows xm _ (current-members-router-upd xm w x (router-served-row s true) h)))))
      (case [false]
        (cases hm (reach-mem s (:streams rx)))
        (case [false] (simp only [t-router-serve hf hg hs hm refuse]) (exact h))
        (case [true] (simp only [t-router-serve hf hg hs hm accept])
          (exact (current-members-router-upd xm _ x (router-served-row s false) (current-members-settle-reply xm hx w d v hk h))))))))
(a/theorem current-members-t-router-sealed [xm :- (List Nat), hx :- (List Nat), w :- World, x :- Nat, v :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (:world (t-router-sealed w x v))) true))
  (intros hk h)
  (cases hn (Nat.beq x (:next-id w)))
  (case [false] (simp only [t-router-sealed hn refuse]) (exact h))
  (case [true] (simp only [t-router-sealed hn accept])
    (exact (current-members-end-link xm hx _ (+ x 1) true v
             (marks-waiting-terminal-link hx _ (marks-waiting-router-ins hx _ _ (marks-waiting-bump hx w hk)))
             (current-members-terminal-link xm _ (current-members-router-ins xm _ _ (current-members-bump xm w h)))))))

(a/theorem current-members-transition [xm :- (List Nat), w :- World, it :- Item]
  (=> (= (chain-to-edge-kinds w) true) (= (current-members xm w) true) (= (current-members xm (:world (transition w it))) true))
  (intros hp h)
  (have hgd := (chain-to-edge-kinds-comp-facts w hp))
  (have hg7 := (chain-to-edge-kinds-i7-idle w hp))
  (have hga := (chain-to-edge-kinds-acts-parked w hp))
  (have har := (chain-to-edge-kinds-alive-run-latest w hp))
  (have hke := (chain-to-edge-kinds-edge-kinds w hp))
  (have hk := (chain-to-edge-kinds-marks-waiting w hp))
  (have hgr := (chain-to-edge-kinds-i10-current w hp))
  (have hg10 := (chain-to-edge-kinds-i10-current w hp)) (simp only [i10-current] at hg10)
  (cases it)
  (case [create-source st kind v fresh] (simp only [transition]) (cases hc (create-in-scope-refused w st))
    (case [false] (simp only [hc]) (exact (current-members-require-root-open xm w _ _ h (current-members-t1-create-source xm w st kind v fresh h))))
    (case [true] (simp only [hc refuse]) (exact h)))
  (case [create-source-top scope kind v fresh] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-require-root-open xm w _ _ h (current-members-t1-create-source-top xm w scope kind v fresh h)))))
  (case [write x v] (simp only [transition]) (exact (current-members-t2-write xm w _ _ h)))
  (case [track st x k fresh] (simp only [transition]) (cases hc (in-cleanup w st))
    (case [false] (simp only [hc]) (exact (current-members-t7-track xm w _ _ _ _ hc hg7 hga har hk h)))
    (case [true] (simp only [hc refuse]) (exact h)))
  (case [observe d cb fresh] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr t8-observe]) (cases hs (source-kind-at w sk-stream d))
      (case [false] (simp only [hs]) (exact (current-members-t8-observe-any-kind xm w _ _ _ hp h)))
      (case [true] (simp only [hs refuse]) (exact h))))
  (case [unobserve e] (simp only [transition]) (exact (current-members-t8-unobserve xm w _ hg7 h)))
  (case [fire e tag val] (simp only [transition]) (exact (current-members-t9-fire xm w _ _ _ h)))
  (case [resource-ack z] (simp only [transition]) (exact (current-members-t15-resource-ack xm (List.nil Nat) (List.nil Nat) (List.nil Nat) w _ hk hg10 hke h)))
  (case [arm st kind k fresh] (simp only [transition]) (cases hc (arm-refused w st))
    (case [false] (simp only [hc]) (exact (current-members-t17-arm xm w _ _ _ _ hgr hgd h)))
    (case [true] (simp only [hc refuse]) (exact h)))
  (case [resource-fire z tag val] (simp only [transition]) (exact (current-members-t-resource-fire xm w _ _ _ hk h)))
  (case [handle-drop x] (simp only [transition]) (exact (current-members-t-handle-drop xm w _ h)))
  (case [pin x] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-t20-pin xm w _ h))))
  (case [unpin x] (simp only [transition]) (exact (current-members-t20-unpin xm w _ h)))
  (case [create-comp st c i b] (simp only [transition]) (cases hc (create-refused w st))
    (case [false] (simp only [hc]) (exact (current-members-t3-create xm w _ _ _ _ h)))
    (case [true] (simp only [hc refuse]) (exact h)))
  (case [create-comp-top sc c i b] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-t3-create-top xm w _ _ _ _ h))))
  (case [spawn st b fresh ins loc] (simp only [transition]) (cases hc (create-in-scope-refused w st))
    (case [false] (simp only [hc]) (cases hl (spawn-local-refused w st loc))
      (case [false] (simp only [hl]) (exact (current-members-t4-spawn xm w _ _ _ _ _ h)))
      (case [true] (simp only [hl refuse]) (exact h)))
    (case [true] (simp only [hc refuse]) (exact h)))
  (case [spawn-top sc b fresh ins loc] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-t4-spawn-top xm w _ _ _ _ _ h))))
  (case [start c fresh] (simp only [transition]) (exact (current-members-t5-start xm w _ _ h)))
  (case [await st ds m k fresh mine] (exact (And.left (current-members-transition-await-outcome xm w st ds m k fresh mine hp h))))
  (case [dispatch-comp c fresh] (simp only [transition]) (exact (And.left (current-members-t11-dispatch-outcome xm w c fresh hp h))))
  (case [complete st tag val chg] (simp only [transition]) (cases hc (complete-refused w st tag))
    (case [false] (simp only [hc])
      (exact (current-members-t12-complete xm (List.nil Nat) (List.nil Nat) (List.nil Nat) w st tag val chg (refused-tag-ok w st tag hc) hgr hg10 hga hgd hg7 hk hke h)))
    (case [true] (simp only [hc refuse]) (exact h)))
  (case [schedule r] (simp only [transition]) (exact (current-members-t-schedule xm w _ h)))
  (case [host-await d fresh] (exact (current-members-transition-host-await xm w d fresh hp h)))
  (case [host-unawait e] (simp only [transition]) (exact (current-members-t22-host-unawait xm w _ h)))
  (case [handle-new x] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-t-handle-new-own xm w _ h))))
  (case [deliver x v] (simp only [transition]) (exact (current-members-t-deliver xm (List.nil Nat) w _ _ hk h)))
  (case [post x v] (simp only [transition]) (exact (current-members-t-post xm w _ _ h)))
  (case [take st x k fresh] (simp only [transition]) (cases hc (take-refused w st x))
    (case [false] (simp only [hc]) (exact (current-members-t-take xm w _ _ _ _ hgr hgd h)))
    (case [true] (simp only [hc refuse]) (exact h)))
  (case [release x] (simp only [transition]) (exact (current-members-t-release xm w _ h)))
  (case [finalize r] (simp only [transition]) (exact (current-members-t-finalize xm w _ h)))
  (case [cancel r] (simp only [transition]) (exact (current-members-t14-host-cancel xm (List.nil Nat) (List.nil Nat) (List.nil Nat) w _ hk hg10 hke h)))
  (case [release-world] (simp only [transition]) (exact (current-members-t21-release-world xm (List.nil Nat) (List.nil Nat) (List.nil Nat) w hg10 hk hke h)))
  (case [open-scope st s] (simp only [transition]) (exact (current-members-t-open-scope xm w _ _ h)))
  (case [close-scope s] (simp only [transition]) (exact (current-members-t-close-scope xm (List.nil Nat) (List.nil Nat) (List.nil Nat) w _ hk hg10 hke h)))
  (case [detach k s] (simp only [transition]) (cases hc (detach-local-refused w k s))
    (case [false] (simp only [hc]) (exact (current-members-t-detach xm w _ _ h)))
    (case [true] (simp only [hc refuse]) (exact h)))
  (case [finally-enter st] (simp only [transition]) (exact (current-members-t-finally-enter xm w _ h)))
  (case [finally-exit st] (simp only [transition]) (exact (current-members-t-finally-exit xm w _ h)))
  (case [slice-exit r] (simp only [transition]) (exact (current-members-t-slice-exit xm (List.nil Nat) (List.nil Nat) (List.nil Nat) w _ hk hg10 hke h)))
  (case [create-link st l] (simp only [transition]) (cases hc (create-refused w st))
    (case [false] (simp only [hc]) (exact (current-members-require-root-open xm w _ _ h (current-members-t-create-link xm w st l h))))
    (case [true] (simp only [hc refuse]) (exact h)))
  (case [create-link-top sc l] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-require-root-open xm w _ _ h (current-members-t-create-link-top xm w sc l h)))))
  (case [link-demand l k] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-t-link-demand xm w _ _ h))))
  (case [link-realize l tag v n] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-require-root-open xm w _ _ h (current-members-t-link-realize xm (List.nil Nat) w l tag v n hk h)))))
  (case [append x v t] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-require-root-open xm w _ _ h (current-members-t-append xm (List.nil Nat) w x v t hk h)))))
  (case [close x tag v] (simp only [transition]) (exact (current-members-t-close xm (List.nil Nat) w _ _ _ hk h)))
  (case [finally-leave st] (simp only [transition]) (exact (current-members-t-finally-leave xm w _ h)))
  (case [own s m] (simp only [transition]) (exact (current-members-t-own xm w _ _ h)))
  (case [owned-done s c] (simp only [transition]) (exact (current-members-t-owned-done xm w _ _ h)))
  (case [drain ids] (simp only [transition]) (exact (current-members-t-drain xm w _ h)))
  (case [retire-local v] (simp only [transition]) (exact (current-members-t28-retire-local xm w _ (h3ctx-intro w hga hgd hg7 hg10 hk hke) h)))
  (case [reject st x] (simp only [transition]) (exact (current-members-t-reject xm w _ _ h)))
  (case [rerun c] (simp only [transition]) (exact (current-members-t27-rerun xm w _ h)))
  (case [inherit z] (simp only [transition]) (exact (current-members-t-inherit xm w _ hk h)))
  (case [router-create st x] (simp only [transition]) (cases hc (create-in-scope-refused w st))
    (case [false] (simp only [hc]) (exact (current-members-require-root-open xm w _ _ h (current-members-t-router-create xm w st x h))))
    (case [true] (simp only [hc refuse]) (exact h)))
  (case [router-create-top sc x] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-require-root-open xm w _ _ h (current-members-t-router-create-top xm w sc x h)))))
  (case [router-sealed sc x v] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-require-root-open xm w _ _ h (current-members-t-router-sealed xm (List.nil Nat) w x v hk h)))))
  (case [router-sub st x d dec v a] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-require-root-open xm w _ _ h (current-members-t-router-sub xm (List.nil Nat) w st x d dec v a hk h)))))
  (case [router-serve x d s v] (simp only [transition]) (cases hr (world-released w))
    (case [true] (simp only [hr refuse]) (exact h))
    (case [false] (simp only [hr]) (exact (current-members-require-root-open xm w _ _ h (current-members-t-router-serve xm (List.nil Nat) w x d s v hk h)))))
  (case [router-stage x tag v] (simp only [transition]) (exact (current-members-t-router-stage xm w _ _ _ h)))
  (case [router-ev x as] (simp only [transition]) (exact (current-members-t-router-ev xm w _ _ h))))

(a/theorem current-members-raw [xm :- (List Nat), w :- World, it :- Item]
  (=> (= (chain-to-edge-kinds w) true) (= (current-members xm w) true) (= (current-members xm (:world (raw w it))) true))
  (intros hp h)
  (exact (current-members-raw-lift xm w it hp (current-members-host-guarded-transition-lift xm w it h (current-members-transition xm w it hp h)))))
