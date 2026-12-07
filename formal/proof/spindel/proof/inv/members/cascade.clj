(ns ^:ansatz/lean spindel.proof.inv.members.cascade
  "h-mem2 through `world-step` (P11, second half), continued from spindel.inv.members.track-take, kernel-checked (Init only).
  Part A: the edge-kind bundle `edge-kinds` (every edge is a wait or dep edge,
  or an observe edge of the host: no savepoint edge exists in layer 1) through the step. Part B: freeness
  monotonicity (`current-members-fm`: activations only shrink, run keys kept, currency only lost). Part C: the cascade."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
            [clojure.walk :as walk]
            [spindel.inv.members.cascade :refer :all]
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
            [spindel.inv.i10 :refer :all]
            [spindel.proof.inv.i10 :refer :all]
            [spindel.inv.i11 :refer :all]
            [spindel.proof.inv.i11 :refer :all]
            [spindel.inv.i1-scopes :refer :all]
            [spindel.proof.inv.i1-scopes :refer :all]
            [spindel.inv.i8 :refer :all]
            [spindel.proof.inv.i8 :refer :all]
            [spindel.inv.comp-facts :refer :all]
            [spindel.proof.inv.comp-facts :refer :all]
            [spindel.progress.measures :refer :all]
            [spindel.proof.progress.measures :refer :all]
            [spindel.progress.l5 :refer :all]
            [spindel.proof.progress.l5 :refer :all]
            [spindel.inv.marks :refer :all]
            [spindel.proof.inv.marks :refer :all]
            [spindel.inv.i14 :refer :all]
            [spindel.proof.inv.i14 :refer :all]
            [spindel.inv.marks-step :refer :all]
            [spindel.proof.inv.marks-step :refer :all]
            [spindel.inv.members.bundle :refer :all]
            [spindel.proof.inv.members.bundle :refer :all]
            [spindel.inv.alive-runs :refer :all]
            [spindel.proof.inv.alive-runs :refer :all]
            [spindel.inv.members.fires :refer :all]
            [spindel.proof.inv.members.fires :refer :all]
            [spindel.inv.members.track-take :refer :all]
            [spindel.proof.inv.members.track-take :refer :all]))

(a/theorem edge-kinds-well-formed [w :- World] (=> (= (edge-kinds w) true) (= (well-formed w) true))
  (intro h) (simp only [edge-kinds Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem edge-kinds-rest-of [w :- World] (=> (= (edge-kinds w) true) (= (edge-kinds-rest w) true))
  (intro h) (simp only [edge-kinds Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem edge-kinds-intro [w :- World] (=> (= (well-formed w) true) (= (edge-kinds-rest w) true) (= (edge-kinds w) true))
  (intros h1 h2) (simp only [edge-kinds h1 h2 Bool.and_self]))
(a/theorem edge-kinds-parts [w :- World]
  (=> (= (edge-kinds w) true) (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (edge-kinds-well-formed w h))))

(a/theorem edge-kinds-pres [f :- (=> EdgeRow EdgeRow), hk :- (forall [e :- EdgeRow] (= (:kind (f e)) (:kind e))),
                     hc :- (forall [e :- EdgeRow] (= (:creditor (f e)) (:creditor e))), e :- EdgeRow]
  (=> (= (edge-kinds-one e) true) (= (edge-kinds-one (f e)) true))
  (intro h) (simp only [edge-kinds-one (hk e) (hc e)]) (exact h))
(a/theorem edge-kinds-unmark [e :- EdgeRow] (=> (= (edge-kinds-one e) true) (= (edge-kinds-one (edge-set-marked false e)) true))
  (intro h) (simp only [edge-kinds-one edge-set-marked]) (simp only [edge-kinds-one] at h) (exact h))
(a/theorem edge-kinds-mark1 [e :- EdgeRow] (=> (= (edge-kinds-one e) true) (= (edge-kinds-one (edge-set-marked true e)) true))
  (intro h) (simp only [edge-kinds-one edge-set-marked]) (simp only [edge-kinds-one] at h) (exact h))
(a/theorem edge-kinds-new [n :- Nat, e :- EdgeRow] (=> (= (edge-kinds-one e) true) (= (edge-kinds-one (edge-set-id n (edge-set-marked false e))) true))
  (intro h) (simp only [edge-kinds-one edge-set-id edge-set-marked]) (simp only [edge-kinds-one] at h) (exact h))

(a/theorem edge-kinds-mark-edge-r [w :- World, x :- Nat]
  (=> (= (tbl-all edge-kinds-one (:edges w)) true) (= (tbl-all edge-kinds-one (:edges (mark-edge w x))) true))
  (intro h)
  (cases hf (edge-find w x))
  (case [none] (simp only [mark-edge hf]) (exact h))
  (case [some e]
    (cases hm (:marked e))
    (case [true] (simp only [mark-edge hf hm]) (exact h))
    (case [false] (simp only [mark-edge hf hm comp-upd set-comps]) (exact (ep-edge-upd edge-kinds-one w x (edge-set-marked true) edge-kinds-mark1 h)))))

;; the edge insertions take the new edge's kind as a premise (every call site inserts a constructed edge)
(a/theorem edge-kinds-insert-edge-fresh [w :- World, e :- EdgeRow]
  (=> (= (edge-kinds-one e) true) (= (edge-ok-in w e) true) (= (edge-kinds w) true) (= (edge-kinds (insert-edge-fresh w e)) true))
  (intros he hk h)
  (exact (edge-kinds-intro _ (well-formed-insert-edge-fresh w e hk (edge-kinds-well-formed w h))
           (all-cons EdgeRow edge-kinds-one _ (:edges w) (edge-kinds-new (:next-id w) e he) (edge-kinds-rest-of w h)))))
(a/theorem edge-kinds-insert-edge-checked [w :- World, e :- EdgeRow]
  (=> (= (edge-kinds-one e) true) (= (edge-kinds w) true) (= (edge-kinds (insert-edge-checked w e)) true))
  (intros he h)
  (cases hk (edge-ok-in w e))
  (case [false] (simp only [insert-edge-checked hk]) (exact h))
  (case [true] (simp only [insert-edge-checked hk]) (exact (edge-kinds-insert-edge-fresh w e he hk h))))

(def EKB (mk-bundle 'edge-kinds [] "edge-kinds-" {'well-formed-insert-edge-fresh ['(Eq.refl true) 2]
                                    'well-formed-insert-edge-checked ['(Eq.refl true) 2]}))
(swap! (:renames EKB) assoc 'well-formed-parts 'edge-kinds-parts 'well-formed-insert-edge-fresh 'edge-kinds-insert-edge-fresh
       'well-formed-insert-edge-checked 'edge-kinds-insert-edge-checked)
(defpart EKB :reads '[edges])
(prim! EKB 'well-formed-edge-upd '(ep-edge-upd edge-kinds-one w x f (edge-kinds-pres f hk hc) R))
(prim! EKB 'well-formed-remove-edge '(ep-remove-edge edge-kinds-one w x R))
(prim! EKB 'well-formed-unmark-edge '(ep-unmark-edge edge-kinds-one edge-kinds-unmark w x R))
(prim! EKB 'well-formed-mark-edge '(edge-kinds-mark-edge-r w x R))
(prim! EKB 'well-formed-drop-cred-edges '(ep-filter edge-kinds-one (cred-ne a) (:edges w) R))
(prim! EKB 'well-formed-drop-act '(ep-filter edge-kinds-one (cred-ne a) (:edges w) R))
(prim! EKB 'well-formed-drop-edges '(ep-filter edge-kinds-one p (:edges w) R))
(prim! EKB 'well-formed-filter-world '(tbl-all-keep-same EdgeRow K edge-id edge-kinds-one (:edges w) R))

;; ---- the await's edge is not a closed constructor term at its insertion
(a/theorem edge-kinds-await-edge [w :- World, r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, d :- Nat]
  (= (edge-kinds-one (await-edge w r a mode k d)) true)
  (cases hd (as-dep w r d))
  (case [false] (simp only [await-edge hd]) (try (rfl)))
  (case [true] (simp only [await-edge hd]) (try (rfl))))

;; edge-kinds on the generic tree: an inserted edge's kind is fine by computation (the bundle's extra argument),
;; except the await's edge, whose kind depends on the dep test: by lemma (a site)
(tree/part! EKB
  :sites '{[well-formed-insert-edge-checked (await-edge (:world acc) r a mode k d)]
           (edge-kinds-insert-edge-checked w (await-edge (:world acc) r a mode k d) (edge-kinds-await-edge _ r a mode k d) h0)})

(tree/restate! EKB '[well-formed-raw])
(tree/restate! EKB '[well-formed-normalize])

(a/theorem edge-kinds-rule-r-round [w :- World]
  (=> (= (edge-kinds w) true) (= (filter-safe (normalize w)) true) (= (edge-kinds (rule-r-round w)) true))
  (intros h hf)
  (simp only [rule-r-round])
  (rw [rule-r-filter-eq])
  (exact (edge-kinds-filter-world _ (keep-fn (normalize w)) (edge-kinds-normalize w h) hf)))
(a/theorem edge-kinds-rule-r-loop [fuel :- (List Nat)]
  (forall [w0 :- World] (=> (= (edge-kinds w0) true) (= (rounds-safe-loop fuel w0) true) (= (edge-kinds (rule-r-loop fuel (rule-r-round w0))) true)))
  (induction fuel)
  (case [nil] (intros w0 h hs) (simp only [rounds-safe-loop] at hs) (simp only [rule-r-loop]) (exact (edge-kinds-rule-r-round w0 h hs)))
  (case [cons x f ih]
    (intros w0 h hs)
    (simp only [rounds-safe-loop Bool.and_eq_true] at hs)
    (have h1 := (edge-kinds-rule-r-round w0 h (And.left hs)))
    (cases ho (no-orphans (rule-r-round w0)))
    (case [false] (simp only [ho] at hs) (simp only [rule-r-loop ho]) (exact (ih (rule-r-round w0) h1 (And.right hs))))
    (case [true] (simp only [rule-r-loop ho]) (exact h1))))
(a/theorem edge-kinds-rule-r [w :- World]
  (=> (= (edge-kinds w) true) (= (rule-r-safe w) true) (= (edge-kinds (rule-r w)) true))
  (intros h hs) (simp only [rule-r-safe] at hs) (simp only [rule-r]) (exact (edge-kinds-rule-r-loop (rule-r-fuel w) w h hs)))

;; Theorem: no step creates a savepoint edge or a non-host observe edge (hypothesis: rule-r-safe of the raw world)
(a/theorem step-edge-kinds [w :- World, it :- Item]
  (=> (= (edge-kinds w) true) (= (rule-r-safe (:world (raw w it))) true) (= (edge-kinds (:world (world-step w it))) true))
  (intros h hs)
  (cases ha (:accepted (raw w it)))
  (case [false] (have e1 := (step-refuse w it ha)) (simp only [e1 refuse]) (exact h))
  (case [true] (have e2 := (step-accepted w it ha)) (rw [e2]) (exact (edge-kinds-rule-r (:world (raw w it)) (edge-kinds-raw w it h) hs))))
(a/theorem edge-kinds-empty [] (= (edge-kinds empty-world) true) (rfl))

(a/theorem fm-mk [w :- World, w2 :- World]
  (=> (= (tbl-all (fm-aa (:acts w)) (:acts w2)) true) (= (tbl-all (fm-rr (:runs w)) (:runs w2)) true)
      (forall [k :- CurrentMembersRunKey] (=> (= (tbl-any (current-members-cur k) (:comps w2)) true) (= (tbl-any (current-members-cur k) (:comps w)) true)))
      (current-members-fm w w2))
  (intros a b c) (exact (And.intro a (And.intro b c))))
(a/theorem fm-acts-of [w :- World, w2 :- World] (=> (current-members-fm w w2) (= (tbl-all (fm-aa (:acts w)) (:acts w2)) true))
  (intro h) (exact (And.left h)))
(a/theorem fm-runs-of [w :- World, w2 :- World] (=> (current-members-fm w w2) (= (tbl-all (fm-rr (:runs w)) (:runs w2)) true))
  (intro h) (exact (And.left (And.right h))))
(a/theorem fm-cur-of [w :- World, w2 :- World, k :- CurrentMembersRunKey]
  (=> (current-members-fm w w2) (= (tbl-any (current-members-cur k) (:comps w2)) true) (= (tbl-any (current-members-cur k) (:comps w)) true))
  (intros h q) (exact ((And.right (And.right h)) k q)))

(a/theorem fm-ab-refl [b :- ActRow] (= (fm-ab b b) true)
  (have t (= (tbl-all (fm-in (act-contrib b)) (act-contrib b)) true))
  (apply all-of-mem) (intros y my) (simp only [fm-in]) (exact (Iff.mpr (reach-mem-iff y (act-contrib b)) my))
  (simp only [fm-ab Nat.beq_refl t Bool.and_self]))
(a/theorem fm-ab-trans [b3 :- ActRow, b2 :- ActRow, b1 :- ActRow]
  (=> (= (fm-ab b3 b2) true) (= (fm-ab b2 b1) true) (= (fm-ab b3 b1) true))
  (intros h1 h2)
  (simp only [fm-ab Bool.and_eq_true] at h1 h2)
  (have r1 := (Nat.eq_of_beq_eq_true (And.left h1))) (have r2 := (Nat.eq_of_beq_eq_true (And.left h2)))
  (have t (= (tbl-all (fm-in (act-contrib b1)) (act-contrib b3)) true))
  (apply all-of-mem) (intros y my)
  (have q1 := (tbl-all-mem Nat _ y _ (And.right h1) my)) (simp only [fm-in] at q1)
  (have q2 := (tbl-all-mem Nat _ y _ (And.right h2) (Iff.mp (reach-mem-iff y (act-contrib b2)) q1)))
  (exact q2)
  (have e (= (Nat.beq (:run b1) (:run b3)) true)) (rw [r2 r1]) (exact (Nat.beq_refl _))
  (simp only [fm-ab e t Bool.and_self]))

(a/theorem fm-refl [w :- World] (current-members-fm w w)
  (apply fm-mk)
  (apply all-of-mem) (intros b mb) (simp only [fm-aa]) (exact (any-elim-of ActRow (fm-ab b) b (:acts w) mb (fm-ab-refl b)))
  (apply all-of-mem) (intros r mr) (simp only [fm-rr]) (exact (any-elim-of RunRow (current-members-rkq r) r (:runs w) mr (current-members-rkq-refl r)))
  (intros k q) (exact q))

(a/theorem fm-trans [w1 :- World, w2 :- World, w3 :- World] (=> (current-members-fm w1 w2) (current-members-fm w2 w3) (current-members-fm w1 w3))
  (intros h1 h2)
  (apply fm-mk)
  (apply all-of-mem) (intros b3 m3)
  (have q := (tbl-all-mem ActRow _ b3 _ (fm-acts-of w2 w3 h2) m3)) (simp only [fm-aa] at q)
  (apply (any-elim ActRow (fm-ab b3) _ (:acts w2) q)) (intros b2 m2 k2)
  (have q2 := (tbl-all-mem ActRow _ b2 _ (fm-acts-of w1 w2 h1) m2)) (simp only [fm-aa] at q2)
  (apply (any-elim ActRow (fm-ab b2) _ (:acts w1) q2)) (intros b1 m1 k1)
  (simp only [fm-aa]) (exact (any-elim-of ActRow (fm-ab b3) b1 (:acts w1) m1 (fm-ab-trans b3 b2 b1 k2 k1)))
  (apply all-of-mem) (intros r3 m3)
  (have q := (tbl-all-mem RunRow _ r3 _ (fm-runs-of w2 w3 h2) m3)) (simp only [fm-rr] at q)
  (apply (any-elim RunRow (current-members-rkq r3) _ (:runs w2) q)) (intros r2 m2 k2)
  (have q2 := (tbl-all-mem RunRow _ r2 _ (fm-runs-of w1 w2 h1) m2)) (simp only [fm-rr] at q2)
  (apply (any-elim RunRow (current-members-rkq r2) _ (:runs w1) q2)) (intros r1 m1 k1)
  (have e1 := (current-members-run-key-eq r2 r3 k2)) (have e2 := (current-members-run-key-eq r1 r2 k1))
  (have k3 (= (current-members-rkq r3 r1) true))
  (have e3 (= (current-members-run-key r1) (current-members-run-key r3))) (exact (Eq.trans e2 e1))
  (have i1 (= (:id r1) (:id r3))) (exact (congrArg (fn [z :- CurrentMembersRunKey] (:id z)) e3))
  (have o1 (= (:of r1) (:of r3))) (exact (congrArg (fn [z :- CurrentMembersRunKey] (:of z)) e3))
  (have p1 (= (:epoch r1) (:epoch r3))) (exact (congrArg (fn [z :- CurrentMembersRunKey] (:epoch z)) e3))
  (simp only [current-members-rkq i1 o1 p1 Nat.beq_refl Bool.and_self])
  (simp only [fm-rr]) (exact (any-elim-of RunRow (current-members-rkq r3) r1 (:runs w1) m1 k3))
  (intros k q) (exact (fm-cur-of w1 w2 k h1 (fm-cur-of w2 w3 k h2 q))))

;; freeness carries forward
(a/theorem fm-free [xm :- (List Nat), w :- World, w2 :- World, x :- Nat]
  (=> (current-members-fm w w2) (= (current-members-free xm w x) true) (= (current-members-free xm w2 x) true))
  (intros hf h)
  (apply current-members-free-by)
  (intros b2 r2 mb2 mr2 ir hx hc hm hxx)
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
  (have o1 (= (reach-mem (:of (current-members-run-key r)) xm) false)) (rw [e]) (exact hx)
  (have c1 (= (tbl-any (current-members-cur (current-members-run-key r)) (:comps w)) true)) (rw [e]) (exact (fm-cur-of w w2 (current-members-run-key r2) hf hc))
  (have m1 (= (reach-mem x (act-contrib b)) true))
  (have z := (tbl-all-mem Nat _ x _ (And.right kb) (Iff.mp (reach-mem-iff x (act-contrib b2)) hm)))
  (simp only [fm-in] at z) (exact z)
  (exact (current-members-free-use xm w x b r h mb mr i1 o1 c1 m1 hxx)))

;; ---- primitive successors
(a/theorem fm-frame [w :- World, w2 :- World]
  (=> (= (:acts w2) (:acts w)) (= (:runs w2) (:runs w))
      (forall [k :- CurrentMembersRunKey] (=> (= (tbl-any (current-members-cur k) (:comps w2)) true) (= (tbl-any (current-members-cur k) (:comps w)) true)))
      (current-members-fm w w2))
  (intros ea er hc)
  (have r := (fm-refl w))
  (apply fm-mk)
  (rw [ea]) (exact (fm-acts-of w w r))
  (rw [er]) (exact (fm-runs-of w w r))
  (exact hc))
(a/theorem fm-same [w :- World, w2 :- World]
  (=> (= (:acts w2) (:acts w)) (= (:runs w2) (:runs w)) (= (:comps w2) (:comps w)) (current-members-fm w w2))
  (intros ea er ec)
  (apply (fm-frame w w2 ea er))
  (intros k q) (rw [ec] at q) (exact q))

(a/theorem fm-rkq-congr [a :- RunRow, b :- RunRow, q :- RunRow] (=> (= (current-members-run-key a) (current-members-run-key b)) (= (current-members-rkq a q) (current-members-rkq b q)))
  (intro e)
  (have i1 (= (:id a) (:id b))) (exact (congrArg (fn [z :- CurrentMembersRunKey] (:id z)) e))
  (have o1 (= (:of a) (:of b))) (exact (congrArg (fn [z :- CurrentMembersRunKey] (:of z)) e))
  (have p1 (= (:epoch a) (:epoch b))) (exact (congrArg (fn [z :- CurrentMembersRunKey] (:epoch z)) e))
  (simp only [current-members-rkq i1 o1 p1]))
(a/theorem fm-run-upd [w :- World, i :- Nat, f :- (=> RunRow RunRow), hk :- (forall [q :- RunRow] (= (current-members-run-key (f q)) (current-members-run-key q)))]
  (current-members-fm w (run-upd w i f))
  (have r := (fm-refl w))
  (apply fm-mk)
  (exact (fm-acts-of w w r))
  (simp only [run-upd set-runs])
  (have hin (forall [q :- RunRow] (=> (= (fm-rr (:runs w) q) true) (= (Nat.beq (run-id q) i) true) (= (fm-rr (:runs w) (f q)) true))))
  (intros q z hz)
  (simp only [fm-rr] at z) (simp only [fm-rr])
  (have g (forall [p :- RunRow] (= (current-members-rkq (f q) p) (current-members-rkq q p)))) (intro p) (exact (fm-rkq-congr (f q) q p (hk q)))
  (rw [(tbl-any-congr RunRow (current-members-rkq (f q)) (current-members-rkq q) g (:runs w))]) (exact z)
  (have hout (forall [q :- RunRow] (=> (= (fm-rr (:runs w) q) true) (= (Nat.beq (run-id q) i) false) (= (fm-rr (:runs w) q) true))))
  (intros q z hz) (exact z)
  (exact (tbl-all-upd RunRow run-id i f _ _ hin hout (:runs w) (fm-runs-of w w r)))
  (intros k q) (exact q))

(a/theorem fm-act-del [w :- World, a :- Nat] (current-members-fm w (act-del w a))
  (have r := (fm-refl w))
  (apply fm-mk)
  (simp only [act-del set-acts])
  (exact (tbl-all-del ActRow act-id a _ _ (fn [b :- ActRow, p :- (= (fm-aa (:acts w) b) true), q :- (= (Nat.beq (act-id b) a) false)] p) (:acts w) (fm-acts-of w w r)))
  (exact (fm-runs-of w w r))
  (intros k q) (exact q))

(a/theorem fm-me-filter [p :- (=> Member Bool), z :- Nat, ms :- (List Member)]
  (=> (= (reach-mem z (member-edges (tbl-filter p ms))) true) (= (reach-mem z (member-edges ms)) true))
  (induction ms)
  (case [nil] (intro h) (simp only [tbl-filter member-edges] at h) (exact h))
  (case [cons hd t ih]
    (intro h)
    (cases hp (p hd))
    (case [false] (simp only [tbl-filter hp] at h) (simp only [member-edges reach-mem-cons (ih h) Bool.or_true]))
    (case [true]
      (simp only [tbl-filter hp member-edges reach-mem-cons Bool.or_eq_true] at h)
      (cases h)
      (case [inl z1] (simp only [member-edges reach-mem-cons z1 Bool.true_or]))
      (case [inr z1] (simp only [member-edges reach-mem-cons (ih z1) Bool.or_true])))))
(a/theorem fm-ab-fill [y :- Nat, v :- RunResult, b :- ActRow, b1 :- ActRow]
  (=> (= (fm-ab b b1) true) (= (fm-ab (act-fill y v b) b1) true))
  (intro h)
  (simp only [fm-ab Bool.and_eq_true] at h)
  (have t (= (tbl-all (fm-in (act-contrib b1)) (act-contrib (act-fill y v b))) true))
  (apply all-of-mem) (intros z mz)
  (have mz2 := (fm-me-filter (mem-other y) z (:members b) (Iff.mpr (reach-mem-iff z _) mz)))
  (exact (tbl-all-mem Nat _ z _ (And.right h) (Iff.mp (reach-mem-iff z (act-contrib b)) mz2)))
  (have e (= (Nat.beq (:run b1) (:run (act-fill y v b))) true)) (simp only [act-fill]) (exact (And.left h))
  (simp only [fm-ab e t Bool.and_self]))
(a/theorem fm-act-fill [w :- World, i :- Nat, y :- Nat, v :- RunResult] (current-members-fm w (act-upd w i (act-fill y v)))
  (have r := (fm-refl w))
  (apply fm-mk)
  (simp only [act-upd set-acts])
  (have hin (forall [b :- ActRow] (=> (= (fm-aa (:acts w) b) true) (= (Nat.beq (act-id b) i) true) (= (fm-aa (:acts w) (act-fill y v b)) true))))
  (intros b z hz)
  (simp only [fm-aa] at z)
  (apply (any-elim ActRow (fm-ab b) _ (:acts w) z)) (intros b1 m1 k1)
  (simp only [fm-aa]) (exact (any-elim-of ActRow (fm-ab (act-fill y v b)) b1 (:acts w) m1 (fm-ab-fill y v b b1 k1)))
  (have hout (forall [b :- ActRow] (=> (= (fm-aa (:acts w) b) true) (= (Nat.beq (act-id b) i) false) (= (fm-aa (:acts w) b) true))))
  (intros b z hz) (exact z)
  (exact (tbl-all-upd ActRow act-id i (act-fill y v) _ _ hin hout (:acts w) (fm-acts-of w w r)))
  (exact (fm-runs-of w w r))
  (intros k q) (exact q))

(a/theorem fm-comp-upd [w :- World, i :- Nat, f :- (=> CompRow CompRow),
                        hid :- (forall [c :- CompRow] (= (comp-id (f c)) (comp-id c))),
                        hep :- (forall [c :- CompRow] (<= (:epoch c) (:epoch (f c))))]
  (current-members-fm w (comp-upd w i f))
  (apply (fm-frame w (comp-upd w i f) (rfl) (rfl)))
  (intros k q)
  (simp only [comp-upd set-comps] at q)
  (exact (current-members-any-upd-back CompRow comp-id i f (current-members-cur k) (fn [c :- CompRow, z :- (= (current-members-cur k (f c)) true)] (current-members-cur-back k f hid hep c z)) (:comps w) q)))

(a/theorem fm-nat-fold [f :- (=> World Nat World), hf :- (forall [w :- World, x :- Nat] (current-members-fm w (f w x))), xs :- (List Nat)]
  (forall [w :- World] (current-members-fm w (nat-fold f w xs)))
  (induction xs)
  (case [nil] (intro w) (simp only [nat-fold]) (exact (fm-refl w)))
  (case [cons h t ih] (intro w) (simp only [nat-fold]) (exact (fm-trans _ _ _ (hf w h) (ih (f w h))))))

;; ---- the fires and the cascade pieces are current-members-fm successors
(a/theorem fm-edge-upd [w :- World, i :- Nat, f :- (=> EdgeRow EdgeRow)] (current-members-fm w (edge-upd w i f))
  (exact (fm-same w (edge-upd w i f) (rfl) (rfl) (rfl))))
(a/theorem fm-remove-edge [w :- World, x :- Nat] (current-members-fm w (remove-edge w x))
  (exact (fm-frame w (remove-edge w x) (current-members-acts-remove-edge w x) (runs-remove-edge w x) (fn [k :- CurrentMembersRunKey, q :- (= (tbl-any (current-members-cur k) (:comps (remove-edge w x))) true)] (current-members-cur-remove-edge w x k q)))))
(a/theorem fm-drop-act [w :- World, a :- Nat] (current-members-fm w (drop-act w a))
  (have f1 := (fm-trans w (set-edges w (tbl-filter (cred-ne a) (:edges w))) (comp-upd (set-edges w (tbl-filter (cred-ne a) (:edges w))) a (comp-set-pending 0))
                (fm-same w (set-edges w (tbl-filter (cred-ne a) (:edges w))) (rfl) (rfl) (rfl))
                (fm-comp-upd (set-edges w (tbl-filter (cred-ne a) (:edges w))) a (comp-set-pending 0) (comp-set-pending-id 0) (fn [c :- CompRow] (Nat.le_refl (:epoch c))))))
  (simp only [drop-act])
  (exact (fm-trans _ _ _ f1 (fm-act-del _ a))))
(a/theorem fm-resume [w :- World, a :- ActRow] (current-members-fm w (resume w a))
  (simp only [resume])
  (exact (fm-trans _ _ _ (fm-drop-act w (:id a)) (fm-run-upd _ (:run a) run-wake (fn [q :- RunRow] (Eq.refl (current-members-run-key q)))))))
(a/theorem fm-fill-slot [w :- World, a :- ActRow, x :- Nat, v :- RunResult] (current-members-fm w (fill-slot w a x v))
  (cases hr (act-ready (act-fill x v a)))
  (case [false] (simp only [fill-slot hr]) (exact (fm-act-fill w (:id a) x v)))
  (case [true] (simp only [fill-slot hr]) (exact (fm-resume w a))))
(a/theorem fm-invalidate [w :- World, e :- EdgeRow] (current-members-fm w (invalidate w e))
  (rw [current-members-inval-comm])
  (exact (fm-trans _ _ _ (fm-comp-upd w (:creditor e) comp-inc-epoch comp-inc-epoch-comp-id comp-inc-epoch-h3ep) (fm-edge-upd _ (:id e) (edge-set-phase ph-fired)))))
(a/theorem fm-dep-consumed [w :- World, e :- EdgeRow] (current-members-fm w (dep-consumed w e))
  (cases hd (deb-final w (:debtor e)))
  (case [false] (simp only [dep-consumed hd]) (exact (fm-edge-upd w (:id e) (edge-rearm (deb-value w (:debtor e)) (deb-version w (:debtor e))))))
  (case [true] (simp only [dep-consumed hd]) (exact (fm-remove-edge w (:id e)))))
(a/theorem fm-deliver-dep [w :- World, e :- EdgeRow, a :- ActRow] (current-members-fm w (deliver-dep w e a))
  (simp only [deliver-dep])
  (exact (fm-trans _ _ _ (fm-dep-consumed w e) (fm-fill-slot _ a (:id e) (deb-result w (:debtor e))))))
(a/theorem fm-fire-dep [w :- World, e :- EdgeRow] (current-members-fm w (fire-dep w e))
  (cases ha (act-with-member (:id e) (:acts w)))
  (case [none] (simp only [fire-dep ha]) (exact (fm-invalidate w e)))
  (case [some a]
    (cases hc (Bool.and (run-current-of w (:run a) (:creditor e)) (deb-avail w (:debtor e))))
    (case [false] (simp only [fire-dep ha hc]) (exact (fm-invalidate w e)))
    (case [true] (simp only [fire-dep ha hc]) (exact (fm-deliver-dep w e a)))))
(a/theorem fm-fire-wait-act [res :- RunResult, w :- World, e :- EdgeRow] (current-members-fm w (fire-wait-act res w e))
  (cases ha (act-find w (:creditor e)))
  (case [none] (simp only [fire-wait-act ha]) (exact (fm-edge-upd w (:id e) (edge-set-phase ph-fired))))
  (case [some a]
    (cases hc (run-current w (:run a)))
    (case [false] (simp only [fire-wait-act ha hc]) (exact (fm-edge-upd w (:id e) (edge-set-phase ph-fired))))
    (case [true] (simp only [fire-wait-act ha hc])
      (exact (fm-trans _ _ _ (fm-edge-upd w (:id e) (edge-set-phase ph-fired)) (fm-fill-slot _ a (:id e) res))))))
(a/theorem fm-fire-wait [res :- RunResult, w :- World, e :- EdgeRow] (current-members-fm w (fire-wait res w e))
  (cases hc (Nat.beq (:creditor e) 0))
  (case [false] (simp only [fire-wait hc]) (exact (fm-fire-wait-act res w e)))
  (case [true] (simp only [fire-wait hc]) (exact (fm-remove-edge w (:id e)))))
(a/theorem fm-fire-observe [w :- World, e :- EdgeRow] (current-members-fm w (fire-observe w e))
  (cases hn (observe-new e (deb-version w (:debtor e))))
  (case [false] (simp only [fire-observe hn]) (exact (fm-refl w)))
  (case [true] (simp only [fire-observe hn]) (exact (fm-edge-upd w (:id e) (edge-set-seen (deb-version w (:debtor e)))))))
(a/theorem fm-fire-edge [res :- RunResult, w :- World, x :- Nat] (current-members-fm w (fire-edge res w x))
  (cases hf (edge-find w x))
  (case [none] (simp only [fire-edge hf]) (exact (fm-refl w)))
  (case [some e]
    (cases hp (Nat.beq (:phase e) ph-armed))
    (case [false] (simp only [fire-edge hf hp]) (exact (fm-refl w)))
    (case [true]
      (cases hk1 (Nat.beq (:kind e) ek-dep))
      (case [true] (simp only [fire-edge hf hp hk1]) (exact (fm-fire-dep w e)))
      (case [false]
        (cases hk2 (Nat.beq (:kind e) ek-wait))
        (case [true] (simp only [fire-edge hf hp hk1 hk2]) (exact (fm-fire-wait res w e)))
        (case [false]
          (cases hk3 (Nat.beq (:kind e) ek-observe))
          (case [true] (simp only [fire-edge hf hp hk1 hk2 hk3]) (exact (fm-fire-observe w e)))
          (case [false] (simp only [fire-edge hf hp hk1 hk2 hk3 fire-savepoint-todo]) (exact (fm-refl w))))))))
(a/theorem fm-drop-edges [w :- World, p :- (=> EdgeRow Bool)] (current-members-fm w (drop-edges w p))
  (apply (fm-frame w (drop-edges w p) (rfl) (rfl)))
  (intros k q)
  (simp only [drop-edges set-comps set-edges] at q)
  (rw [current-members-cur-resync] at q) (exact q))
(a/theorem fm-finalize-loop [fuel :- (List Nat)] (forall [w :- World, ds :- (List Nat)] (current-members-fm w (:world (finalize-loop fuel w ds))))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w ds) (simp only [finalize-loop]) (exact (fm-refl w))
  (intros w ds)
  (cases ds)
  (simp only [finalize-loop]) (exact (fm-refl w))
  (rename_i d t)
  (simp only [finalize-loop])
  (have f1 (current-members-fm w (finalize-one w d))) (simp only [finalize-one]) (exact (fm-drop-edges w (finalize-keeps (:acts w) d)))
  (exact (fm-trans _ _ _ f1 (ih _ _))))
(a/theorem fm-t10-finalize-debtor [w :- World, d :- Nat] (current-members-fm w (t10-finalize-debtor w d))
  (simp only [t10-finalize-debtor]) (exact (fm-finalize-loop (finalize-fuel w) w _)))
(a/theorem fm-fire-fold [res :- RunResult, xs :- (List Nat), w :- World] (current-members-fm w (nat-fold (fire-edge res) w xs))
  (exact (fm-nat-fold (fire-edge res) (fm-fire-edge res) xs w)))
(a/theorem fm-fire-task-cancelled [w :- World, d :- Nat] (current-members-fm w (fire-task-cancelled w d))
  (simp only [fire-task-cancelled])
  (exact (fm-trans _ _ _ (fm-fire-fold res-cancelled _ w) (fm-t10-finalize-debtor _ d))))
(a/theorem fm-task-upd [w :- World, x :- Nat, f :- (=> TaskRow TaskRow)] (current-members-fm w (task-upd w x f))
  (exact (fm-same w (task-upd w x f) (rfl) (rfl) (rfl))))
(a/theorem fm-cancel-acts [w :- World, rid :- Nat] (current-members-fm w (cancel-acts w rid))
  (simp only [cancel-acts]) (exact (fm-nat-fold drop-act fm-drop-act _ w)))
(a/theorem fm-cancel-res [w :- World, r :- RunRow] (current-members-fm w (cancel-res w r))
  (simp only [cancel-res])
  (exact (fm-nat-fold res-cancel (fn [w2 :- World, z :- Nat] (fm-same w2 (res-cancel w2 z) (rfl) (rfl) (rfl))) _ w)))
(a/theorem fm-cleanup-set [w :- World, rid :- Nat, rows :- (List Nat)] (current-members-fm w (cleanup-set w rid rows))
  (exact (fm-same w (cleanup-set w rid rows) (rfl) (rfl) (rfl))))

;; current-members's lemmas used below (premise-free members of the raw closure), restated from the generic tree
(tree/restate! H3 '[well-formed-cancel-res well-formed-cleanup-set well-formed-fire-waits-cancelled well-formed-ack-raw])

;; ===========================================================================
;; Part C. The cascade. First the transfer of hm3 with the task and done-epoch conditions required for
;; non-exempt ids only (a killed task run whose task is exempt; a computation completed or reactivated while exempt)
;; ===========================================================================
(a/theorem current-members-m-rel-x [xm :- (List Nat), w :- World, w2 :- World, e :- EdgeRow]
  (=> (forall [y :- Nat] (=> (< y (:next-id w)) (= (tbl-has comp-id y (:comps w2)) true) (= (tbl-has comp-id y (:comps w)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (hk-wif y) (:comps w)) true) (= (tbl-all (hk-wif y) (:comps w2)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (current-members-tk (:runs w) y) (:tasks w)) true) (= (tbl-all (current-members-tk (:runs w2) y) (:tasks w2)) true)))
      (< (:debtor e) (:next-id w)) (= (reach-mem (:debtor e) xm) false)
      (= (current-members-m (:comps w) (:tasks w) (:runs w) e) true) (= (current-members-m (:comps w2) (:tasks w2) (:runs w2) e) true))
  (intros hc1 hc4 ht hb hx h)
  (simp only [current-members-m Bool.and_eq_true] at h)
  (have p3 := (ht _ hb hx (And.left h)))
  (have q := (And.right h))
  (have p4 (= (Bool.or (Bool.not (tbl-has comp-id (:debtor e) (:comps w2))) (Bool.and (Nat.beq (:kind e) ek-dep) (tbl-all (hk-wif (:debtor e)) (:comps w2)))) true))
  (cases hh (tbl-has comp-id (:debtor e) (:comps w2)))
  (simp only [Bool.not_false Bool.true_or])
  (simp only [(hc1 _ hb hh) Bool.not_true Bool.false_or Bool.and_eq_true] at q)
  (simp only [Bool.not_true Bool.false_or (And.left q) (hc4 _ hb hx (And.right q)) Bool.and_self])
  (simp only [current-members-m p3 p4 Bool.and_self]))
(a/theorem current-members-eok-rel-x [xm :- (List Nat), w :- World, w2 :- World, a :- ActRow, k :- CurrentMembersRunKey, x :- Nat, e :- EdgeRow]
  (=> (forall [y :- Nat] (=> (< y (:next-id w)) (= (tbl-has comp-id y (:comps w2)) true) (= (tbl-has comp-id y (:comps w)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (hk-wif y) (:comps w)) true) (= (tbl-all (hk-wif y) (:comps w2)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (current-members-tk (:runs w) y) (:tasks w)) true) (= (tbl-all (current-members-tk (:runs w2) y) (:tasks w2)) true)))
      (= (:acts w2) (:acts w))
      (< (:debtor e) (:next-id w))
      (= (current-members-eok xm w a k x e) true) (= (current-members-eok xm w2 a k x e) true))
  (intros hc1 hc4 ht ha hb h)
  (simp only [current-members-eok Bool.or_eq_true Bool.and_eq_true] at h)
  (simp only [current-members-eok Bool.or_eq_true Bool.and_eq_true])
  (cases h)
  (case [inl q] (exact (Or.inl q)))
  (case [inr q]
    (apply Or.inr)
    (apply And.intro) (rw [ha]) (exact (And.left q))
    (have q2 := (And.right q))
    (cases q2)
    (case [inl z] (exact (Or.inl z)))
    (case [inr z]
      (cases hx (reach-mem (:debtor e) xm))
      (case [false] (apply Or.inr)
        (exact (current-members-m-rel-x xm w w2 e hc1 hc4 ht hb hx z)))
      (case [true] (exact (Or.inl (rfl)))))))
(a/theorem current-members-x-rel-x [xm :- (List Nat), w :- World, w2 :- World, a :- ActRow, k :- CurrentMembersRunKey, x :- Nat]
  (=> (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (< (:debtor e) (:next-id w))))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (tbl-has comp-id y (:comps w2)) true) (= (tbl-has comp-id y (:comps w)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (hk-wif y) (:comps w)) true) (= (tbl-all (hk-wif y) (:comps w2)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (current-members-tk (:runs w) y) (:tasks w)) true) (= (tbl-all (current-members-tk (:runs w2) y) (:tasks w2)) true)))
      (= (:acts w2) (:acts w))
      (forall [y :- Nat] (=> (= (tbl-has edge-id y (:edges w)) true) (Or (= (tbl-has edge-id y (:edges w2)) true) (= (current-members-free xm w y) true))))
      (forall [e2 :- EdgeRow] (=> (List.Mem e2 (:edges w2))
        (Or (= (tbl-has edge-id (:id e2) (:edges w)) false) (Or (= (tbl-any (current-members-ekq e2) (:edges w)) true) (= (current-members-free xm w (:id e2)) true)))))
      (=> (= (reach-mem x xm) false) (= (current-members-free xm w x) true) False)
      (= (current-members-x xm w a k x) true) (= (current-members-x xm w2 a k x) true))
  (intros hs hc1 hc4 ht ha hef heb hnf0 h0)
  (simp only [current-members-x Bool.or_eq_true Bool.and_eq_true] at h0)
  (simp only [current-members-x Bool.or_eq_true Bool.and_eq_true])
  (cases hxx (reach-mem x xm))
  (case [true] (exact (Or.inl (rfl))))
  (have hnf := (hnf0 hxx))
  (cases h0)
  (case [inl z] (rw [hxx] at z) (cases z))
  (rename_i h)
  (apply Or.inr)
  (apply And.intro)
  (have k1 := (hef x (And.left h)))
  (cases k1) (case [inl z] (exact z)) (case [inr z] (exact (False.elim (hnf z))))
  (apply all-of-mem)
  (intros e2 m2)
  (cases hi (Nat.beq (:id e2) x))
  (simp only [current-members-eok hi Bool.not_false Bool.true_or])
  (have hb := (heb e2 m2))
  (have ex := (Nat.eq_of_beq_eq_true hi))
  (cases hb)
  (rename_i z) (rw [ex] at z) (rw [(And.left h)] at z) (cases z)
  (rename_i z)
  (cases z)
  (rename_i z)
  (apply (any-elim EdgeRow (current-members-ekq e2) _ (:edges w) z))
  (intros e me hq)
  (have h1 := (tbl-all-mem EdgeRow _ e (:edges w) (And.right h) me))
  (have h2 := (current-members-eok-rel-x xm w w2 a k x e hc1 hc4 ht ha (hs e me) h1))
  (exact (current-members-eok-edge xm w2 a k x e e2 hq h2))
  (rename_i z) (rw [ex] at z) (exact (False.elim (hnf z))))
(a/theorem current-members-r-rel-x [xm :- (List Nat), w :- World, w2 :- World, a :- ActRow, r :- RunRow]
  (=> (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (< (:debtor e) (:next-id w))))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (tbl-has comp-id y (:comps w2)) true) (= (tbl-has comp-id y (:comps w)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (hk-wif y) (:comps w)) true) (= (tbl-all (hk-wif y) (:comps w2)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (current-members-tk (:runs w) y) (:tasks w)) true) (= (tbl-all (current-members-tk (:runs w2) y) (:tasks w2)) true)))
      (= (:acts w2) (:acts w))
      (forall [y :- Nat] (=> (= (tbl-has edge-id y (:edges w)) true) (Or (= (tbl-has edge-id y (:edges w2)) true) (= (current-members-free xm w y) true))))
      (forall [e2 :- EdgeRow] (=> (List.Mem e2 (:edges w2))
        (Or (= (tbl-has edge-id (:id e2) (:edges w)) false) (Or (= (tbl-any (current-members-ekq e2) (:edges w)) true) (= (current-members-free xm w (:id e2)) true)))))
      (<= (:next-id w) (:next-id w2))
      (forall [k2 :- CurrentMembersRunKey] (=> (< (:of k2) (:next-id w)) (= (tbl-all (current-members-e1 k2) (:comps w)) true) (= (tbl-all (current-members-e1 k2) (:comps w2)) true)))
      (forall [k2 :- CurrentMembersRunKey] (=> (< (:of k2) (:next-id w)) (= (tbl-any (current-members-cur k2) (:comps w2)) true) (= (tbl-any (current-members-cur k2) (:comps w)) true)))
      (forall [k2 :- CurrentMembersRunKey] (=> (< (:of k2) (:next-id w)) (= (reach-mem (:of k2) xm) false) (= (tbl-all (current-members-cs k2) (:comps w)) true) (= (tbl-all (current-members-cs k2) (:comps w2)) true)))
      (List.Mem a (:acts w)) (List.Mem r (:runs w))
      (= (current-members-r xm w a (current-members-run-key r)) true) (= (current-members-r xm w2 a (current-members-run-key r)) true))
  (intros hs hc1 hc4 ht ha hef heb hn hc2 hc3 hc5 ma mr h)
  (cases hi (Nat.beq (:id (current-members-run-key r)) (:run a)))
  (case [false] (simp only [current-members-r hi Bool.not_false Bool.true_or]))
  (case [true]
    (have ir (= (:id r) (:run a))) (exact (Nat.eq_of_beq_eq_true hi))
    (simp only [current-members-r hi Bool.not_true Bool.false_or Bool.and_eq_true] at h)
    (simp only [current-members-r hi Bool.not_true Bool.false_or Bool.and_eq_true])
    (have o1 := (comp-facts-lt-of _ _ (And.left h)))
    (apply And.intro) (exact (comp-facts-blt-of _ _ (Nat.lt_of_lt_of_le o1 hn)))
    (apply And.intro) (exact (hc2 (current-members-run-key r) o1 (And.left (And.right h))))
    (have ob := (And.right (And.right h)))
    (simp only [current-members-ob Bool.or_eq_true Bool.and_eq_true] at ob)
    (simp only [current-members-ob Bool.or_eq_true Bool.and_eq_true])
    (cases hxo (reach-mem (:of (current-members-run-key r)) xm))
    (case [true] (exact (Or.inl (rfl))))
    (case [false]
      (apply Or.inr)
      (cases hcur (tbl-any (current-members-cur (current-members-run-key r)) (:comps w2)))
      (case [false] (exact (Or.inl (rfl))))
      (case [true]
        (apply Or.inr)
        (have hcw := (hc3 (current-members-run-key r) o1 hcur))
        (cases ob)
        (case [inl z] (rw [hxo] at z) (cases z))
        (case [inr z]
          (cases z)
          (case [inl z2] (simp only [hcw Bool.not_true] at z2) (cases z2))
          (case [inr z2]
            (apply And.intro) (exact (hc5 (current-members-run-key r) o1 hxo (And.left z2)))
            (have g (forall [x :- Nat] (=> (List.Mem x (act-contrib a)) (= (current-members-x xm w a (current-members-run-key r) x) true) (= (current-members-x xm w2 a (current-members-run-key r) x) true))))
            (intros x mx hx)
            (have hnf (=> (= (reach-mem x xm) false) (= (current-members-free xm w x) true) False))
            (intros hxx fr) (exact (current-members-free-use xm w x a r fr ma mr ir hxo hcw (Iff.mpr (reach-mem-iff x (act-contrib a)) mx) hxx))
            (exact (current-members-x-rel-x xm w w2 a (current-members-run-key r) x hs hc1 hc4 ht ha hef heb hnf hx))
            (exact (tbl-all-mem-mono Nat (current-members-x xm w a (current-members-run-key r)) (current-members-x xm w2 a (current-members-run-key r)) (act-contrib a) g (And.right z2)))))))))
(a/theorem current-members-a-rel-x [xm :- (List Nat), w :- World, w2 :- World, a :- ActRow]
  (=> (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (< (:debtor e) (:next-id w))))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (tbl-has comp-id y (:comps w2)) true) (= (tbl-has comp-id y (:comps w)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (hk-wif y) (:comps w)) true) (= (tbl-all (hk-wif y) (:comps w2)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (current-members-tk (:runs w) y) (:tasks w)) true) (= (tbl-all (current-members-tk (:runs w2) y) (:tasks w2)) true)))
      (= (:acts w2) (:acts w))
      (forall [y :- Nat] (=> (= (tbl-has edge-id y (:edges w)) true) (Or (= (tbl-has edge-id y (:edges w2)) true) (= (current-members-free xm w y) true))))
      (forall [e2 :- EdgeRow] (=> (List.Mem e2 (:edges w2))
        (Or (= (tbl-has edge-id (:id e2) (:edges w)) false) (Or (= (tbl-any (current-members-ekq e2) (:edges w)) true) (= (current-members-free xm w (:id e2)) true)))))
      (<= (:next-id w) (:next-id w2))
      (forall [k2 :- CurrentMembersRunKey] (=> (< (:of k2) (:next-id w)) (= (tbl-all (current-members-e1 k2) (:comps w)) true) (= (tbl-all (current-members-e1 k2) (:comps w2)) true)))
      (forall [k2 :- CurrentMembersRunKey] (=> (< (:of k2) (:next-id w)) (= (tbl-any (current-members-cur k2) (:comps w2)) true) (= (tbl-any (current-members-cur k2) (:comps w)) true)))
      (forall [k2 :- CurrentMembersRunKey] (=> (< (:of k2) (:next-id w)) (= (reach-mem (:of k2) xm) false) (= (tbl-all (current-members-cs k2) (:comps w)) true) (= (tbl-all (current-members-cs k2) (:comps w2)) true)))
      (forall [r2 :- RunRow] (=> (List.Mem r2 (:runs w2))
        (Or (= (Nat.ble (:next-id w) (:id r2)) true) (= (tbl-any (current-members-rkq r2) (:runs w)) true))))
      (List.Mem a (:acts w))
      (= (current-members-a xm w a) true) (= (current-members-a xm w2 a) true))
  (intros hs hc1 hc4 ht ha hef heb hn hc2 hc3 hc5 hrk ma h)
  (simp only [current-members-a Bool.and_eq_true] at h)
  (have a1 := (comp-facts-lt-of _ _ (And.left h)))
  (simp only [current-members-a Bool.and_eq_true])
  (apply And.intro) (exact (comp-facts-blt-of _ _ (Nat.lt_of_lt_of_le a1 hn)))
  (apply all-of-mem)
  (intros r2 m2)
  (simp only [current-members-rr])
  (cases hi (Nat.beq (:id r2) (:run a)))
  (simp only [current-members-r current-members-run-key hi Bool.not_false Bool.true_or])
  (have ei := (Nat.eq_of_beq_eq_true hi))
  (have hb := (hrk r2 m2))
  (cases hb)
  (rename_i z) (have z2 := (comp-facts-le-of _ _ z)) (omega)
  (rename_i z)
  (apply (any-elim RunRow (current-members-rkq r2) _ (:runs w) z))
  (intros r mr hq)
  (have hr := (tbl-all-mem RunRow _ r (:runs w) (And.right h) mr))
  (simp only [current-members-rr] at hr)
  (simp only [current-members-rkq Bool.and_eq_true] at hq)
  (have i1 := (Nat.eq_of_beq_eq_true (And.left hq)))
  (have ek (= (current-members-run-key r) (current-members-run-key r2)))
  (simp only [current-members-run-key i1 (Nat.eq_of_beq_eq_true (And.left (And.right hq))) (Nat.eq_of_beq_eq_true (And.right (And.right hq)))])
  (rw [← ek])
  (exact (current-members-r-rel-x xm w w2 a r hs hc1 hc4 ht ha hef heb hn hc2 hc3 hc5 ma mr hr)))
(a/theorem current-members-rest-rel-x [xm :- (List Nat), w :- World, w2 :- World]
  (=> (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (< (:debtor e) (:next-id w))))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (tbl-has comp-id y (:comps w2)) true) (= (tbl-has comp-id y (:comps w)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (hk-wif y) (:comps w)) true) (= (tbl-all (hk-wif y) (:comps w2)) true)))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (current-members-tk (:runs w) y) (:tasks w)) true) (= (tbl-all (current-members-tk (:runs w2) y) (:tasks w2)) true)))
      (= (:acts w2) (:acts w))
      (forall [y :- Nat] (=> (= (tbl-has edge-id y (:edges w)) true) (Or (= (tbl-has edge-id y (:edges w2)) true) (= (current-members-free xm w y) true))))
      (forall [e2 :- EdgeRow] (=> (List.Mem e2 (:edges w2))
        (Or (= (tbl-has edge-id (:id e2) (:edges w)) false) (Or (= (tbl-any (current-members-ekq e2) (:edges w)) true) (= (current-members-free xm w (:id e2)) true)))))
      (<= (:next-id w) (:next-id w2))
      (forall [k2 :- CurrentMembersRunKey] (=> (< (:of k2) (:next-id w)) (= (tbl-all (current-members-e1 k2) (:comps w)) true) (= (tbl-all (current-members-e1 k2) (:comps w2)) true)))
      (forall [k2 :- CurrentMembersRunKey] (=> (< (:of k2) (:next-id w)) (= (tbl-any (current-members-cur k2) (:comps w2)) true) (= (tbl-any (current-members-cur k2) (:comps w)) true)))
      (forall [k2 :- CurrentMembersRunKey] (=> (< (:of k2) (:next-id w)) (= (reach-mem (:of k2) xm) false) (= (tbl-all (current-members-cs k2) (:comps w)) true) (= (tbl-all (current-members-cs k2) (:comps w2)) true)))
      (forall [r2 :- RunRow] (=> (List.Mem r2 (:runs w2))
        (Or (= (Nat.ble (:next-id w) (:id r2)) true) (= (tbl-any (current-members-rkq r2) (:runs w)) true))))
      (= (current-members-rest xm w) true) (= (current-members-rest xm w2) true))
  (intros hs hc1 hc4 ht ha hef heb hn hc2 hc3 hc5 hrk h)
  (simp only [current-members-rest] at h)
  (simp only [current-members-rest])
  (rw [ha])
  (have hm (forall [a :- ActRow] (=> (List.Mem a (:acts w)) (= (current-members-a xm w a) true) (= (current-members-a xm w2 a) true))))
  (intros a ma q)
  (exact (current-members-a-rel-x xm w w2 a hs hc1 hc4 ht ha hef heb hn hc2 hc3 hc5 hrk ma q))
  (exact (tbl-all-mem-mono ActRow (current-members-a xm w) (current-members-a xm w2) (:acts w) hm h)))

(a/theorem current-members-rest-rs-x [xm :- (List Nat), w :- World, rs2 :- (List RunRow)]
  (=> (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (< (:debtor e) (:next-id w))))
      (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (current-members-tk (:runs w) y) (:tasks w)) true) (= (tbl-all (current-members-tk rs2 y) (:tasks w)) true)))
      (forall [r2 :- RunRow] (=> (List.Mem r2 rs2) (Or (= (Nat.ble (:next-id w) (:id r2)) true) (= (tbl-any (current-members-rkq r2) (:runs w)) true))))
      (= (current-members-rest xm w) true) (= (current-members-rest xm (set-runs w rs2)) true))
  (intros hs ht hrk h)
  (have hc5 (forall [k2 :- CurrentMembersRunKey] (=> (< (:of k2) (:next-id w)) (= (reach-mem (:of k2) xm) false) (= (tbl-all (current-members-cs k2) (:comps w)) true) (= (tbl-all (current-members-cs k2) (:comps w)) true))))
  (intros k2 hk hx q) (exact q)
  (exact (current-members-rest-rel-x xm w (set-runs w rs2) hs
           (fn [y :- Nat, hy :- (< y (:next-id w)), q :- (= (tbl-has comp-id y (:comps w)) true)] q)
           (fn [y :- Nat, hy :- (< y (:next-id w)), hx :- (= (reach-mem y xm) false), q :- (= (tbl-all (hk-wif y) (:comps w)) true)] q)
           ht (rfl) (current-members-hef-all xm w (:edges w) (fn [y :- Nat, q :- (= (tbl-has edge-id y (:edges w)) true)] q)) (current-members-heb-of xm w (:edges w) (current-members-heb-refl (:edges w))) (Nat.le_refl _)
           (fn [k2 :- CurrentMembersRunKey, hk :- (< (:of k2) (:next-id w)), q :- (= (tbl-all (current-members-e1 k2) (:comps w)) true)] q)
           (fn [k2 :- CurrentMembersRunKey, hk :- (< (:of k2) (:next-id w)), q :- (= (tbl-any (current-members-cur k2) (:comps w)) true)] q)
           hc5 hrk h)))

;; a run edit that may kill the run: every task pointing at it is exempt
(a/theorem current-members-rest-run-kill [xm :- (List Nat), w :- World, x :- Nat, f :- (=> RunRow RunRow),
                         hid :- (forall [r :- RunRow] (= (run-id (f r)) (run-id r))),
                         hof :- (forall [r :- RunRow] (= (:of (f r)) (:of r))),
                         hep :- (forall [r :- RunRow] (= (:epoch (f r)) (:epoch r)))]
  (=> (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) x) (= (reach-mem (:id t) xm) true)))
      (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (< (:debtor e) (:next-id w)))) (= (current-members-rest xm w) true) (= (current-members-rest xm (run-upd w x f)) true))
  (intros htk hs h)
  (have ht (forall [y :- Nat] (=> (< y (:next-id w)) (= (reach-mem y xm) false) (= (tbl-all (current-members-tk (:runs w) y) (:tasks w)) true)
                                 (= (tbl-all (current-members-tk (tbl-upd run-id x f (:runs w)) y) (:tasks w)) true))))
  (intros y hy hyx q)
  (have g (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (current-members-tk (:runs w) y t) true) (= (current-members-tk (tbl-upd run-id x f (:runs w)) y t) true))))
  (intros t mt qt)
  (simp only [current-members-tk Bool.or_eq_true] at qt) (simp only [current-members-tk Bool.or_eq_true])
  (cases qt)
  (case [inl z] (exact (Or.inl z)))
  (case [inr z]
    (cases it (Nat.beq (:id t) y))
    (case [false] (exact (Or.inl (rfl))))
    (case [true]
      (have nr (= (Nat.beq (:run t) x) false))
      (cases hr (Nat.beq (:run t) x))
      (case [false] (rfl))
      (case [true]
        (have z2 := (htk t mt (Nat.eq_of_beq_eq_true hr)))
        (rw [(Nat.eq_of_beq_eq_true it)] at z2) (rw [hyx] at z2) (cases z2))
      (have hoff (forall [a :- RunRow] (=> (= (current-members-ral (:run t) a) true) (= (Nat.beq (run-id a) x) false))))
      (intros a qa)
      (simp only [current-members-ral Bool.and_eq_true] at qa)
      (simp only [run-id]) (rw [(Nat.eq_of_beq_eq_true (And.left qa))]) (exact nr)
      (exact (Or.inr (any-upd-off RunRow run-id x f (current-members-ral (:run t)) hoff (:runs w) z)))))
  (exact (tbl-all-mem-mono TaskRow _ _ (:tasks w) g q))
  (have hq (forall [r :- RunRow] (= (current-members-rkq (f r) r) true)))
  (intro r) (have i1 (= (:id (f r)) (:id r))) (exact (hid r)) (simp only [current-members-rkq i1 (hof r) (hep r) Nat.beq_refl Bool.and_self])
  (have hrk (forall [r2 :- RunRow] (=> (List.Mem r2 (tbl-upd run-id x f (:runs w)))
                                       (Or (= (Nat.ble (:next-id w) (:id r2)) true) (= (tbl-any (current-members-rkq r2) (:runs w)) true)))))
  (intros r2 m) (exact (Or.inr (current-members-upd-any-gen RunRow run-id x f current-members-rkq hq current-members-rkq-refl (:runs w) r2 m)))
  (exact (current-members-rest-rs-x xm w (tbl-upd run-id x f (:runs w)) hs ht hrk h)))
(a/theorem current-members-run-kill [xm :- (List Nat), w :- World, x :- Nat, f :- (=> RunRow RunRow),
                        hid :- (forall [r :- RunRow] (= (run-id (f r)) (run-id r))),
                        hof :- (forall [r :- RunRow] (= (:of (f r)) (:of r))),
                        hep :- (forall [r :- RunRow] (= (:epoch (f r)) (:epoch r)))]
  (=> (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) x) (= (reach-mem (:id t) xm) true)))
      (= (current-members xm w) true) (= (current-members xm (run-upd w x f)) true))
  (intros htk h)
  (have hs := (current-members-well-formed xm w h))
  (exact (current-members-intro xm _ (well-formed-run-upd w x f hid hs) (current-members-rest-run-kill xm w x f hid hof hep htk (current-members-db-of w hs) (current-members-rest-of xm w h)))))
(a/theorem current-members-undo-d [xm :- (List Nat), w :- World, x :- Nat]
  (=> (= (tbl-has comp-id x (:comps w)) false)
      (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (= (:debtor e) x) (= (current-members-dx (:comps w) (:tasks w) (:runs w) e) true)))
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
        (apply (any-elim CompRow (current-members-cur (current-members-run-key r)) _ (:comps w) hcur))
        (intros q mq hq)
        (simp only [current-members-cur Bool.and_eq_true] at hq)
        (have z := (mem-ids-has CompRow comp-id q (:comps w) mq)) (rw [nat-mem-ids] at z)
        (have q2 (= (comp-id q) x)) (exact (Eq.trans (Nat.eq_of_beq_eq_true (And.left hq)) (Nat.eq_of_beq_eq_true hb)))
        (rw [q2] at z) (rw [hcx] at z) (cases z)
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
                (apply Or.inr)
                (apply And.intro) (exact (And.left q3))
                (have ge (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (= (current-members-eok (List.cons Nat x xm) w a (current-members-run-key r) y e) true) (= (current-members-eok xm w a (current-members-run-key r) y e) true))))
                (intros e me he)
                (simp only [current-members-eok Bool.or_eq_true Bool.and_eq_true] at he) (simp only [current-members-eok Bool.or_eq_true Bool.and_eq_true])
                (cases he)
                (case [inl q4] (exact (Or.inl q4)))
                (case [inr q4]
                  (apply Or.inr)
                  (apply And.intro) (exact (And.left q4))
                  (have q5 := (And.right q4))
                  (cases q5)
                  (case [inl q6]
                    (cases hdb (Nat.beq (:debtor e) x))
                    (case [false] (exact (Or.inl (current-members-rm-cons-ne _ x xm q6 hdb))))
                    (case [true]
                      (have dx := (hdx e me (Nat.eq_of_beq_eq_true hdb)))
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
(a/theorem tsq-refl [w :- World] (current-members-tsq w w) (exact (And.intro (rfl) (rfl))))
(a/theorem tsq-trans [w1 :- World, w2 :- World, w3 :- World] (=> (current-members-tsq w1 w2) (current-members-tsq w2 w3) (current-members-tsq w1 w3))
  (intros a b) (exact (And.intro (Eq.trans (And.left b) (And.left a)) (Eq.trans (And.right b) (And.right a)))))
(a/theorem tsq-remove-edge [w :- World, x :- Nat] (current-members-tsq w (remove-edge w x))
  (cases hf (edge-find w x))
  (case [none] (simp only [remove-edge hf]) (exact (tsq-refl w)))
  (case [some e] (cases hm (:marked e))
    (all_goals (simp only [remove-edge hf hm])) (all_goals (exact (And.intro (rfl) (rfl))))))
(a/theorem tsq-fill-slot [w :- World, a :- ActRow, x :- Nat, v :- RunResult] (current-members-tsq w (fill-slot w a x v))
  (cases hr (act-ready (act-fill x v a)))
  (all_goals (simp only [fill-slot hr])) (all_goals (exact (And.intro (rfl) (rfl)))))
(a/theorem tsq-dep-consumed [w :- World, e :- EdgeRow] (current-members-tsq w (dep-consumed w e))
  (cases hd (deb-final w (:debtor e)))
  (case [false] (simp only [dep-consumed hd]) (exact (And.intro (rfl) (rfl))))
  (case [true] (simp only [dep-consumed hd]) (exact (tsq-remove-edge w (:id e)))))
(a/theorem tsq-fire-dep [w :- World, e :- EdgeRow] (current-members-tsq w (fire-dep w e))
  (cases ha (act-with-member (:id e) (:acts w)))
  (case [none] (simp only [fire-dep ha]) (exact (And.intro (rfl) (rfl))))
  (case [some a]
    (cases hc (Bool.and (run-current-of w (:run a) (:creditor e)) (deb-avail w (:debtor e))))
    (case [false] (simp only [fire-dep ha hc]) (exact (And.intro (rfl) (rfl))))
    (case [true] (simp only [fire-dep ha hc deliver-dep])
      (exact (tsq-trans _ _ _ (tsq-dep-consumed w e) (tsq-fill-slot _ a (:id e) (deb-result w (:debtor e))))))))
(a/theorem tsq-fire-wait [res :- RunResult, w :- World, e :- EdgeRow] (current-members-tsq w (fire-wait res w e))
  (cases hc (Nat.beq (:creditor e) 0))
  (case [true] (simp only [fire-wait hc]) (exact (tsq-remove-edge w (:id e))))
  (case [false]
    (simp only [fire-wait hc])
    (cases ha (act-find w (:creditor e)))
    (case [none] (simp only [fire-wait-act ha]) (exact (And.intro (rfl) (rfl))))
    (case [some a]
      (cases hr (run-current w (:run a)))
      (case [false] (simp only [fire-wait-act ha hr]) (exact (And.intro (rfl) (rfl))))
      (case [true] (simp only [fire-wait-act ha hr]) (exact (tsq-fill-slot _ a (:id e) res))))))
(a/theorem tsq-fire-edge [res :- RunResult, w :- World, x :- Nat] (current-members-tsq w (fire-edge res w x))
  (cases hf (edge-find w x))
  (case [none] (simp only [fire-edge hf]) (exact (tsq-refl w)))
  (case [some e]
    (cases hp (Nat.beq (:phase e) ph-armed))
    (case [false] (simp only [fire-edge hf hp]) (exact (tsq-refl w)))
    (case [true]
      (cases hk1 (Nat.beq (:kind e) ek-dep))
      (case [true] (simp only [fire-edge hf hp hk1]) (exact (tsq-fire-dep w e)))
      (case [false]
        (cases hk2 (Nat.beq (:kind e) ek-wait))
        (case [true] (simp only [fire-edge hf hp hk1 hk2]) (exact (tsq-fire-wait res w e)))
        (case [false]
          (cases hk3 (Nat.beq (:kind e) ek-observe))
          (case [true] (simp only [fire-edge hf hp hk1 hk2 hk3])
            (cases hn (observe-new e (deb-version w (:debtor e))))
            (all_goals (simp only [fire-observe hn])) (all_goals (exact (And.intro (rfl) (rfl)))))
          (case [false] (simp only [fire-edge hf hp hk1 hk2 hk3 fire-savepoint-todo]) (exact (tsq-refl w))))))))
(a/theorem tsq-final [w :- World, w2 :- World, d :- Nat] (=> (current-members-tsq w w2) (= (deb-final w2 d) (deb-final w d)))
  (intro h)
  (simp only [deb-final source-find task-find])
  (rw [(And.left h) (And.right h)]))

(a/theorem qk-of1 [d :- Nat, S :- (List Nat), e :- EdgeRow] (=> (= (current-members-q1 d e) true) (= (current-members-qk d S e) true))
  (intro h) (simp only [current-members-qk h Bool.or_true]))
(a/theorem qk-cons-ne [d :- Nat, S :- (List Nat), y :- Nat, e :- EdgeRow]
  (=> (= (current-members-qk d S e) true) (= (Nat.beq (:id e) y) false) (= (current-members-qk d (List.cons Nat y S) e) true))
  (intros h hn) (simp only [current-members-qk reach-mem-cons hn Bool.false_or]) (simp only [current-members-qk] at h) (exact h))
(a/theorem qk-del [d :- Nat, S :- (List Nat), y :- Nat, es :- (List EdgeRow)]
  (=> (= (tbl-all (current-members-qk d S) es) true) (= (tbl-all (current-members-qk d (List.cons Nat y S)) (tbl-del edge-id y es)) true))
  (intro h)
  (exact (tbl-all-del EdgeRow edge-id y _ _ (fn [e :- EdgeRow, p :- (= (current-members-qk d S e) true), q :- (= (Nat.beq (edge-id e) y) false)] (qk-cons-ne d S y e p q)) es h)))
(a/theorem qk-same [d :- Nat, S :- (List Nat), y :- Nat, es :- (List EdgeRow)]
  (=> (= (tbl-all (current-members-qk d S) es) true)
      (forall [e :- EdgeRow] (=> (List.Mem e es) (= (Nat.beq (:id e) y) true) (= (current-members-q1 d e) true)))
      (= (tbl-all (current-members-qk d (List.cons Nat y S)) es) true))
  (intros h hy)
  (apply all-of-mem) (intros e me)
  (cases hi (Nat.beq (:id e) y))
  (case [false] (exact (qk-cons-ne d S y e (tbl-all-mem EdgeRow _ e es h me) hi)))
  (case [true] (exact (qk-of1 d _ e (hy e me hi)))))
(a/theorem qk-upd [d :- Nat, S :- (List Nat), y :- Nat, g :- (=> EdgeRow EdgeRow), es :- (List EdgeRow)]
  (=> (= (tbl-all (current-members-qk d S) es) true)
      (forall [e :- EdgeRow] (=> (List.Mem e es) (= (Nat.beq (:id e) y) true) (= (current-members-q1 d (g e)) true)))
      (= (tbl-all (current-members-qk d (List.cons Nat y S)) (tbl-upd edge-id y g es)) true))
  (intros h hy)
  (have hg (= (tbl-all (current-members-qg d y g) es) true))
  (apply all-of-mem) (intros e me)
  (cases hi (Nat.beq (:id e) y))
  (case [false] (simp only [current-members-qg hi Bool.not_false Bool.true_or]))
  (case [true] (simp only [current-members-qg hi (hy e me hi) Bool.not_true Bool.false_or]))
  (have hb (= (tbl-all (both (current-members-qk d S) (current-members-qg d y g)) es) true))
  (apply all-of-mem) (intros e me)
  (simp only [both (tbl-all-mem EdgeRow _ e es h me) (tbl-all-mem EdgeRow _ e es hg me) Bool.and_self])
  (have hin (forall [e :- EdgeRow] (=> (= (both (current-members-qk d S) (current-members-qg d y g) e) true) (= (Nat.beq (edge-id e) y) true) (= (current-members-qk d (List.cons Nat y S) (g e)) true))))
  (intros e p q)
  (simp only [both Bool.and_eq_true] at p)
  (have p2 := (And.right p))
  (have q2 (= (Nat.beq (:id e) y) true)) (exact q)
  (simp only [current-members-qg q2 Bool.not_true Bool.false_or] at p2)
  (exact (qk-of1 d _ (g e) p2))
  (have hout (forall [e :- EdgeRow] (=> (= (both (current-members-qk d S) (current-members-qg d y g) e) true) (= (Nat.beq (edge-id e) y) false) (= (current-members-qk d (List.cons Nat y S) e) true))))
  (intros e p q)
  (exact (qk-cons-ne d S y e (both-left EdgeRow _ _ e p) q))
  (exact (tbl-all-upd EdgeRow edge-id y g _ _ hin hout es hb)))
(a/theorem qk-filter [P :- (=> EdgeRow Bool), q :- (=> EdgeRow Bool), es :- (List EdgeRow)]
  (=> (= (tbl-all P es) true) (= (tbl-all P (tbl-filter q es)) true))
  (intro h) (exact (tbl-all-filter EdgeRow P q es h)))
(a/theorem qk-fill-slot [P :- (=> EdgeRow Bool), w :- World, a :- ActRow, x :- Nat, v :- RunResult]
  (=> (= (tbl-all P (:edges w)) true) (= (tbl-all P (:edges (fill-slot w a x v))) true))
  (intro h)
  (cases hr (act-ready (act-fill x v a)))
  (case [false] (simp only [fill-slot hr act-upd set-acts]) (exact h))
  (case [true] (simp only [fill-slot hr resume run-upd drop-act act-del drop-cred-edges comp-upd set-runs set-acts set-comps set-edges])
    (exact (tbl-all-filter EdgeRow P (cred-ne (:id a)) (:edges w) h))))
(a/theorem qk-remove-edge [d :- Nat, S :- (List Nat), w :- World, y :- Nat]
  (=> (= (tbl-all (current-members-qk d S) (:edges w)) true) (= (tbl-all (current-members-qk d (List.cons Nat y S)) (:edges (remove-edge w y))) true))
  (intro h)
  (cases hf (edge-find w y))
  (case [none]
    (simp only [remove-edge hf])
    (apply (qk-same d S y (:edges w) h))
    (intros e me hi)
    (have z := (has-of-mem EdgeRow edge-id e (:edges w) me))
    (have z2 := (tbl-find-none-has EdgeRow edge-id y (:edges w) hf))
    (have ei (= (edge-id e) y)) (exact (Nat.eq_of_beq_eq_true hi))
    (rw [ei z2] at z) (cases z))
  (case [some e]
    (cases hm (:marked e))
    (all_goals (simp only [remove-edge hf hm comp-upd edge-del set-edges set-comps]))
    (all_goals (exact (qk-del d S y (:edges w) h)))))
;; the found edge determines every edge with its id
(a/theorem qk-uniq [w :- World, e :- EdgeRow, Q :- (=> EdgeRow Bool)]
  (=> (= (well-formed w) true) (List.Mem e (:edges w)) (= (Q e) true)
      (forall [e2 :- EdgeRow] (=> (List.Mem e2 (:edges w)) (= (Nat.beq (:id e2) (:id e)) true) (= (Q e2) true))))
  (intros hs me hq e2 m2 hi)
  (have u := (uniq-all EdgeRow edge-id Q e (:edges w) (edges-nodup w hs) me hq))
  (have u2 := (tbl-all-mem EdgeRow _ e2 _ u m2))
  (have hi2 (= (Nat.beq (edge-id e2) (edge-id e)) true)) (exact hi)
  (simp only [same-id-then hi2 Bool.not_true Bool.false_or] at u2) (exact u2))

(a/theorem qk-keep [w :- World, e :- EdgeRow, d :- Nat, S :- (List Nat)]
  (=> (= (well-formed w) true) (List.Mem e (:edges w)) (= (current-members-q1 d e) true) (= (tbl-all (current-members-qk d S) (:edges w)) true)
      (= (tbl-all (current-members-qk d (List.cons Nat (:id e) S)) (:edges w)) true))
  (intros hs me hq h)
  (exact (qk-same d S (:id e) (:edges w) h (qk-uniq w e (current-members-q1 d) hs me hq))))
(a/theorem qk-upd-e [w :- World, e :- EdgeRow, d :- Nat, S :- (List Nat), g :- (=> EdgeRow EdgeRow), Q :- (=> EdgeRow Bool),
                     hg :- (forall [e2 :- EdgeRow] (=> (= (Q e2) true) (= (current-members-q1 d (g e2)) true)))]
  (=> (= (well-formed w) true) (List.Mem e (:edges w)) (= (Q e) true) (= (tbl-all (current-members-qk d S) (:edges w)) true)
      (= (tbl-all (current-members-qk d (List.cons Nat (:id e) S)) (tbl-upd edge-id (:id e) g (:edges w))) true))
  (intros hs me hq h)
  (apply (qk-upd d S (:id e) g (:edges w) h))
  (intros e2 m2 hi)
  (exact (hg e2 (qk-uniq w e Q hs me hq e2 m2 hi))))
(a/theorem qk-q1-fired [d :- Nat, e :- EdgeRow] (= (current-members-q1 d (edge-set-phase ph-fired e)) true)
  (have z (= (Nat.beq ph-fired ph-armed) false)) (rfl)
  (simp only [current-members-q1 edge-set-phase z Bool.not_false Bool.or_true]))
(a/theorem qk-q1-fired-any [d :- Nat] (forall [e2 :- EdgeRow] (=> (= (current-members-q1 d e2) true) (= (current-members-q1 d (edge-set-phase ph-fired e2)) true)))
  (intros e2 q) (exact (qk-q1-fired d e2)))
(a/theorem qk-q1-fired-tt [d :- Nat] (forall [e2 :- EdgeRow] (=> (= (current-members-tt e2) true) (= (current-members-q1 d (edge-set-phase ph-fired e2)) true)))
  (intros e2 q) (exact (qk-q1-fired d e2)))
(a/theorem qk-q1-dne [d :- Nat, v :- Nat, ver :- Nat]
  (forall [e2 :- EdgeRow] (=> (= (current-members-dne d e2) true) (= (current-members-q1 d (edge-rearm v ver e2)) true)))
  (intros e2 q) (simp only [current-members-dne] at q) (simp only [current-members-q1 edge-rearm q Bool.true_or]))
(a/theorem qk-q1-obs [d :- Nat, n :- Nat]
  (forall [e2 :- EdgeRow] (=> (= (current-members-kobs e2) true) (= (current-members-q1 d (edge-set-seen n e2)) true)))
  (intros e2 q)
  (simp only [current-members-kobs] at q)
  (have k := (Nat.eq_of_beq_eq_true q))
  (have e (= (:kind (edge-set-seen n e2)) (:kind e2))) (rfl)
  (have z1 (= (Nat.beq (:kind (edge-set-seen n e2)) ek-wait) false)) (rw [e k])
  (have z2 (= (Nat.beq (:kind (edge-set-seen n e2)) ek-dep) false)) (rw [e k])
  (simp only [current-members-q1 z1 z2 Bool.or_false Bool.not_false Bool.true_or Bool.or_true]))

(a/theorem qk-inval [w :- World, e :- EdgeRow, d :- Nat, S :- (List Nat)]
  (=> (= (well-formed w) true) (List.Mem e (:edges w)) (= (tbl-all (current-members-qk d S) (:edges w)) true)
      (= (tbl-all (current-members-qk d (List.cons Nat (:id e) S)) (:edges (invalidate w e))) true))
  (intros hs me h)
  (simp only [invalidate comp-upd edge-upd set-comps set-edges])
  (exact (qk-upd-e w e d S (edge-set-phase ph-fired) current-members-tt (qk-q1-fired-tt d) hs me (Eq.refl true) h)))
(a/theorem qk-fdep [w :- World, e :- EdgeRow, d :- Nat, S :- (List Nat)]
  (=> (= (well-formed w) true) (List.Mem e (:edges w)) (= (deb-final w d) true) (= (tbl-all (current-members-qk d S) (:edges w)) true)
      (= (tbl-all (current-members-qk d (List.cons Nat (:id e) S)) (:edges (fire-dep w e))) true))
  (intros hs me hd h)
  (cases ha (act-with-member (:id e) (:acts w)))
  (case [none] (simp only [fire-dep ha]) (exact (qk-inval w e d S hs me h)))
  (case [some a]
    (cases hc (Bool.and (run-current-of w (:run a) (:creditor e)) (deb-avail w (:debtor e))))
    (case [false] (simp only [fire-dep ha hc]) (exact (qk-inval w e d S hs me h)))
    (case [true]
      (simp only [fire-dep ha hc deliver-dep])
      (apply qk-fill-slot)
      (cases hdf (deb-final w (:debtor e)))
      (case [true] (simp only [dep-consumed hdf]) (exact (qk-remove-edge d S w (:id e) h)))
      (case [false]
        (simp only [dep-consumed hdf edge-upd set-edges])
        (have dn (= (current-members-dne d e) true))
        (cases hde (Nat.beq (:debtor e) d))
        (case [false] (simp only [current-members-dne hde Bool.not_false]))
        (case [true] (rw [(Nat.eq_of_beq_eq_true hde)] at hdf) (rw [hd] at hdf) (cases hdf))
        (exact (qk-upd-e w e d S (edge-rearm (deb-value w (:debtor e)) (deb-version w (:debtor e))) (current-members-dne d)
                 (qk-q1-dne d (deb-value w (:debtor e)) (deb-version w (:debtor e))) hs me dn h))))))
(a/theorem qk-fwait [res :- RunResult, w :- World, e :- EdgeRow, d :- Nat, S :- (List Nat)]
  (=> (= (well-formed w) true) (List.Mem e (:edges w)) (= (tbl-all (current-members-qk d S) (:edges w)) true)
      (= (tbl-all (current-members-qk d (List.cons Nat (:id e) S)) (:edges (fire-wait res w e))) true))
  (intros hs me h)
  (have fi (= (tbl-all (current-members-qk d (List.cons Nat (:id e) S)) (:edges (edge-upd w (:id e) (edge-set-phase ph-fired)))) true))
  (simp only [edge-upd set-edges])
  (exact (qk-upd-e w e d S (edge-set-phase ph-fired) current-members-tt (qk-q1-fired-tt d) hs me (Eq.refl true) h))
  (cases hc (Nat.beq (:creditor e) 0))
  (case [true] (simp only [fire-wait hc]) (exact (qk-remove-edge d S w (:id e) h)))
  (case [false]
    (simp only [fire-wait hc])
    (cases ha (act-find w (:creditor e)))
    (case [none] (simp only [fire-wait-act ha]) (exact fi))
    (case [some a]
      (cases hr (run-current w (:run a)))
      (case [false] (simp only [fire-wait-act ha hr]) (exact fi))
      (case [true] (simp only [fire-wait-act ha hr]) (exact (qk-fill-slot _ _ a (:id e) res fi))))))
(a/theorem qk-fobs [w :- World, e :- EdgeRow, d :- Nat, S :- (List Nat)]
  (=> (= (well-formed w) true) (List.Mem e (:edges w)) (= (Nat.beq (:kind e) ek-observe) true) (= (tbl-all (current-members-qk d S) (:edges w)) true)
      (= (tbl-all (current-members-qk d (List.cons Nat (:id e) S)) (:edges (fire-observe w e))) true))
  (intros hs me hk3 h)
  (have ko (= (current-members-kobs e) true)) (simp only [current-members-kobs hk3])
  (have q (= (current-members-q1 d e) true))
  (have k := (Nat.eq_of_beq_eq_true hk3))
  (have z1 (= (Nat.beq (:kind e) ek-wait) false)) (rw [k])
  (have z2 (= (Nat.beq (:kind e) ek-dep) false)) (rw [k])
  (simp only [current-members-q1 z1 z2 Bool.or_false Bool.not_false Bool.true_or Bool.or_true])
  (cases hn (observe-new e (deb-version w (:debtor e))))
  (case [false] (simp only [fire-observe hn]) (exact (qk-keep w e d S hs me q h)))
  (case [true]
    (simp only [fire-observe hn edge-upd set-edges])
    (exact (qk-upd-e w e d S (edge-set-seen (deb-version w (:debtor e))) current-members-kobs (qk-q1-obs d (deb-version w (:debtor e))) hs me ko h))))
(a/theorem qk-fire [res :- RunResult, w :- World, y :- Nat, d :- Nat, S :- (List Nat)]
  (=> (= (well-formed w) true) (= (deb-final w d) true) (= (tbl-all (current-members-qk d S) (:edges w)) true)
      (= (tbl-all (current-members-qk d (List.cons Nat y S)) (:edges (fire-edge res w y))) true))
  (intros hs hd h)
  (cases hf (edge-find w y))
  (case [none]
    (simp only [fire-edge hf])
    (apply (qk-same d S y (:edges w) h))
    (intros e me hi)
    (have z := (has-of-mem EdgeRow edge-id e (:edges w) me))
    (have z2 := (tbl-find-none-has EdgeRow edge-id y (:edges w) hf))
    (have ei (= (edge-id e) y)) (exact (Nat.eq_of_beq_eq_true hi))
    (rw [ei z2] at z) (cases z))
  (case [some e]
    (have hi (= (:id e) y)) (exact (tbl-find-id EdgeRow edge-id y e (:edges w) hf))
    (have me := (tbl-find-mem EdgeRow edge-id y e (:edges w) hf))
    (rw [← hi])
    (have hf2 (= (edge-find w (:id e)) (Option.some EdgeRow e))) (rw [hi]) (exact hf)
    (cases hp (Nat.beq (:phase e) ph-armed))
    (case [false]
      (simp only [fire-edge hf2 hp])
      (have q (= (current-members-q1 d e) true)) (simp only [current-members-q1 hp Bool.not_false Bool.or_true])
      (exact (qk-keep w e d S hs me q h)))
    (case [true]
      (cases hk1 (Nat.beq (:kind e) ek-dep))
      (case [true] (simp only [fire-edge hf2 hp hk1]) (exact (qk-fdep w e d S hs me hd h)))
      (case [false]
        (cases hk2 (Nat.beq (:kind e) ek-wait))
        (case [true] (simp only [fire-edge hf2 hp hk1 hk2]) (exact (qk-fwait res w e d S hs me h)))
        (case [false]
          (cases hk3 (Nat.beq (:kind e) ek-observe))
          (case [true] (simp only [fire-edge hf2 hp hk1 hk2 hk3]) (exact (qk-fobs w e d S hs me hk3 h)))
          (case [false]
            (have q (= (current-members-q1 d e) true)) (simp only [current-members-q1 hk1 hk2 Bool.or_false Bool.not_false Bool.true_or Bool.or_true])
            (simp only [fire-edge hf2 hp hk1 hk2 hk3 fire-savepoint-todo]) (exact (qk-keep w e d S hs me q h))))))))

(a/theorem qk-sub [d :- Nat, S1 :- (List Nat), S2 :- (List Nat), es :- (List EdgeRow)]
  (=> (forall [y :- Nat] (=> (= (reach-mem y S2) true) (= (reach-mem y S1) true)))
      (= (tbl-all (current-members-qk d S1) es) true) (= (tbl-all (current-members-qk d S2) es) true))
  (intros hs h)
  (have g (forall [e :- EdgeRow] (=> (= (current-members-qk d S1 e) true) (= (current-members-qk d S2 e) true))))
  (intros e q)
  (cases hm (reach-mem (:id e) S2))
  (case [false] (simp only [current-members-qk hm Bool.not_false Bool.true_or]))
  (case [true] (simp only [current-members-qk (hs (:id e) hm) Bool.not_true Bool.false_or] at q) (simp only [current-members-qk q Bool.or_true]))
  (exact (tbl-all-mono EdgeRow _ _ g es h)))
(a/theorem qk-nil [d :- Nat, es :- (List EdgeRow)] (= (tbl-all (current-members-qk d (List.nil Nat)) es) true)
  (apply all-of-mem) (intros e me) (simp only [current-members-qk reach-mem Bool.not_false Bool.true_or]))
(a/theorem qk-fold [res :- RunResult, d :- Nat, xs :- (List Nat)]
  (forall [w :- World, S :- (List Nat)]
    (=> (= (well-formed w) true) (= (deb-final w d) true) (= (tbl-all (current-members-qk d S) (:edges w)) true)
        (= (tbl-all (current-members-qk d (List.append Nat xs S)) (:edges (nat-fold (fire-edge res) w xs))) true)))
  (induction xs)
  (case [nil] (intros w S hs hd q) (simp only [nat-fold List.append]) (exact q))
  (case [cons h t ih]
    (intros w S hs hd q)
    (simp only [nat-fold])
    (have q1 := (qk-fire res w h d S hs hd q))
    (have hs1 := (well-formed-fire-edge res w h hs))
    (have hd1 (= (deb-final (fire-edge res w h) d) true)) (exact (Eq.trans (tsq-final w (fire-edge res w h) d (tsq-fire-edge res w h)) hd))
    (have r := (ih (fire-edge res w h) (List.cons Nat h S) hs1 hd1 q1))
    (apply (qk-sub d (List.append Nat t (List.cons Nat h S)) (List.append Nat (List.cons Nat h t) S) _ _ r))
    (intros y hy)
    (simp only [reach-mem-append reach-mem-cons Bool.or_eq_true] at hy)
    (simp only [reach-mem-append reach-mem-cons Bool.or_eq_true])
    (cases hy)
    (case [inl z] (cases z) (case [inl z1] (exact (Or.inr (Or.inl z1)))) (case [inr z1] (exact (Or.inl z1))))
    (case [inr z] (exact (Or.inr (Or.inr z))))))

;; ---- T10 finalize only removes edges
(a/theorem all-finalize-loop [P :- (=> EdgeRow Bool), fuel :- (List Nat)]
  (forall [w :- World, ds :- (List Nat)] (=> (= (tbl-all P (:edges w)) true) (= (tbl-all P (:edges (:world (finalize-loop fuel w ds)))) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w ds q) (simp only [finalize-loop]) (exact q)
  (intros w ds q)
  (cases ds)
  (simp only [finalize-loop]) (exact q)
  (rename_i d t)
  (simp only [finalize-loop])
  (have q1 (= (tbl-all P (:edges (finalize-one w d))) true))
  (simp only [finalize-one drop-edges set-comps set-edges]) (exact (tbl-all-filter EdgeRow P _ (:edges w) q))
  (exact (ih _ _ q1)))
(a/theorem all-t10-finalize-debtor [P :- (=> EdgeRow Bool), w :- World, d :- Nat]
  (=> (= (tbl-all P (:edges w)) true) (= (tbl-all P (:edges (t10-finalize-debtor w d))) true))
  (intro q) (simp only [t10-finalize-debtor]) (exact (all-finalize-loop P (finalize-fuel w) w _ q)))

;; ---- T14's local part before the debtor side
(a/theorem task-cancel-result-run [t :- TaskRow] (= (:run (task-cancel-result t)) (:run t))
  (cases h (Nat.beq (:tag (:result t)) res-none)) (all_goals (simp [task-cancel-result h])))
(a/theorem current-members-cancel-mid [ym :- (List Nat), w :- World, r :- RunRow]
  (=> (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (reach-mem (:id t) ym) true)))
      (= (current-members ym w) true) (= (current-members ym (cancel-mid w r)) true))
  (intros htk h)
  (have h1 := (current-members-run-kill ym w (:id r) run-cancel-row run-cancel-row-id (fn [q :- RunRow] (Eq.refl (:of q))) (fn [q :- RunRow] (Eq.refl (:epoch q))) htk h))
  (simp only [cancel-mid])
  (exact (current-members-cleanup-set ym _ (:id r) (cleanup-rows-of w r) (current-members-cancel-res ym _ r (current-members-cancel-acts ym _ (:id r) h1)))))
(a/theorem marks-waiting-cancel-mid [hx :- (List Nat), w :- World, r :- RunRow]
  (=> (= (marks-waiting hx w) true) (= (marks-waiting hx (cancel-mid w r)) true))
  (intro h)
  (simp only [cancel-mid])
  (exact (marks-waiting-cleanup-set hx _ (:id r) (cleanup-rows-of w r) (marks-waiting-cancel-res hx _ r (marks-waiting-cancel-acts hx _ (:id r)
           (marks-waiting-run-upd hx w (:id r) run-cancel-row run-cancel-row-id h))))))
(a/theorem cmid-has [w :- World, r :- RunRow, y :- Nat]
  (= (tbl-has comp-id y (:comps (cancel-mid w r))) (tbl-has comp-id y (:comps w)))
  (have e1 := (hk-fold-has res-cancel (fn [w2 :- World, x2 :- Nat, y2 :- Nat] (Eq.refl (tbl-has comp-id y2 (:comps w2)))) (:resources r)
                (cancel-acts (run-upd w (:id r) run-cancel-row) (:id r)) y))
  (have e2 := (hk-fold-has drop-act (fn [w2 :- World, x2 :- Nat, y2 :- Nat] (hk-has-drop-act w2 x2 y2))
                (tbl-scan act-id (act-of-run (:id r)) (:acts (run-upd w (:id r) run-cancel-row))) (run-upd w (:id r) run-cancel-row) y))
  (exact (Eq.trans e1 e2)))
(a/theorem fm-cancel-mid [w :- World, r :- RunRow] (current-members-fm w (cancel-mid w r))
  (simp only [cancel-mid])
  (exact (fm-trans _ _ _ (fm-run-upd w (:id r) run-cancel-row (fn [q :- RunRow] (Eq.refl (current-members-run-key q))))
           (fm-trans _ _ _ (fm-cancel-acts _ (:id r)) (fm-trans _ _ _ (fm-cancel-res _ r) (fm-cleanup-set _ (:id r) (cleanup-rows-of w r)))))))
(a/theorem fold-tasks [f :- (=> World Nat World), hf :- (forall [w :- World, x :- Nat] (= (:tasks (f w x)) (:tasks w))), xs :- (List Nat)]
  (forall [w :- World] (= (:tasks (nat-fold f w xs)) (:tasks w)))
  (induction xs)
  (case [nil] (intro w) (simp only [nat-fold]))
  (case [cons h t ih] (intro w) (simp only [nat-fold]) (exact (Eq.trans (ih (f w h)) (hf w h)))))
(a/theorem fold-sources [f :- (=> World Nat World), hf :- (forall [w :- World, x :- Nat] (= (:sources (f w x)) (:sources w))), xs :- (List Nat)]
  (forall [w :- World] (= (:sources (nat-fold f w xs)) (:sources w)))
  (induction xs)
  (case [nil] (intro w) (simp only [nat-fold]))
  (case [cons h t ih] (intro w) (simp only [nat-fold]) (exact (Eq.trans (ih (f w h)) (hf w h)))))
(a/theorem cmid-tsq [w :- World, r :- RunRow] (current-members-tsq w (cancel-mid w r))
  (have t1 := (fold-tasks res-cancel (fn [w2 :- World, z :- Nat] (Eq.refl (:tasks w2))) (:resources r) (cancel-acts (run-upd w (:id r) run-cancel-row) (:id r))))
  (have t2 := (fold-tasks drop-act (fn [w2 :- World, z :- Nat] (Eq.refl (:tasks w2))) (tbl-scan act-id (act-of-run (:id r)) (:acts (run-upd w (:id r) run-cancel-row))) (run-upd w (:id r) run-cancel-row)))
  (have s1 := (fold-sources res-cancel (fn [w2 :- World, z :- Nat] (Eq.refl (:sources w2))) (:resources r) (cancel-acts (run-upd w (:id r) run-cancel-row) (:id r))))
  (have s2 := (fold-sources drop-act (fn [w2 :- World, z :- Nat] (Eq.refl (:sources w2))) (tbl-scan act-id (act-of-run (:id r)) (:acts (run-upd w (:id r) run-cancel-row))) (run-upd w (:id r) run-cancel-row)))
  (exact (And.intro (Eq.trans t1 t2) (Eq.trans s1 s2))))

;; ---- T14's debtor side on a task: the cancelled task is final
(a/theorem tbl-find-upd-same [A :- Type, idf :- (=> A Nat), x :- Nat, f :- (=> A A),
                              hf :- (forall [r :- A] (= (idf (f r)) (idf r))), xs :- (List A), a :- A]
  (=> (= (tbl-find idf x xs) (Option.some A a)) (= (tbl-find idf x (tbl-upd idf x f xs)) (Option.some A (f a))))
  (induction xs)
  (case [nil] (intro h) (simp [tbl-find] at h))
  (case [cons h t ih]
    (intro q)
    (cases hx (Nat.beq (idf h) x))
    (case [false] (simp only [tbl-find hx] at q) (simp only [tbl-upd hx tbl-find]) (exact (ih q)))
    (case [true]
      (simp only [tbl-find hx] at q)
      (have ea (= h a)) (exact (Option.some.inj q))
      (have hx2 (= (Nat.beq (idf (f h)) x) true)) (rw [hf]) (exact hx)
      (simp only [tbl-upd hx tbl-find hx2]) (rw [ea]))))
(a/theorem tcr-tag [t :- TaskRow] (= (Nat.beq (:tag (:result (task-cancel-result t))) res-none) false)
  (cases h (Nat.beq (:tag (:result t)) res-none))
  (case [false] (simp only [task-cancel-result h]) (try (exact h)))
  (case [true] (simp only [task-cancel-result h]) (try (rfl))))
(a/theorem tcr-final [w :- World, k :- Nat, t :- TaskRow]
  (=> (= (well-formed w) true) (= (task-find w k) (Option.some TaskRow t)) (= (deb-final (task-upd w k task-cancel-result) k) true))
  (intros hs ht)
  (have th := (tbl-find-has TaskRow task-id k t (:tasks w) ht))
  (have e1 (= (source-find (task-upd w k task-cancel-result) k) (source-find w k))) (rfl)
  (have e2 (= (task-find (task-upd w k task-cancel-result) k) (Option.some TaskRow (task-cancel-result t))))
  (exact (tbl-find-upd-same TaskRow task-id k task-cancel-result task-cancel-result-id (:tasks w) t ht))
  (cases hsf (source-find w k))
  (case [some s]
    (have sh := (tbl-find-has SourceRow source-id k s (:sources w) hsf))
    (have z := (current-members-source-not-task w k hs sh)) (rw [th] at z) (cases z))
  (case [none] (simp only [deb-final e1 hsf e2 tcr-tag Bool.not_false])))
(a/theorem current-members-cancel-task [ym :- (List Nat), hx :- (List Nat), w :- World, r :- RunRow]
  (=> (= (comp-find w (:of r)) (Option.none CompRow))
      (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (reach-mem (:id t) ym) true)))
      (= (marks-waiting hx w) true) (= (current-members ym w) true)
      (= (current-members ym (fire-task-cancelled (task-upd (cancel-mid w r) (:of r) task-cancel-result) (:of r))) true))
  (intros hc htk hk h)
  (have h4 := (current-members-cancel-mid ym w r htk h))
  (have h5 := (current-members-task-upd-m ym _ (:of r) task-cancel-result task-cancel-result-id task-cancel-result-run h4))
  (have k5 := (marks-waiting-task-upd hx _ (:of r) task-cancel-result task-cancel-result-id (marks-waiting-cancel-mid hx w r hk)))
  (have nc (= (tbl-has comp-id (:of r) (:comps (task-upd (cancel-mid w r) (:of r) task-cancel-result))) false))
  (exact (Eq.trans (cmid-has w r (:of r)) (tbl-find-none-has CompRow comp-id (:of r) (:comps w) hc)))
  (exact (current-members-fire-task-cancelled ym hx _ (:of r) nc k5 h5)))

;; at the end of the debtor side, every edge on the cancelled task is unarmed or a host edge
(a/theorem current-members-dx-of [cs :- (List CompRow), ts :- (List TaskRow), rs :- (List RunRow), d :- Nat, e :- EdgeRow]
  (=> (= (:debtor e) d) (= (edge-kinds-one e) true) (= (current-members-q1 d e) true) (= (current-members-dx cs ts rs e) true))
  (intros hd he hq)
  (cases hp (Nat.beq (:phase e) ph-armed))
  (case [false] (simp only [current-members-dx hp Bool.not_false Bool.true_or]))
  (case [true]
    (have db (= (Nat.beq (:debtor e) d) true)) (rw [hd]) (exact (Nat.beq_refl _))
    (simp only [current-members-q1 db hp Bool.not_true Bool.false_or Bool.or_false] at hq)
    (have hq2 := (bnot-true _ hq))
    (simp only [Bool.or_eq_false_iff] at hq2)
    (simp only [edge-kinds-one (And.left hq2) (And.right hq2) Bool.false_or Bool.and_eq_true] at he)
    (simp only [current-members-dx hp (And.right hq2) (And.right he) Bool.not_true Bool.not_false Bool.false_or Bool.true_and Bool.true_or])))

(a/theorem current-members-cancel-task-x [xm :- (List Nat), hx :- (List Nat), w :- World, r :- RunRow, t0 :- TaskRow]
  (=> (= (comp-find w (:of r)) (Option.none CompRow)) (= (task-find w (:of r)) (Option.some TaskRow t0)) (= (reach-mem (:of r) xm) false)
      (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (:id t) (:of r))))
      (= (marks-waiting hx w) true) (= (edge-kinds w) true) (= (current-members xm w) true)
      (= (current-members xm (fire-task-cancelled (task-upd (cancel-mid w r) (:of r) task-cancel-result) (:of r))) true))
  (intros hc ht hxk tf hk he h)
  (have hs := (current-members-well-formed xm w h))
  (have htk (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (reach-mem (:id t) (List.cons Nat (:of r) xm)) true))))
  (intros t mt et) (rw [(tf t mt et)]) (exact (current-members-rm-head2 (:of r) xm))
  (have H7 := (current-members-cancel-task (List.cons Nat (:of r) xm) hx w r hc htk hk (current-members-xm-cons xm (:of r) w h)))
  (have ht2 := (tbl-find-has TaskRow task-id (:of r) t0 (:tasks w) ht))
  ;; K is no computation at the end
  (have hcx (= (tbl-has comp-id (:of r) (:comps (fire-task-cancelled (task-upd (cancel-mid w r) (:of r) task-cancel-result) (:of r)))) false))
  (simp only [fire-task-cancelled])
  (rw [hk-has-t10-finalize-debtor]) (rw [hk-fold-fire-has])
  (exact (Eq.trans (cmid-has w r (:of r)) (tbl-find-none-has CompRow comp-id (:of r) (:comps w) hc)))
  ;; K is free (it names no edge before, and freeness carries forward)
  (have ne (= (tbl-has edge-id (:of r) (:edges w)) false))
  (cases q (tbl-has edge-id (:of r) (:edges w)))
  (case [false] (rfl))
  (case [true] (have z := (current-members-edge-not-task w (:of r) hs q)) (rw [ht2] at z) (cases z))
  (have fr0 := (current-members-free-noedge xm w (:of r) (current-members-rest-of xm w h) ne))
  (have fmc := (fm-trans _ _ _ (fm-cancel-mid w r) (fm-trans _ _ _ (fm-task-upd _ (:of r) task-cancel-result) (fm-fire-task-cancelled _ (:of r)))))
  (have hfr := (fm-free xm w _ (:of r) fmc fr0))
  ;; the edges on K: no armed wait/dep edge, observe edges are the host's
  (have hs4 := (cancel-mid-well-formed w r hs))
  (have hs5 := (well-formed-task-upd _ (:of r) task-cancel-result task-cancel-result-id hs4))
  (have tf4 (= (task-find (cancel-mid w r) (:of r)) (Option.some TaskRow t0)))
  (simp only [task-find]) (exact (Eq.trans (congrArg (tbl-find task-id (:of r)) (And.left (cmid-tsq w r))) ht))
  (have hd5 := (tcr-final (cancel-mid w r) (:of r) t0 hs4 tf4))
  (have A6 := (qk-fold res-cancelled (:of r) (tbl-scan edge-id (on-task (:of r)) (:edges (task-upd (cancel-mid w r) (:of r) task-cancel-result)))
                (task-upd (cancel-mid w r) (:of r) task-cancel-result) (List.nil Nat) hs5 hd5 (qk-nil (:of r) _)))
  (have B6 := (ek-nat-fold (fire-edge res-cancelled) (ek-fire-edge res-cancelled)
                (tbl-scan edge-id (on-task (:of r)) (:edges (task-upd (cancel-mid w r) (:of r) task-cancel-result)))
                (task-upd (cancel-mid w r) (:of r) task-cancel-result)))
  (simp only [hk-ek] at B6)
  (have C6 (= (tbl-all (current-members-q1 (:of r)) (:edges (nat-fold (fire-edge res-cancelled) (task-upd (cancel-mid w r) (:of r) task-cancel-result)
                                                (tbl-scan edge-id (on-task (:of r)) (:edges (task-upd (cancel-mid w r) (:of r) task-cancel-result)))))) true))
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
    (simp only [hk-kk Bool.and_eq_true] at k0)
    (have i0 := (Nat.eq_of_beq_eq_true (And.left k0)))
    (have j0 := (Nat.eq_of_beq_eq_true (And.left (And.right k0))))
    (have d0 := (Nat.eq_of_beq_eq_true (And.left (And.right (And.right (And.right k0))))))
    (have ot (= (on-task (:of r) e0) true))
    (simp only [on-task]) (rw [d0 j0]) (rw [(Nat.eq_of_beq_eq_true de)])
    (simp only [Nat.beq_refl Bool.true_and]) (simp only [Bool.or_eq_true] at kd) (simp only [Bool.or_eq_true]) (exact (Or.inl kd))
    (have ml := (scan-mem EdgeRow edge-id (on-task (:of r)) e0 _ m0 ot))
    (have ml2 (= (reach-mem (:id e) (List.append Nat (tbl-scan edge-id (on-task (:of r)) (:edges (task-upd (cancel-mid w r) (:of r) task-cancel-result))) (List.nil Nat))) true))
    (rw [reach-mem-append]) (rw [← i0]) (simp only [edge-id] at ml) (simp only [ml Bool.true_or])
    (have qk := (tbl-all-mem EdgeRow _ e _ A6 me))
    (simp only [current-members-qk ml2 hq Bool.not_true Bool.false_or] at qk) (cases qk))
  (have C7 := (all-t10-finalize-debtor (current-members-q1 (:of r)) _ (:of r) C6))
  (have E7 := (edge-kinds-fire-task-cancelled _ (:of r) (edge-kinds-task-upd _ (:of r) task-cancel-result task-cancel-result-id
                (edge-kinds-cleanup-set _ (:id r) (cleanup-rows-of w r) (edge-kinds-cancel-res _ r (edge-kinds-cancel-acts _ (:id r)
                  (edge-kinds-run-upd w (:id r) run-cancel-row run-cancel-row-id he)))))))
  (have hdx (forall [e :- EdgeRow] (=> (List.Mem e (:edges (fire-task-cancelled (task-upd (cancel-mid w r) (:of r) task-cancel-result) (:of r))))
                                       (= (:debtor e) (:of r))
                                       (= (current-members-dx (:comps (fire-task-cancelled (task-upd (cancel-mid w r) (:of r) task-cancel-result) (:of r)))
                                                 (:tasks (fire-task-cancelled (task-upd (cancel-mid w r) (:of r) task-cancel-result) (:of r)))
                                                 (:runs (fire-task-cancelled (task-upd (cancel-mid w r) (:of r) task-cancel-result) (:of r))) e) true))))
  (intros e me de)
  (exact (current-members-dx-of _ _ _ (:of r) e de (tbl-all-mem EdgeRow _ e _ (edge-kinds-rest-of _ E7) me) (tbl-all-mem EdgeRow _ e _ C7 me)))
  (exact (current-members-intro xm _ (current-members-well-formed _ _ H7) (current-members-undo-d xm _ (:of r) hcx hdx (current-members-well-formed _ _ H7) hfr (current-members-rest-of _ _ H7)))))

;; ---- T14's local part (cancel-run-local): a computation run (no task points at it: i10-current-exempt's tof-pair), a task run
;; whose task is absent or already exempt, or a task run with the task exempt until its on-task edges have fired
(a/theorem current-members-tof-g [gx :- (List Nat), gk :- (List Nat), w :- World, r :- RunRow]
  (=> (= (i10-current-exempt gx gk w) true) (List.Mem r (:runs w))
      (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (:id t) (:of r)))))
  (intros hg mr t mt et)
  (have rp := (run-id-pos w r (i10-current-exempt-well-formed _ _ w hg) mr))
  (have p := (i10-current-exempt-tof gx gk w r t hg mr mt))
  (have er (= (Nat.beq (:id r) (:run t)) true)) (rw [et]) (exact (Nat.beq_refl _))
  (simp only [tof-pair i10-current-run-key i10-current-task-key rp er Bool.not_true Bool.false_or] at p)
  (exact (Eq.symm (Nat.eq_of_beq_eq_true p))))
;; ---- §4.3 the router obligation: it closes source rows (streams, ctl, T), settles open replies (deliver-res on a
;; source row, no computation), counts aliases on T and marks the router done; marks-waiting is carried through
(a/theorem current-members-oblig-close [xm :- (List Nat), hx :- (List Nat), fl :- Bool, v :- Nat, w :- World, s :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-close fl v w s)) true))
  (intros hk h)
  (cases hf (source-find w s))
  (case [none] (simp only [oblig-close hf]) (exact h))
  (case [some x]
    (cases ho (:open x))
    (case [false] (simp only [oblig-close hf ho]) (exact h))
    (case [true]
      (simp only [oblig-close hf ho])
      (exact (current-members-close-source xm hx _ s
               (Eq.trans (hk-has-end-link w (:tail x) fl v s)
                 (hk-source-not-comp w s (current-members-well-formed xm w h) (tbl-find-has SourceRow source-id s x (:sources w) hf)))
               (marks-waiting-end-link hx w (:tail x) fl v hk) (current-members-end-link xm hx w (:tail x) fl v hk h))))))
(a/theorem current-members-oblig-tails [xm :- (List Nat), hx :- (List Nat), fl :- Bool, v :- Nat, w :- World, x :- RouterRow]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-tails fl v w x)) true))
  (intros hk h)
  (have k1 := (marks-waiting-oblig-close hx fl v w (:ctl x) hk))
  (have h1 := (current-members-oblig-close xm hx fl v w (:ctl x) hk h))
  (have k2 := (marks-waiting-nat-fold hx (oblig-close fl v) (marks-waiting-oblig-close hx fl v) (:streams x) _ k1))
  (have h2 := (nat-fold-pres2 (marks-waiting hx) (current-members xm) (oblig-close fl v) (marks-waiting-oblig-close hx fl v)
                (current-members-oblig-close xm hx fl v) (:streams x) _ k1 h1))
  (simp only [oblig-tails])
  (exact (current-members-end-link xm hx _ (:t x) fl v k2 h2)))
(a/theorem current-members-settle-reply [xm :- (List Nat), hx :- (List Nat), w :- World, d :- Nat, v :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (settle-reply w d v)) true))
  (intros hk h)
  (cases hr (opt-test reply-open (source-find w d)))
  (case [false] (simp only [settle-reply hr]) (exact h))
  (case [true]
    (simp only [settle-reply hr])
    (exact (current-members-deliver-res xm hx w d v _ (hk-source-not-comp w d (current-members-well-formed xm w h) (opt-test-source-has w reply-open d hr)) hk h))))
(a/theorem current-members-alias-count [xm :- (List Nat), w :- World, t :- Nat]
  (=> (= (current-members xm w) true) (= (current-members xm (alias-count w t)) true))
  (intro h)
  (cases hi (Bool.or (inherited w t) (:released w)))
  (case [false] (simp only [alias-count hi]) (exact (current-members-source-upd xm w t source-handle-inc source-handle-inc-id h)))
  (case [true] (simp only [alias-count hi]) (exact h)))
(a/theorem current-members-oblig-reply [xm :- (List Nat), hx :- (List Nat), t :- Nat, w :- World, d :- Nat, a :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-reply t w d a)) true))
  (intros hk h) (simp only [oblig-reply])
  (exact (current-members-alias-count xm _ t (current-members-settle-reply xm hx w d a hk h))))
(a/theorem current-members-oblig-replies-of [xm :- (List Nat), hx :- (List Nat), t :- Nat, ds :- (List Nat)]
  (forall [w :- World, as :- (List Nat)] (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-replies-of t w ds as)) true)))
  (induction ds)
  (case [nil] (intros w as hk h) (simp only [oblig-replies-of]) (exact h))
  (case [cons d dt ih]
    (intros w as hk h)
    (cases as)
    (case [nil] (simp only [oblig-replies-of])
      (exact (ih _ _ (marks-waiting-oblig-reply hx t w d 0 hk) (current-members-oblig-reply xm hx t w d 0 hk h))))
    (case [cons a at] (simp only [oblig-replies-of])
      (exact (ih _ _ (marks-waiting-oblig-reply hx t w d a hk) (current-members-oblig-reply xm hx t w d a hk h))))))
(a/theorem current-members-oblig-replies [xm :- (List Nat), hx :- (List Nat), w :- World, x :- RouterRow]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-replies w x)) true))
  (intros hk h)
  (cases hw (:winding w))
  (case [false] (simp only [oblig-replies hw]) (exact (current-members-oblig-replies-of xm hx (:t x) (:pending x) w _ hk h)))
  (case [true] (simp only [oblig-replies hw]) (exact h)))
(a/theorem current-members-oblig-run [xm :- (List Nat), hx :- (List Nat), w :- World, x :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-run w x tag v)) true))
  (intros hk h) (simp only [oblig-run])
  (exact (current-members-router-upd xm _ (:id x) (router-done-row tag)
           (current-members-oblig-replies xm hx _ x (marks-waiting-oblig-tails hx _ v w x hk) (current-members-oblig-tails xm hx _ v w x hk h)))))
(a/theorem current-members-oblig-raise [xm :- (List Nat), hx :- (List Nat), w :- World, x :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-raise w x tag v)) true))
  (intros hk h)
  (cases hu (:unborn w))
  (case [false] (simp only [oblig-raise hu]) (exact (current-members-oblig-run xm hx w x tag v hk h)))
  (case [true] (simp only [oblig-raise hu]) (exact h)))
(a/theorem current-members-oblig-worker [xm :- (List Nat), hx :- (List Nat), w :- World, k :- Nat, tag :- Nat, v :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-worker w k tag v)) true))
  (intros hk h)
  (cases hf (router-of-worker k (:routers w)))
  (case [none] (simp only [oblig-worker hf]) (exact h))
  (case [some x] (simp only [oblig-worker hf]) (exact (current-members-oblig-raise xm hx w x tag v hk h))))
(a/theorem current-members-oblig-done [xm :- (List Nat), hx :- (List Nat), w :- World, k :- Nat, res :- RunResult]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-done w k res)) true))
  (intros hk h)
  (cases hf (router-of-worker k (:routers w)))
  (case [none] (simp only [oblig-done hf]) (exact h))
  (case [some x] (simp only [oblig-done hf]) (exact (current-members-oblig-raise xm hx w x _ _ hk h))))
(a/theorem current-members-oblig-local [xm :- (List Nat), hx :- (List Nat), w :- World, x :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-local w x)) true))
  (intros hk h)
  (cases hf (router-find w x))
  (case [none] (simp only [oblig-local hf]) (exact h))
  (case [some rx]
    (cases hl (local-worker w rx))
    (case [false] (simp only [oblig-local hf hl]) (exact h))
    (case [true] (simp only [oblig-local hf hl]) (exact (current-members-oblig-raise xm hx w rx rs-cancelled cancelled-code hk h)))))
(a/theorem current-members-oblig-locals [xm :- (List Nat), hx :- (List Nat), w :- World]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-locals w)) true))
  (intros hk h) (simp only [oblig-locals])
  (exact (nat-fold-pres2 (marks-waiting hx) (current-members xm) oblig-local (marks-waiting-oblig-local hx) (current-members-oblig-local xm hx)
           (tbl-ids router-id (:routers w)) w hk h)))
(a/theorem current-members-oblig-running [xm :- (List Nat), hx :- (List Nat), w :- World, x :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-running w x)) true))
  (intros hk h)
  (cases hf (router-running-of x (:routers w)))
  (case [none] (simp only [oblig-running hf]) (exact h))
  (case [some rx] (simp only [oblig-running hf]) (exact (current-members-oblig-run xm hx w rx rs-cancelled cancelled-code hk h))))
(a/theorem current-members-act-owed [xm :- (List Nat), hx :- (List Nat), w :- World]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (act-owed w)) true))
  (intros hk h) (simp only [act-owed])
  ;; the unborn mark and the owed set are read by neither predicate
  (have k0 (= (marks-waiting hx (set-owed (set-unborn w false) (List.nil Nat))) true)) (exact hk)
  (have h0 (= (current-members xm (set-owed (set-unborn w false) (List.nil Nat))) true)) (exact h)
  (exact (nat-fold-pres2 (marks-waiting hx) (current-members xm) oblig-running (marks-waiting-oblig-running hx) (current-members-oblig-running xm hx)
           (:owed w) _ k0 h0)))
(a/theorem current-members-oblig-sweep [xm :- (List Nat), hx :- (List Nat), w :- World]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (oblig-sweep w)) true))
  (intros hk h) (simp only [oblig-sweep])
  (exact (nat-fold-pres2 (marks-waiting hx) (current-members xm) oblig-running (marks-waiting-oblig-running hx) (current-members-oblig-running xm hx)
           (tbl-ids router-id (:routers w)) w hk h)))
;; T14's debtor side on a task debtor (no computation) keeps marks-waiting up to its obligation
(a/theorem marks-waiting-cancel-task-world [hx :- (List Nat), w :- World, r :- RunRow]
  (=> (= (comp-find w (:of r)) (Option.none CompRow)) (= (marks-waiting hx w) true)
      (= (marks-waiting hx (clear-rtasks (fire-task-cancelled (task-upd (cancel-mid w r) (:of r) task-cancel-result) (:of r)) (:of r))) true))
  (intros hc hk)
  (have nc (= (tbl-has comp-id (:of r) (:comps (task-upd (cancel-mid w r) (:of r) task-cancel-result))) false))
  (exact (Eq.trans (cmid-has w r (:of r)) (tbl-find-none-has CompRow comp-id (:of r) (:comps w) hc)))
  (exact (marks-waiting-clear-rtasks hx _ (:of r) (marks-waiting-fire-task-cancelled hx _ (:of r) nc
           (marks-waiting-task-upd hx _ (:of r) task-cancel-result task-cancel-result-id (marks-waiting-cancel-mid hx w r hk))))))
;; C0: T14 on a realizer task clears its link's rtask (a source frame)
(tree/restate! H3 '[well-formed-clear-rtasks])
(a/theorem current-members-cancel-run-local-g [xm :- (List Nat), hx :- (List Nat), gx :- (List Nat), gk :- (List Nat), w :- World, r :- RunRow, rep :- Bool]
  (=> (List.Mem r (:runs w)) (= (i10-current-exempt gx gk w) true) (= (marks-waiting hx w) true) (= (edge-kinds w) true) (= (current-members xm w) true)
      (= (current-members xm (cancel-run-local w r rep)) true))
  (intros mr hg hk he h)
  (have hs := (current-members-well-formed xm w h))
  (have tf := (current-members-tof-g gx gk w r hg mr))
  (have e0 (= (cancel-run-local w r rep) (cancel-debtor rep (cancel-mid w r) r))) (rfl)
  (rw [e0])
  (cases hc (comp-find w (:of r)))
  (case [some c]
    (have chs := (tbl-find-has CompRow comp-id (:of r) c (:comps w) hc))
    (have htk (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (reach-mem (:id t) xm) true))))
    (intros t mt et)
    (have z := (hk-task-not-comp w (:id t) hs (has-of-mem TaskRow task-id t (:tasks w) mt)))
    (have z2 (= (tbl-has comp-id (:id t) (:comps w)) true)) (rw [(tf t mt et)]) (exact chs)
    (rw [z2] at z) (cases z)
    (have h4 := (current-members-cancel-mid xm w r htk h))
    (cases hrp (Bool.and rep (comp-has (cancel-mid w r) (:of r))))
    (case [true] (simp only [cancel-debtor hrp]) (exact h4))
    (case [false]
      (simp only [cancel-debtor hrp])
      (cases hc2 (comp-find (cancel-mid w r) (:of r)))
      (case [none]
        (have z := (tbl-find-none-has CompRow comp-id (:of r) _ hc2))
        (rw [(cmid-has w r (:of r)) chs] at z) (cases z))
      (case [some c2]
        (cases hep (Nat.beq (:epoch r) (:epoch c2)))
        (case [false] (simp only [debtor-side hc2 hep]) (exact h4))
        (case [true] (simp only [debtor-side hc2 hep])
          (exact (current-members-invalidate-dependents xm _ (:of r) (current-members-fire-waits-cancelled xm _ (:of r) h4)))))))
  (case [none]
    (have nc0 := (tbl-find-none-has CompRow comp-id (:of r) (:comps w) hc))
    (have nc (= (tbl-has comp-id (:of r) (:comps (cancel-mid w r))) false)) (rw [(cmid-has w r (:of r))]) (exact nc0)
    (have hrp (= (Bool.and rep (comp-has (cancel-mid w r) (:of r))) false)) (simp only [comp-has nc Bool.and_false])
    (have hc2 (= (comp-find (cancel-mid w r) (:of r)) (Option.none CompRow)))
    (cases q (comp-find (cancel-mid w r) (:of r)))
    (case [none] (rfl))
    (case [some c2] (have z := (tbl-find-has CompRow comp-id (:of r) c2 _ q)) (rw [nc] at z) (cases z))
    (simp only [cancel-debtor hrp debtor-side hc2])
    (cases ht (task-find w (:of r)))
    (case [none]
      (have htk (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (reach-mem (:id t) xm) true))))
      (intros t mt et)
      (have z := (has-of-mem TaskRow task-id t (:tasks w) mt))
      (have z2 := (tbl-find-none-has TaskRow task-id (:of r) (:tasks w) ht))
      (have ei (= (task-id t) (:of r))) (exact (tf t mt et))
      (rw [ei z2] at z) (cases z)
      (exact (current-members-oblig-worker xm hx _ (:of r) rs-cancelled cancelled-code (marks-waiting-cancel-task-world hx w r hc hk)
                 (current-members-clear-rtasks xm _ (:of r) (current-members-cancel-task xm hx w r hc htk hk h)))))
    (case [some t0]
      (cases hxk (reach-mem (:of r) xm))
      (case [true]
        (have htk (forall [t :- TaskRow] (=> (List.Mem t (:tasks w)) (= (:run t) (:id r)) (= (reach-mem (:id t) xm) true))))
        (intros t mt et) (rw [(tf t mt et)]) (exact hxk)
        (exact (current-members-oblig-worker xm hx _ (:of r) rs-cancelled cancelled-code (marks-waiting-cancel-task-world hx w r hc hk)
                 (current-members-clear-rtasks xm _ (:of r) (current-members-cancel-task xm hx w r hc htk hk h)))))
      (case [false] (exact (current-members-oblig-worker xm hx _ (:of r) rs-cancelled cancelled-code (marks-waiting-cancel-task-world hx w r hc hk)
                             (current-members-clear-rtasks xm _ (:of r) (current-members-cancel-task-x xm hx w r t0 hc ht hxk tf hk he h))))))))

;; Retirement and scope-close use this frame lemma.
(tree/restate! H3 '[well-formed-remove-if-empty])

;; ---- T13 retire: the run row (retirable, so dead) stays dead through close-local (run-retirable), so run-del is allowed
(a/theorem current-members-t13-retire-with-subtree [xm :- (List Nat), hx :- (List Nat), w :- World, r :- RunRow, sub :- (List Nat)]
  (=> (List.Mem r (:runs w)) (= (retirable r) true) (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (t13-retire-with-subtree w r sub)) true))
  (intros mr hr hk h)
  (have hs := (current-members-well-formed xm w h))
  (have dr := (retirable-dead r hr))
  (have h1 := (current-members-clear-comp-run xm w r mr dr h))
  (have k1 := (marks-waiting-clear-comp-run hx w r hk))
  (have h2 := (current-members-close-local xm hx _ sub k1 h1))
  (have u := (uniq-all RunRow run-id retirable r (:runs w) (lit-runs-nodup w hs) mr hr))
  (have kr0 (= (run-retirable (:id r) w) true))
  (apply (run-retirable-intro (:id r) w hs))
  (simp only [run-retirable-rest])
  (apply all-of-mem) (intros q mq)
  (have z := (tbl-all-mem RunRow _ q _ u mq))
  (simp only [same-id-then run-id] at z) (simp only [kr-ok]) (exact z)
  (have kr2 := (run-retirable-close-local (:id r) _ sub (run-retirable-clear-comp-run (:id r) w r kr0)))
  (have hn (= (tbl-all (same-id-then run-id (:id r) (fn [q :- RunRow] (Bool.not (run-alive q)))) (:runs (close-local (clear-comp-run w r) sub))) true))
  (apply all-of-mem) (intros q mq)
  (have z := (tbl-all-mem RunRow _ q _ (run-retirable-rest-of _ _ kr2) mq))
  (simp only [kr-ok Bool.or_eq_true] at z)
  (simp only [same-id-then run-id Bool.or_eq_true])
  (cases z)
  (case [inl z1] (exact (Or.inl z1)))
  (case [inr z1] (apply Or.inr) (simp only [(retirable-dead q z1) Bool.not_false]))
  (have h3a := (current-members-run-del xm _ (:id r) hn h2))
  (simp only [t13-retire-with-subtree])
  (exact (current-members-remove-if-empty xm _ sub (current-members-cleanup-del xm _ (:id r) h3a))))
(a/theorem current-members-retire-run [xm :- (List Nat), hx :- (List Nat), w :- World, r :- RunRow]
  (=> (List.Mem r (:runs w)) (= (retirable r) true) (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (retire-run w r)) true))
  (intros mr hr hk h) (exact (current-members-t13-retire-with-subtree xm hx w r (scope-subtree w (:scope r)) mr hr hk h)))
(a/theorem current-members-close-scope-local [xm :- (List Nat), hx :- (List Nat), w :- World, s :- Nat]
  (=> (= (marks-waiting hx w) true) (= (current-members xm w) true) (= (current-members xm (close-scope-local w s)) true))
  (intros hk h)
  (simp only [close-scope-local t16-close-with-subtree])
  (exact (current-members-remove-if-empty xm _ (scope-subtree w s) (current-members-close-local xm hx w (scope-subtree w s) hk h))))

;; ---- a cascade job, then the cascade (carrying marks-waiting, i10-current-exempt with every run exempt from the job condition, edge-kinds)
(a/theorem current-members-job-apply-g [xm :- (List Nat), hx :- (List Nat), gx :- (List Nat), gk :- (List Nat), w :- World, j :- Job]
  (=> (= (i10-current-exempt gx gk w) true) (= (marks-waiting hx w) true) (= (edge-kinds w) true) (= (current-members xm w) true) (= (current-members xm (job-apply w j)) true))
  (intros hg hk he h)
  (cases j)
  (case [jcancel rid rep]
    (cases hf (run-find w rid))
    (case [none] (simp only [job-apply hf]) (exact h))
    (case [some r]
      (cases ha (run-alive r))
      (case [false] (simp only [job-apply hf ha]) (exact h))
      (case [true] (simp only [job-apply hf ha])
        (exact (current-members-cancel-run-local-g xm hx gx gk w r rep (tbl-find-mem RunRow run-id rid r (:runs w) hf) hg hk he h)))))
  (case [jretire rid]
    (cases hf (run-find w rid))
    (case [none] (simp only [job-apply hf]) (exact h))
    (case [some r]
      (cases ha (retirable r))
      (case [false] (simp only [job-apply hf ha]) (exact h))
      (case [true] (simp only [job-apply hf ha])
        (exact (current-members-retire-run xm hx w r (tbl-find-mem RunRow run-id rid r (:runs w) hf) ha hk h)))))
  (case [jclose s]
    (cases hs (scope-has w s))
    (case [false] (simp only [job-apply hs]) (exact h))
    (case [true] (simp only [job-apply hs]) (exact (current-members-close-scope-local xm hx w s hk h)))))
(a/theorem current-members-cascade-g [xm :- (List Nat), hx :- (List Nat), gx :- (List Nat), gk :- (List Nat), fuel :- (List Nat)]
  (forall [w :- World, js :- (List Job)]
    (=> (= (tbl-all (job-ok gx gk w) js) true) (= (i10-current-exempt gx gk w) true) (= (marks-waiting hx w) true) (= (edge-kinds w) true)
        (= (current-members xm w) true) (= (current-members xm (:world (cascade fuel w js))) true)))
  (induction fuel)
  (case [nil] (intros w js hj hg hk he h) (simp only [cascade]) (exact h))
  (case [cons x f ih]
    (intros w js hj hg hk he h)
    (cases js)
    (case [nil] (simp only [cascade]) (exact h))
    (case [cons j t]
      (simp only [cascade])
      (have hs := (current-members-well-formed xm w h))
      (have hj1 := (jl-step gx gk w j t hs hj))
      (simp only [tbl-all Bool.and_eq_true] at hj)
      (exact (ih _ _ hj1 (i10-current-exempt-job-apply gx gk w j (And.left hj) hg) (marks-waiting-job-apply hx w j hk) (edge-kinds-job-apply w j he)
               (current-members-job-apply-g xm hx gx gk w j hg hk he h))))))
(a/theorem i10-current-exempt-gk-mono-g [gx :- (List Nat), gk :- (List Nat), w :- World] (=> (= (i10-current-exempt gx gk w) true) (= (i10-current-exempt gx (gk-all w gk) w) true))
  (intro h)
  (have hs := (i10-current-exempt-well-formed _ _ w h))
  (have hr := (i10-current-exempt-rest-of _ _ w h))
  (simp only [i10-current-exempt-rest i10-current-exempt-keys-ok Bool.and_eq_true] at hr)
  (have g (forall [k :- I10CurrentRunKey] (=> (= (i10-current-run-ok gx gk (i10-current-comp-keys (:comps w)) (i10-current-task-keys (:tasks w)) (:next-id w) k) true)
                                  (= (i10-current-run-ok gx (gk-all w gk) (i10-current-comp-keys (:comps w)) (i10-current-task-keys (:tasks w)) (:next-id w) k) true))))
  (intros k q)
  (simp only [i10-current-run-ok Bool.and_eq_true] at q) (simp only [i10-current-run-ok Bool.and_eq_true])
  (apply And.intro)
  (apply (tbl-all-mono I10CurrentCompKey (rc-ok gx gk k) (rc-ok gx (gk-all w gk) k) _ _ (And.left q)))
  (intros c z)
  (simp only [rc-ok Bool.or_eq_true] at z) (simp only [rc-ok gk-all reach-mem-append Bool.or_eq_true])
  (cases z) (case [inl z1] (exact (Or.inl (Or.inr z1)))) (case [inr z1] (exact (Or.inr z1)))
  (exact (And.right q))
  (have a1 (= (tbl-all (i10-current-run-ok gx (gk-all w gk) (i10-current-comp-keys (:comps w)) (i10-current-task-keys (:tasks w)) (:next-id w)) (i10-current-run-keys (:released w) (:runs w))) true))
  (exact (tbl-all-mono I10CurrentRunKey _ _ g _ (And.left hr)))
  (apply (i10-current-exempt-intro _ _ w hs))
  (simp only [i10-current-exempt-rest i10-current-exempt-keys-ok a1 (And.left (And.right hr)) (And.right (And.right hr)) Bool.and_self]))
(a/theorem ncw-all-g [gx :- (List Nat), gk :- (List Nat), x :- Nat, w :- World] (= (ncw gx (gk-all w gk) x w) true)
  (have a (= (tbl-all (i10-current-transport-row (nc-run gx (gk-all w gk) x) (cs10s (:comps w))) (rs10s (:runs w))) true))
  (rw [all-rs10s])
  (apply all-of-mem) (intros r mr)
  (simp only [i10-current-transport-row])
  (apply all-of-mem) (intros c mc)
  (have z := (mem-ids-has RunRow run-id r (:runs w) mr))
  (rw [← reach-mem-nat-mem] at z)
  (simp only [run-id] at z)
  (simp only [nc-run rs10 gk-all reach-mem-append z Bool.true_or Bool.or_true])
  (have b (= (tbl-all tt-c (cs10s (:comps w))) true)) (apply all-of-mem) (intros c mc) (rfl)
  (simp only [ncw nqk a b Bool.and_self]))
(a/theorem jok-all-g [gx :- (List Nat), gk :- (List Nat), w :- World, js :- (List Job)] (= (tbl-all (job-ok gx (gk-all w gk) w) js) true)
  (apply all-of-mem) (intros j mj)
  (cases j)
  (case [jcancel x rep] (simp only [job-ok ncr ncw-all-g Bool.true_or]))
  (case [jretire x] (simp only [job-ok]))
  (case [jclose s] (simp only [job-ok])))
;; Theorem (cascades, current-members): any cascade from a world with i10-current-exempt (any exemption lists), marks-waiting and edge-kinds keeps current-members xm
(a/theorem current-members-run-cascade-g [xm :- (List Nat), hx :- (List Nat), gx :- (List Nat), gk :- (List Nat), w :- World, js :- (List Job)]
  (=> (= (i10-current-exempt gx gk w) true) (= (marks-waiting hx w) true) (= (edge-kinds w) true) (= (current-members xm w) true) (= (current-members xm (run-cascade w js)) true))
  (intros hg hk he h)
  (simp only [run-cascade cascade-run])
  (exact (current-members-cascade-g xm hx gx (gk-all w gk) (cascade-fuel w js) w js (jok-all-g gx gk w js) (i10-current-exempt-gk-mono-g gx gk w hg) hk he h)))

;; ---- the transitions that run a cascade (premises marks-waiting, i10-current-exempt with any lists, edge-kinds of the input world)
(a/theorem current-members-t14-cancel [xm :- (List Nat), hxm :- (List Nat), gxz :- (List Nat), gkz :- (List Nat), w :- World, rid :- Nat, rep :- Bool]
  (=> (= (marks-waiting hxm w) true) (= (i10-current-exempt gxz gkz w) true) (= (edge-kinds w) true) (= (current-members xm w) true) (= (current-members xm (:world (t14-cancel w rid rep))) true))
  (intros hk hg he h)
  (cases hf (run-find w rid))
  (case [none] (simp only [t14-cancel hf refuse]) (exact h))
  (case [some r]
    (cases ha (run-alive r))
    (case [false] (simp only [t14-cancel hf ha refuse]) (exact h))
    (case [true] (simp only [t14-cancel hf ha accept]) (exact (current-members-run-cascade-g xm hxm gxz gkz w _ hg hk he h)))))
(a/theorem current-members-t14-host-cancel [xm :- (List Nat), hxm :- (List Nat), gxz :- (List Nat), gkz :- (List Nat), w :- World, rid :- Nat]
  (=> (= (marks-waiting hxm w) true) (= (i10-current-exempt gxz gkz w) true) (= (edge-kinds w) true) (= (current-members xm w) true) (= (current-members xm (:world (t14-host-cancel w rid))) true))
  (intros hk hg he h)
  (cases hf (run-find w rid))
  (case [none] (simp only [t14-host-cancel hf refuse]) (exact h))
  (case [some r]
    (cases hc (host-cancel-ok w r))
    (case [false]
      ;; C1: a done task run's cancel cascades over its scope subtree
      (cases hd (host-cancel-done w r))
      (case [false] (simp only [t14-host-cancel hf hc cancel-done hd refuse]) (exact h))
      (case [true] (simp only [t14-host-cancel hf hc cancel-done hd accept]) (exact (current-members-run-cascade-g xm hxm gxz gkz w _ hg hk he h))))
    (case [true] (simp only [t14-host-cancel hf hc]) (exact (current-members-t14-cancel xm hxm gxz gkz w rid false hk hg he h)))))
(a/theorem current-members-t16-close-scope [xm :- (List Nat), hxm :- (List Nat), gxz :- (List Nat), gkz :- (List Nat), w :- World, s :- Nat]
  (=> (= (marks-waiting hxm w) true) (= (i10-current-exempt gxz gkz w) true) (= (edge-kinds w) true) (= (current-members xm w) true) (= (current-members xm (:world (t16-close-scope w s))) true))
  (intros hk hg he h)
  (cases hs (scope-has w s))
  (case [false] (simp only [t16-close-scope hs refuse]) (exact h))
  (case [true] (simp only [t16-close-scope hs accept]) (exact (current-members-run-cascade-g xm hxm gxz gkz w _ hg hk he h))))
(a/theorem current-members-t-close-scope [xm :- (List Nat), hxm :- (List Nat), gxz :- (List Nat), gkz :- (List Nat), w :- World, s :- Nat]
  (=> (= (marks-waiting hxm w) true) (= (i10-current-exempt gxz gkz w) true) (= (edge-kinds w) true) (= (current-members xm w) true) (= (current-members xm (:world (t-close-scope w s))) true))
  (intros hk hg he h)
  (cases hc (scope-explicit-at w s))
  (case [false] (simp only [t-close-scope hc close-absent-world]) (exact h))
  (case [true] (simp only [t-close-scope hc]) (exact (current-members-t16-close-scope xm hxm gxz gkz w s hk hg he h))))
(a/theorem current-members-t15-resource-ack [xm :- (List Nat), hxm :- (List Nat), gxz :- (List Nat), gkz :- (List Nat), w :- World, z :- Nat]
  (=> (= (marks-waiting hxm w) true) (= (i10-current-exempt gxz gkz w) true) (= (edge-kinds w) true) (= (current-members xm w) true) (= (current-members xm (:world (t15-resource-ack w z))) true))
  (intros hk hg he h)
  (cases hok (ack-tok-ok w z))
  (case [false] (simp only [t15-resource-ack hok refuse]) (exact h))
  (case [true]
    (cases hf (resource-find w z))
    (case [none] (simp only [t15-resource-ack hok hf refuse]) (exact h))
    (case [some zr]
      (simp only [t15-resource-ack hok hf accept t13-retire])
      (have hu (= (tbl-all (no-debtor z) (:edges w)) true))
      (simp only [ack-tok-ok Bool.and_eq_true] at hok) (exact (And.right hok))
      (exact (current-members-run-cascade-g xm hxm gxz gkz _ _ (i10-current-exempt-ack-raw gxz gkz w z (:owner zr) hu hg) (marks-waiting-ack-raw hxm w z (:owner zr) hu hk)
               (edge-kinds-ack-raw w z (:owner zr) hu he) (current-members-ack-raw xm w z (:owner zr) hu h))))))
(a/theorem current-members-t-slice-exit [xm :- (List Nat), hxm :- (List Nat), gxz :- (List Nat), gkz :- (List Nat), w :- World, rid :- Nat]
  (=> (= (marks-waiting hxm w) true) (= (i10-current-exempt gxz gkz w) true) (= (edge-kinds w) true) (= (current-members xm w) true) (= (current-members xm (:world (t-slice-exit w rid))) true))
  (intros hk hg he h)
  (cases hf (run-find w rid))
  (case [none] (simp only [t-slice-exit hf refuse]) (exact h))
  (case [some r]
    (cases hx (exit-ready r))
    (case [false] (simp only [t-slice-exit hf hx refuse]) (exact h))
    (case [true]
      (simp only [t-slice-exit hf hx accept t13-retire])
      (exact (current-members-run-cascade-g xm hxm gxz gkz _ _
               (i10-current-exempt-run-upd gxz gkz w rid run-fin-pop-end run-fin-pop-end-id (fn [b :- Bool, q :- RunRow] (Eq.refl (i10-current-run-key b q))) hg)
               (marks-waiting-run-upd hxm w rid run-fin-pop-end run-fin-pop-end-id hk)
               (edge-kinds-run-upd w rid run-fin-pop-end run-fin-pop-end-id he)
               (current-members-run-upd-m xm w rid run-fin-pop-end run-fin-pop-end-id (fn [q :- RunRow] (Eq.refl (:of q))) (fn [q :- RunRow] (Eq.refl (:epoch q)))
                 (fn [q :- RunRow, z :- (= (run-alive q) true)] z) h))))))
(a/theorem current-members-cancel-losers [xm :- (List Nat), hxm :- (List Nat), gxz :- (List Nat), gkz :- (List Nat), w0 :- World, w1 :- World]
  (=> (= (marks-waiting hxm w1) true) (= (i10-current-exempt gxz gkz w1) true) (= (edge-kinds w1) true) (= (current-members xm w1) true) (= (current-members xm (cancel-losers w0 w1)) true))
  (intros hk hg he h) (simp only [cancel-losers]) (exact (current-members-run-cascade-g xm hxm gxz gkz w1 _ hg hk he h)))

;; current-members's own proofs of the cascade and its callers: they take marks-waiting, i10-current-exempt and edge-kinds of their input (their callers thread them)
(swap! (:renames H3) assoc 'well-formed-run-cascade 'current-members-run-cascade-g 'well-formed-t14-cancel 'current-members-t14-cancel 'well-formed-t14-host-cancel 'current-members-t14-host-cancel 'well-formed-t16-close-scope 'current-members-t16-close-scope
       'well-formed-t-close-scope 'current-members-t-close-scope 'well-formed-t15-resource-ack 'current-members-t15-resource-ack 'well-formed-t-slice-exit 'current-members-t-slice-exit 'well-formed-cancel-losers 'current-members-cancel-losers
       'well-formed-retire-run 'current-members-retire-run 'well-formed-close-scope-local 'current-members-close-scope-local 'well-formed-job-apply 'current-members-job-apply-g)
