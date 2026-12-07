(ns ^:ansatz/lean spindel.proof.completion.quiet
  "C1 completion stability, layer 1 (notes/history/PLAN.md C1, `hq`): a step keeps a released world released
  (`step-released`) and a quiet world (released, no run) quiet.

    stays-released rb w   well-formed w and (b -> released w): the bundle copy of every well-formed lemma of the step
               (`step-stays-released`), so released stays released (`step-released`).
    host-roots-revoked w       well-formed w and K (`host-roots-revoked-rest` = `host-roots-revoked-pending-rest` and `host-roots-revoked-handles-rest`): once
               released, pending-act = 0, no pin and no host-creditor edge (`host-roots-revoked-pending-rest`) and every computation,
               task and source has handle count 0 and no row is inherited any more (base = 0: T21 ends the cut's
               admission) (`host-roots-revoked-handles-rest`, `hz-all`); `step-k`, `k-empty`. On the
               generic tree; its table (`tree/part! GK`) says where the base proof is not enough: where
               an edge is inserted (track, reactivation, await, take: no host root, `host-free`; T8,
               T22: only while not released, transition's `world-released`/`host-await-refused`), at pin/unpin, at a
               row edit of a computation/task/source (the count stays 0: default, a site rule for
               decrements, `-open` for handle-new's h1 under the guard), at the creations (handles 1,
               only while not released: the fact `world-released w = false` comes from transition's guards and
               is forwarded down to the creation) and at T21 (`host-roots-revoked-t21-release-world`: revoke, then
               `zero-handles-hz`, then the wind-down's resource cancels, closes and cancel cascade).
    savepoints-revoked w       well-formed w and GK's savepoint clause (`savepoints-revoked-rest`): once released, no
               resource is an armed savepoint, so root 6 (the own publications whose savepoint is armed) is empty
               (Part C, `step-savepoints-revoked`). T21's wind-down cancels every run, and an armed savepoint's owner run is
               alive (`savepoint-owner-alive`, spindel.completion.savepoint-owner) and exists (I1's R1): none is left
               (`t21-no-held-savepoint`); after T21, T17 arms none (`arm-allowed`). Its step takes acts-parked, i1-runs
               and savepoint-owner-alive of the input world, threaded down to T21.

  The three parts are restated from the generic step tree (spindel.proof.pres.tree); the bundle record and
  the primitive cells are spindel.inv.copier's (`mk-bundle`, `prim!`)."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
            [spindel.completion.quiet :refer :all]
            [spindel.proof.pres.frames :as frames]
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
            [spindel.progress.casc :refer :all]
            [spindel.proof.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.proof.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.proof.inv :refer :all]
            [spindel.proof.pres.tree :as tree]
            [spindel.proof.pres.part :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.proof.inv.copier :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.proof.inv.base :refer :all]
            [spindel.completion.released :refer :all]
            [spindel.proof.completion.released :refer :all]
            [spindel.inv.i1-runs :refer [i1-runs]]
            [spindel.proof.inv.i1-runs]
            [spindel.completion.savepoint-owner :refer :all]
            [spindel.proof.completion.savepoint-owner :refer :all]
            [spindel.inv.marks-step :refer [chain-to-marks-waiting]]
            [spindel.proof.inv.marks-step]))

(a/theorem host-roots-revoked-well-formed [w :- World] (=> (= (host-roots-revoked w) true) (= (well-formed w) true))
  (intro h) (simp only [host-roots-revoked Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem host-roots-revoked-rest-of [w :- World] (=> (= (host-roots-revoked w) true) (= (host-roots-revoked-rest w) true))
  (intro h) (simp only [host-roots-revoked Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem host-roots-revoked-intro [w :- World] (=> (= (well-formed w) true) (= (host-roots-revoked-rest w) true) (= (host-roots-revoked w) true))
  (intros h1 h2) (simp only [host-roots-revoked h1 h2 Bool.and_self]))
(a/theorem host-roots-revoked-parts [w :- World]
  (=> (= (host-roots-revoked w) true)
      (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (host-roots-revoked-well-formed w h))))

;; the rest part from the fields it reads
(a/theorem host-roots-revoked-pending-rest-mono [w :- World, w2 :- World]
  (=> (= (:pending-act w2) (:pending-act w)) (= (:released w2) (:released w)) (= (:pins w2) (:pins w))
      (=> (= (tbl-all not-host (:edges w)) true) (= (tbl-all not-host (:edges w2)) true))
      (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest w2) true))
  (intros e1 e2 e3 he h)
  (simp only [host-roots-revoked-pending-rest e1 e2 e3])
  (cases hr (:released w))
  (case [false] (simp only [Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [host-roots-revoked-pending-rest hr Bool.not_true Bool.false_or Bool.and_eq_true] at h)
    (simp only [Bool.not_true Bool.false_or (And.left h) (And.left (And.right h))
                (he (And.right (And.right h))) Bool.and_self])))

(a/theorem nh-upd [x :- Nat, f :- (=> EdgeRow EdgeRow),
                   hk :- (forall [e :- EdgeRow] (= (:kind (f e)) (:kind e))),
                   hc :- (forall [e :- EdgeRow] (= (:creditor (f e)) (:creditor e))), es :- (List EdgeRow)]
  (= (tbl-all not-host (tbl-upd edge-id x f es)) (tbl-all not-host es))
  (have hf (forall [e :- EdgeRow] (= (not-host (f e)) (not-host e))))
  (intro e) (simp only [not-host host-cred (hk e) (hc e)])
  (exact (tbl-all-upd-same EdgeRow edge-id x f not-host hf es)))

(a/theorem host-roots-revoked-pending-rest-edge-upd [w :- World, x :- Nat, f :- (=> EdgeRow EdgeRow),
                             hk :- (forall [e :- EdgeRow] (= (:kind (f e)) (:kind e))),
                             hc :- (forall [e :- EdgeRow] (= (:creditor (f e)) (:creditor e)))]
  (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (edge-upd w x f)) true))
  (intro h)
  (have e (= (:edges (edge-upd w x f)) (tbl-upd edge-id x f (:edges w)))) (rfl)
  (exact (host-roots-revoked-pending-rest-mono w (edge-upd w x f) (rfl) (rfl) (rfl)
           (fn [q :- (= (tbl-all not-host (:edges w)) true)] (Eq.trans (congrArg (tbl-all not-host) e) (Eq.trans (nh-upd x f hk hc (:edges w)) q))) h)))
(a/theorem host-roots-revoked-pending-rest-mark-edge [w :- World, x :- Nat] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (mark-edge w x)) true))
  (intro h)
  (cases hf (edge-find w x))
  (case [none] (simp only [mark-edge hf]) (exact h))
  (case [some e] (cases hm (:marked e))
    (case [true] (simp only [mark-edge hf hm]) (exact h))
    (case [false] (simp only [mark-edge hf hm])
      (exact (host-roots-revoked-pending-rest-edge-upd w x (edge-set-marked true) (fn [q :- EdgeRow] (Eq.refl (:kind q))) (fn [q :- EdgeRow] (Eq.refl (:creditor q))) h)))))
(a/theorem host-roots-revoked-pending-rest-unmark-edge [w :- World, x :- Nat] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (unmark-edge w x)) true))
  (intro h)
  (cases hf (edge-find w x))
  (case [none] (simp only [unmark-edge hf]) (exact h))
  (case [some e] (cases hm (:marked e))
    (case [false] (simp only [unmark-edge hf hm]) (exact h))
    (case [true] (simp only [unmark-edge hf hm])
      (exact (host-roots-revoked-pending-rest-edge-upd w x (edge-set-marked false) (fn [q :- EdgeRow] (Eq.refl (:kind q))) (fn [q :- EdgeRow] (Eq.refl (:creditor q))) h)))))
(a/theorem host-roots-revoked-pending-rest-edge-del [w :- World, x :- Nat] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (edge-del w x)) true))
  (intro h)
  (have e (= (:edges (edge-del w x)) (tbl-del edge-id x (:edges w)))) (rfl)
  (exact (host-roots-revoked-pending-rest-mono w (edge-del w x) (rfl) (rfl) (rfl)
           (fn [q :- (= (tbl-all not-host (:edges w)) true)]
             (Eq.trans (congrArg (tbl-all not-host) e)
               (tbl-all-del EdgeRow edge-id x not-host not-host (fn [r :- EdgeRow, a1 :- (= (not-host r) true), a2 :- (= (Nat.beq (edge-id r) x) false)] a1) (:edges w) q))) h)))
(a/theorem host-roots-revoked-pending-rest-remove-edge [w :- World, x :- Nat] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (remove-edge w x)) true))
  (intro h)
  (cases hf (edge-find w x))
  (case [none] (simp only [remove-edge hf]) (exact h))
  (case [some e] (cases hm (:marked e))
    (all_goals (simp only [remove-edge hf hm]))
    (all_goals (exact (host-roots-revoked-pending-rest-edge-del w x h)))))
(a/theorem host-roots-revoked-pending-rest-filter-edges [w :- World, w2 :- World, p :- (=> EdgeRow Bool)]
  (=> (= (:pending-act w2) (:pending-act w)) (= (:released w2) (:released w)) (= (:pins w2) (:pins w))
      (= (:edges w2) (tbl-filter p (:edges w))) (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest w2) true))
  (intros e1 e2 e3 e5 h)
  (exact (host-roots-revoked-pending-rest-mono w w2 e1 e2 e3
           (fn [q :- (= (tbl-all not-host (:edges w)) true)] (Eq.trans (congrArg (tbl-all not-host) e5) (tbl-all-filter EdgeRow not-host p (:edges w) q))) h)))
(a/theorem host-roots-revoked-pending-rest-drop-cred [w :- World, a :- Nat] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (drop-cred-edges w a)) true))
  (intro h) (exact (host-roots-revoked-pending-rest-filter-edges w (drop-cred-edges w a) (cred-ne a) (rfl) (rfl) (rfl) (rfl) h)))
(a/theorem host-roots-revoked-pending-rest-drop-edges [w :- World, p :- (=> EdgeRow Bool)] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (drop-edges w p)) true))
  (intro h) (exact (host-roots-revoked-pending-rest-filter-edges w (drop-edges w p) p (rfl) (rfl) (rfl) (rfl) h)))
(a/theorem host-roots-revoked-pending-rest-filter [w :- World, K :- (=> Nat Bool)] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (filter-world K w)) true))
  (intro h)
  (exact (host-roots-revoked-pending-rest-mono w (filter-world K w) (rfl) (rfl) (rfl)
           (fn [q :- (= (tbl-all not-host (:edges w)) true)] (tbl-all-keep-same EdgeRow K edge-id not-host (:edges w) q)) h)))
(a/theorem host-roots-revoked-pending-rest-pub-upd [w :- World, x :- Nat, f :- (=> PubRow PubRow)] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (pub-upd w x f)) true))
  (intro h)
  (exact (host-roots-revoked-pending-rest-mono w (pub-upd w x f) (rfl) (rfl) (rfl) (fn [q :- (= (tbl-all not-host (:edges w)) true)] q) h)))
;; a new edge that is not a host root, or the world is not released
(a/theorem host-free-rel [w :- World, e :- EdgeRow] (=> (= (host-free w e) true) (= (:released w) true) (= (not-host e) true))
  (intros hf hr) (simp only [host-free hr Bool.not_true Bool.false_or] at hf) (exact hf))
(a/theorem nh-cons [x :- EdgeRow, xs :- (List EdgeRow)]
  (=> (= (not-host x) true) (= (tbl-all not-host xs) true) (= (tbl-all not-host (List.cons EdgeRow x xs)) true))
  (intros h1 h2) (simp only [tbl-all h1 h2 Bool.and_self]))
(a/theorem host-roots-revoked-pending-rest-mono-rel [w :- World, w2 :- World]
  (=> (= (:pending-act w2) (:pending-act w)) (= (:released w2) (:released w)) (= (:pins w2) (:pins w))
      (=> (= (:released w) true) (= (tbl-all not-host (:edges w)) true) (= (tbl-all not-host (:edges w2)) true))
      (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest w2) true))
  (intros e1 e2 e3 he h)
  (simp only [host-roots-revoked-pending-rest e1 e2 e3])
  (cases hr (:released w))
  (case [false] (simp only [Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [host-roots-revoked-pending-rest hr Bool.not_true Bool.false_or Bool.and_eq_true] at h)
    (simp only [Bool.not_true Bool.false_or (And.left h) (And.left (And.right h))
                (he hr (And.right (And.right h))) Bool.and_self])))
;; a new edge that is not a host root, or the world is not released
(a/theorem host-roots-revoked-pending-rest-insert [w :- World, e :- EdgeRow] (=> (= (host-free w e) true) (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (insert-edge-fresh w e)) true))
  (intros hf h)
  (have e1 (= (:edges (insert-edge-fresh w e)) (List.cons EdgeRow (edge-set-marked false (edge-set-id (:next-id w) e)) (:edges w)))) (rfl)
  (have nh (= (not-host (edge-set-marked false (edge-set-id (:next-id w) e))) (not-host e))) (rfl)
  (exact (host-roots-revoked-pending-rest-mono-rel w (insert-edge-fresh w e) (rfl) (rfl) (rfl)
           (fn [hr :- (= (:released w) true), q :- (= (tbl-all not-host (:edges w)) true)]
             (Eq.trans (congrArg (tbl-all not-host) e1) (nh-cons _ _ (Eq.trans nh (host-free-rel w e hf hr)) q)))
           h)))

(a/theorem host-free-nh [w :- World, e :- EdgeRow] (=> (= (not-host e) true) (= (host-free w e) true))
  (intro h) (simp only [host-free h Bool.or_true]))
(a/theorem host-free-open [w :- World, e :- EdgeRow] (=> (= (world-released w) false) (= (host-free w e) true))
  (intro h) (simp only [world-released] at h) (simp only [host-free h Bool.not_false Bool.true_or]))
(a/theorem host-await-root [w :- World, d :- Nat] (=> (= (host-await-refused w d) false) (= (world-released w) false))
  (intro h) (cases hr (world-released w)) (case [false] (rfl)) (case [true] (simp [host-await-refused hr] at h)))
(a/theorem next-pos [w :- World] (=> (= (well-formed w) true) (= (Nat.beq (:next-id w) 0) false))
  (intro h)
  (have p := (And.right (And.right (well-formed-parts w h))))
  (simp only [ids-ok ids-below Bool.and_eq_true Nat.blt_eq] at p)
  (have q := (And.left (And.right p)))
  (cases hb (Nat.beq (:next-id w) 0)) (case [false] (rfl))
  (case [true] (have z := (Nat.eq_of_beq_eq_true hb)) (omega)))
(a/theorem take-edge-nh [r :- RunRow, w :- World, x :- Nat] (=> (= (well-formed w) true) (= (not-host (take-edge r (:next-id w) x)) true))
  (intro h) (simp only [not-host host-cred take-edge ek-wait ek-observe (next-pos w h)]))

;; ---- the handle part (host-roots-revoked-handles-rest)
(a/theorem host-roots-revoked-rest-k0 [w :- World] (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-pending-rest w) true))
  (intro h) (simp only [host-roots-revoked-rest Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem host-roots-revoked-rest-gh [w :- World] (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-handles-rest w) true))
  (intro h) (simp only [host-roots-revoked-rest Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem host-roots-revoked-rest-mk [w :- World] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-rest w) true))
  (intros h1 h2) (simp only [host-roots-revoked-rest h1 h2 Bool.and_self]))
(a/theorem gh-open [w :- World] (=> (= (:released w) false) (= (host-roots-revoked-handles-rest w) true))
  (intro h) (simp only [host-roots-revoked-handles-rest h Bool.not_false Bool.true_or]))
(a/theorem gh-mono [w :- World, w2 :- World]
  (=> (= (:released w2) (:released w)) (= (:base w2) (:base w))
      (=> (= (tbl-all h0-c (:comps w)) true) (= (tbl-all h0-c (:comps w2)) true))
      (=> (= (tbl-all h0-t (:tasks w)) true) (= (tbl-all h0-t (:tasks w2)) true))
      (=> (= (tbl-all h0-s (:sources w)) true) (= (tbl-all h0-s (:sources w2)) true))
      (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest w2) true))
  (intros e eb hc ht hs h)
  (cases hr (:released w))
  (case [false] (exact (gh-open w2 (Eq.trans e hr))))
  (case [true]
    (simp only [host-roots-revoked-handles-rest hz-all hr Bool.not_true Bool.false_or Bool.and_eq_true] at h)
    (simp only [host-roots-revoked-handles-rest hz-all e eb hr (hc (And.left h)) (ht (And.left (And.right h))) (hs (And.left (And.right (And.right h))))
                (And.right (And.right (And.right h))) Bool.not_true Bool.false_or Bool.and_self])))
;; a comps-only edit
(a/theorem gh-comps [w :- World, w2 :- World]
  (=> (= (:released w2) (:released w)) (= (:base w2) (:base w)) (= (:tasks w2) (:tasks w)) (= (:sources w2) (:sources w))
      (=> (= (tbl-all h0-c (:comps w)) true) (= (tbl-all h0-c (:comps w2)) true))
      (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest w2) true))
  (intros e1 eb e2 e3 hc h)
  (exact (gh-mono w w2 e1 eb hc (fn [q :- (= (tbl-all h0-t (:tasks w)) true)] (Eq.trans (congrArg (tbl-all h0-t) e2) q))
           (fn [q :- (= (tbl-all h0-s (:sources w)) true)] (Eq.trans (congrArg (tbl-all h0-s) e3) q)) h)))

(a/theorem beq0-eq [n :- Nat] (=> (= (Nat.beq n 0) true) (= n 0)) (intro h) (exact (Nat.eq_of_beq_eq_true h)))
(a/theorem eq-beq0 [n :- Nat] (=> (= n 0) (= (Nat.beq n 0) true)) (intro h) (simp only [h Nat.beq_refl]))
(a/theorem sub1-zero [n :- Nat] (=> (= n 0) (= (- n 1) 0)) (intro h) (simp only [h]))
(a/theorem all-upd-keep [A :- Type, idf :- (=> A Nat), x :- Nat, f :- (=> A A), p :- (=> A Bool),
                         hp :- (forall [r :- A] (=> (= (p r) true) (= (p (f r)) true))), xs :- (List A)]
  (=> (= (tbl-all p xs) true) (= (tbl-all p (tbl-upd idf x f xs)) true))
  (intro h)
  (exact (tbl-all-upd A idf x f p p (fn [r :- A, h1 :- (= (p r) true), h2 :- (= (Nat.beq (idf r) x) true)] (hp r h1))
           (fn [r :- A, h1 :- (= (p r) true), h2 :- (= (Nat.beq (idf r) x) false)] h1) xs h)))
(a/theorem all-del-keep [A :- Type, idf :- (=> A Nat), x :- Nat, p :- (=> A Bool), xs :- (List A)]
  (=> (= (tbl-all p xs) true) (= (tbl-all p (tbl-del idf x xs)) true))
  (intro h)
  (exact (tbl-all-del A idf x p p (fn [r :- A, h1 :- (= (p r) true), h2 :- (= (Nat.beq (idf r) x) false)] h1) xs h)))
;; an edit keeps a zero count
(a/theorem hc-keep [f :- (=> CompRow CompRow), hz :- (forall [c :- CompRow] (=> (= (:handles c) 0) (= (:handles (f c)) 0)))]
  (forall [c :- CompRow] (=> (= (h0-c c) true) (= (h0-c (f c)) true)))
  (intros c q) (exact (eq-beq0 _ (hz c (beq0-eq _ q)))))
(a/theorem ht-keep [f :- (=> TaskRow TaskRow), hz :- (forall [t :- TaskRow] (=> (= (:handles t) 0) (= (:handles (f t)) 0)))]
  (forall [t :- TaskRow] (=> (= (h0-t t) true) (= (h0-t (f t)) true)))
  (intros t q) (exact (eq-beq0 _ (hz t (beq0-eq _ q)))))
(a/theorem hs-keep [f :- (=> SourceRow SourceRow), hz :- (forall [s :- SourceRow] (=> (= (:handles s) 0) (= (:handles (f s)) 0)))]
  (forall [s :- SourceRow] (=> (= (h0-s s) true) (= (h0-s (f s)) true)))
  (intros s q) (exact (eq-beq0 _ (hz s (beq0-eq _ q)))))
;; handles-preserving computation edits (the pending counts of the edge edits, comps-resync)
(a/theorem hc-same [f :- (=> CompRow CompRow), hh :- (forall [c :- CompRow] (= (:handles (f c)) (:handles c)))]
  (forall [c :- CompRow] (=> (= (h0-c c) true) (= (h0-c (f c)) true)))
  (intros c q) (simp only [h0-c (hh c)]) (exact q))
(a/theorem resync-h0 [es :- (List EdgeRow), cs :- (List CompRow)]
  (=> (= (tbl-all h0-c cs) true) (= (tbl-all h0-c (comps-resync es cs)) true))
  (induction cs)
  (case [nil] (intro h) (simp only [comps-resync tbl-all]))
  (case [cons c t ih]
    (intro h) (simp only [tbl-all Bool.and_eq_true] at h)
    (have e (= (h0-c (comp-resync es c)) (h0-c c))) (rfl)
    (simp only [comps-resync tbl-all e (And.left h) (ih (And.right h)) Bool.and_self])))

(a/theorem gh-comp-upd [w :- World, x :- Nat, f :- (=> CompRow CompRow),
                        hp :- (forall [c :- CompRow] (=> (= (h0-c c) true) (= (h0-c (f c)) true)))]
  (=> (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest (comp-upd w x f)) true))
  (intro h)
  (exact (gh-comps w (comp-upd w x f) (rfl) (rfl) (rfl) (rfl)
           (fn [q :- (= (tbl-all h0-c (:comps w)) true)] (all-upd-keep CompRow comp-id x f h0-c hp (:comps w) q)) h)))
(a/theorem gh-task-upd [w :- World, x :- Nat, f :- (=> TaskRow TaskRow),
                        hp :- (forall [t :- TaskRow] (=> (= (h0-t t) true) (= (h0-t (f t)) true)))]
  (=> (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest (task-upd w x f)) true))
  (intro h)
  (exact (gh-mono w (task-upd w x f) (rfl) (rfl) (fn [q :- (= (tbl-all h0-c (:comps w)) true)] q)
           (fn [q :- (= (tbl-all h0-t (:tasks w)) true)] (all-upd-keep TaskRow task-id x f h0-t hp (:tasks w) q))
           (fn [q :- (= (tbl-all h0-s (:sources w)) true)] q) h)))
(a/theorem gh-source-upd [w :- World, x :- Nat, f :- (=> SourceRow SourceRow),
                          hp :- (forall [s :- SourceRow] (=> (= (h0-s s) true) (= (h0-s (f s)) true)))]
  (=> (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest (source-upd w x f)) true))
  (intro h)
  (exact (gh-mono w (source-upd w x f) (rfl) (rfl) (fn [q :- (= (tbl-all h0-c (:comps w)) true)] q)
           (fn [q :- (= (tbl-all h0-t (:tasks w)) true)] q)
           (fn [q :- (= (tbl-all h0-s (:sources w)) true)] (all-upd-keep SourceRow source-id x f h0-s hp (:sources w) q)) h)))
(a/theorem gh-comp-del [w :- World, x :- Nat] (=> (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest (comp-del w x)) true))
  (intro h)
  (exact (gh-comps w (comp-del w x) (rfl) (rfl) (rfl) (rfl)
           (fn [q :- (= (tbl-all h0-c (:comps w)) true)] (all-del-keep CompRow comp-id x h0-c (:comps w) q)) h)))
(a/theorem gh-mark-edge [w :- World, x :- Nat] (=> (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest (mark-edge w x)) true))
  (intro h)
  (cases hf (edge-find w x))
  (case [none] (simp only [mark-edge hf]) (exact h))
  (case [some e] (cases hm (:marked e))
    (case [true] (simp only [mark-edge hf hm]) (exact h))
    (case [false] (simp only [mark-edge hf hm])
      (exact (gh-comp-upd (edge-upd w x (edge-set-marked true)) (:creditor e) comp-inc-pending
               (hc-same comp-inc-pending (fn [c :- CompRow] (Eq.refl (:handles c)))) h)))))
(a/theorem gh-unmark-edge [w :- World, x :- Nat] (=> (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest (unmark-edge w x)) true))
  (intro h)
  (cases hf (edge-find w x))
  (case [none] (simp only [unmark-edge hf]) (exact h))
  (case [some e] (cases hm (:marked e))
    (case [false] (simp only [unmark-edge hf hm]) (exact h))
    (case [true] (simp only [unmark-edge hf hm])
      (exact (gh-comp-upd (edge-upd w x (edge-set-marked false)) (:creditor e) comp-dec-pending
               (hc-same comp-dec-pending (fn [c :- CompRow] (Eq.refl (:handles c)))) h)))))
(a/theorem gh-remove-edge [w :- World, x :- Nat] (=> (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest (remove-edge w x)) true))
  (intro h)
  (cases hf (edge-find w x))
  (case [none] (simp only [remove-edge hf]) (exact h))
  (case [some e] (cases hm (:marked e))
    (case [false] (simp only [remove-edge hf hm]) (exact h))
    (case [true] (simp only [remove-edge hf hm])
      (exact (gh-comp-upd (edge-del w x) (:creditor e) comp-dec-pending
               (hc-same comp-dec-pending (fn [c :- CompRow] (Eq.refl (:handles c)))) h)))))
(a/theorem gh-drop-cred [w :- World, a :- Nat] (=> (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest (drop-cred-edges w a)) true))
  (intro h)
  (exact (gh-comp-upd (set-edges w (tbl-filter (cred-ne a) (:edges w))) a (comp-set-pending 0)
           (hc-same (comp-set-pending 0) (fn [c :- CompRow] (Eq.refl (:handles c)))) h)))
(a/theorem gh-drop-edges [w :- World, p :- (=> EdgeRow Bool)] (=> (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest (drop-edges w p)) true))
  (intro h)
  (exact (gh-comps w (drop-edges w p) (rfl) (rfl) (rfl) (rfl)
           (fn [q :- (= (tbl-all h0-c (:comps w)) true)] (resync-h0 (tbl-filter p (:edges w)) (:comps w) q)) h)))
(a/theorem gh-filter [w :- World, K :- (=> Nat Bool)] (=> (= (host-roots-revoked-handles-rest w) true) (= (host-roots-revoked-handles-rest (filter-world K w)) true))
  (intro h)
  (exact (gh-mono w (filter-world K w) (rfl) (rfl)
           (fn [q :- (= (tbl-all h0-c (:comps w)) true)] (tbl-all-keep-same CompRow K comp-id h0-c (:comps w) q))
           (fn [q :- (= (tbl-all h0-t (:tasks w)) true)] (tbl-all-keep-same TaskRow K task-id h0-t (:tasks w) q))
           (fn [q :- (= (tbl-all h0-s (:sources w)) true)] (tbl-all-keep-same SourceRow K source-id h0-s (:sources w) q)) h)))

;; the rest part, combined
(a/theorem host-roots-revoked-rest-edge-upd [w :- World, x :- Nat, f :- (=> EdgeRow EdgeRow),
                             hk :- (forall [e :- EdgeRow] (= (:kind (f e)) (:kind e))),
                             hc :- (forall [e :- EdgeRow] (= (:creditor (f e)) (:creditor e)))]
  (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (edge-upd w x f)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (host-roots-revoked-pending-rest-edge-upd w x f hk hc (host-roots-revoked-rest-k0 w h))) (exact (Eq.trans (rfl) (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-rest-mark-edge [w :- World, x :- Nat] (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (mark-edge w x)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (host-roots-revoked-pending-rest-mark-edge w x (host-roots-revoked-rest-k0 w h))) (exact (gh-mark-edge w x (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-rest-unmark-edge [w :- World, x :- Nat] (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (unmark-edge w x)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (host-roots-revoked-pending-rest-unmark-edge w x (host-roots-revoked-rest-k0 w h))) (exact (gh-unmark-edge w x (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-rest-remove-edge [w :- World, x :- Nat] (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (remove-edge w x)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (host-roots-revoked-pending-rest-remove-edge w x (host-roots-revoked-rest-k0 w h))) (exact (gh-remove-edge w x (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-rest-drop-cred [w :- World, a :- Nat] (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (drop-cred-edges w a)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (host-roots-revoked-pending-rest-drop-cred w a (host-roots-revoked-rest-k0 w h))) (exact (gh-drop-cred w a (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-rest-drop-act [w :- World, a :- Nat] (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (drop-act w a)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (host-roots-revoked-pending-rest-drop-cred w a (host-roots-revoked-rest-k0 w h))) (exact (Eq.trans (rfl) (gh-drop-cred w a (host-roots-revoked-rest-gh w h)))))
(a/theorem host-roots-revoked-rest-drop-edges [w :- World, p :- (=> EdgeRow Bool)] (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (drop-edges w p)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (host-roots-revoked-pending-rest-drop-edges w p (host-roots-revoked-rest-k0 w h))) (exact (gh-drop-edges w p (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-rest-filter [w :- World, K :- (=> Nat Bool)] (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (filter-world K w)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (host-roots-revoked-pending-rest-filter w K (host-roots-revoked-rest-k0 w h))) (exact (gh-filter w K (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-rest-insert [w :- World, e :- EdgeRow] (=> (= (host-free w e) true) (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (insert-edge-fresh w e)) true))
  (intros hf h) (apply host-roots-revoked-rest-mk) (exact (host-roots-revoked-pending-rest-insert w e hf (host-roots-revoked-rest-k0 w h))) (exact (Eq.trans (rfl) (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-insert-edge-fresh [w :- World, e :- EdgeRow]
  (=> (= (edge-ok-in w e) true) (= (host-free w e) true) (= (host-roots-revoked w) true) (= (host-roots-revoked (insert-edge-fresh w e)) true))
  (intros he hf h)
  (exact (host-roots-revoked-intro _ (well-formed-insert-edge-fresh w e he (host-roots-revoked-well-formed w h)) (host-roots-revoked-rest-insert w e hf (host-roots-revoked-rest-of w h)))))
(a/theorem host-roots-revoked-insert-edge-checked [w :- World, e :- EdgeRow]
  (=> (= (host-free w e) true) (= (host-roots-revoked w) true) (= (host-roots-revoked (insert-edge-checked w e)) true))
  (intros hf h)
  (cases hk (edge-ok-in w e))
  (case [false] (simp only [insert-edge-checked hk]) (exact h))
  (case [true] (simp only [insert-edge-checked hk]) (exact (host-roots-revoked-insert-edge-fresh w e hk hf h))))
(a/theorem host-roots-revoked-rest-comp-del [w :- World, x :- Nat] (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (comp-del w x)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (Eq.trans (rfl) (host-roots-revoked-rest-k0 w h))) (exact (gh-comp-del w x (host-roots-revoked-rest-gh w h))))
;; a row edit that keeps a zero count; one that sets 1 only while not released (handle-new's world-released)
(a/theorem host-roots-revoked-rest-comp-upd [w :- World, x :- Nat, f :- (=> CompRow CompRow),
                             hz :- (forall [c :- CompRow] (=> (= (:handles c) 0) (= (:handles (f c)) 0)))]
  (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (comp-upd w x f)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (Eq.trans (rfl) (host-roots-revoked-rest-k0 w h))) (exact (gh-comp-upd w x f (hc-keep f hz) (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-rest-task-upd [w :- World, x :- Nat, f :- (=> TaskRow TaskRow),
                             hz :- (forall [t :- TaskRow] (=> (= (:handles t) 0) (= (:handles (f t)) 0)))]
  (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (task-upd w x f)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (Eq.trans (rfl) (host-roots-revoked-rest-k0 w h))) (exact (gh-task-upd w x f (ht-keep f hz) (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-rest-source-upd [w :- World, x :- Nat, f :- (=> SourceRow SourceRow),
                               hz :- (forall [s :- SourceRow] (=> (= (:handles s) 0) (= (:handles (f s)) 0)))]
  (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (source-upd w x f)) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (Eq.trans (rfl) (host-roots-revoked-rest-k0 w h))) (exact (gh-source-upd w x f (hs-keep f hz) (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-rest-open [w2 :- World]
  (=> (= (:released w2) false) (= (host-roots-revoked-pending-rest w2) true) (= (host-roots-revoked-rest w2) true))
  (intros hr h) (apply host-roots-revoked-rest-mk) (exact h) (exact (gh-open w2 hr)))
(a/theorem root-open [w :- World] (=> (= (world-released w) false) (= (:released w) false))
  (intro h) (simp only [world-released] at h) (exact h))
(a/theorem body-root [w :- World, st :- Nat] (=> (= (create-in-scope-refused w st) false) (= (world-released w) false))
  (intro h) (cases hr (world-released w)) (case [false] (rfl)) (case [true] (simp [create-in-scope-refused hr Bool.or_true Bool.true_or] at h)))
(a/theorem cc-root [w :- World, st :- Nat] (=> (= (create-refused w st) false) (= (world-released w) false))
  (intro h) (cases hr (world-released w)) (case [false] (rfl)) (case [true] (simp [create-refused hr Bool.or_true] at h)))

;; the guard cast to a world made from w by edits that keep `released` (by rfl)
(a/theorem released-at [w :- World, w2 :- World]
  (=> (= (:released w2) (:released w)) (= (world-released w) false) (= (world-released w2) false))
  (intros e h) (simp only [world-released] at h) (simp only [world-released e]) (exact h))
(a/theorem bool-or-false-right [a :- Bool, b :- Bool] (=> (= (Bool.or a b) false) (= b false))
  (intro h) (cases b) (case [false] (rfl)) (case [true] (simp only [Bool.or_true] at h) (cases h)))
;; ---- §4.3: "not released" through the edits a router's rows are made after (a sealed sub's reply row follows
;; its link's end): the bundle copy of their well-formed lemmas
(a/theorem unreleased-well-formed [w :- World] (=> (= (unreleased w) true) (= (well-formed w) true))
  (intro h) (simp only [unreleased Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem unreleased-rest-of [w :- World] (=> (= (unreleased w) true) (= (unreleased-rest w) true))
  (intro h) (simp only [unreleased Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem unreleased-intro [w :- World] (=> (= (well-formed w) true) (= (unreleased-rest w) true) (= (unreleased w) true))
  (intros h1 h2) (simp only [unreleased h1 h2 Bool.and_self]))
(a/theorem unreleased-parts [w :- World]
  (=> (= (unreleased w) true) (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (unreleased-well-formed w h))))
(def GU (mk-bundle 'unreleased [] "unreleased-" {}))
(swap! (:renames GU) assoc 'well-formed-parts 'unreleased-parts)
(defpart GU :reads '[released])
(frames/frame-theorem! 'unreleased-rest-mark-edge 'unreleased-rest 'well-formed-mark-edge)
(frames/frame-theorem! 'unreleased-rest-unmark-edge 'unreleased-rest 'well-formed-unmark-edge)
(frames/frame-theorem! 'unreleased-rest-remove-edge 'unreleased-rest 'well-formed-remove-edge)
(tree/part! GU)
(tree/restate! GU '[well-formed-end-link])
(a/theorem end-link-unreleased [w :- World, x :- Nat, fl :- Bool, v :- Nat]
  (=> (= (well-formed w) true) (= (world-released w) false) (= (world-released (end-link w x fl v)) false))
  (intros h hr)
  (have hr2 (= (:released w) false)) (exact hr)
  (have u (= (unreleased w) true)) (simp only [unreleased unreleased-rest h hr2 Bool.not_false Bool.and_self])
  (have u2 := (unreleased-rest-of _ (unreleased-end-link w x fl v u)))
  (simp only [world-released])
  (cases q (:released (end-link w x fl v)))
  (case [false] (rfl))
  (case [true] (simp only [unreleased-rest q Bool.not_true] at u2) (cases u2)))

;; a sealed sub's link: made and ended in a world not released
(a/theorem sealed-link-unreleased [w :- World, v :- Nat]
  (=> (= (well-formed w) true) (= (world-released w) false) (= (world-released (end-link (terminal-link w) (:next-id w) true v)) false))
  (intros h hr)
  (exact (end-link-unreleased _ (:next-id w) true v (well-formed-terminal-link w h) (released-at w (terminal-link w) (rfl) hr))))

;; ---- host-roots-revoked on the generic tree (spindel.proof.pres.tree)
(def GK (mk-bundle 'host-roots-revoked [] "host-roots-revoked-"
          ;; a row edit's cell takes "a zero count stays zero"; by default the count is copied
          {'well-formed-comp-upd ['(fn [c :- CompRow, z :- (= (:handles c) 0)] z) 5]
           'well-formed-task-upd ['(fn [t :- TaskRow, z :- (= (:handles t) 0)] z) 4]
           'well-formed-source-upd ['(fn [t :- SourceRow, z :- (= (:handles t) 0)] z) 4]
           'well-formed-serve-or ['(fn [t :- SourceRow, z :- (= (:handles t) 0)] z) 5]}))
(swap! (:renames GK) assoc 'well-formed-parts 'host-roots-revoked-parts
       'well-formed-insert-edge-fresh 'host-roots-revoked-insert-edge-fresh 'well-formed-insert-edge-checked 'host-roots-revoked-insert-edge-checked)

(defpart GK :reads '[base comps edges pending-act pins released sources tasks])
(prim! GK 'well-formed-edge-upd '(host-roots-revoked-rest-edge-upd w x f hk hc R))
(prim! GK 'well-formed-mark-edge '(host-roots-revoked-rest-mark-edge w x R))
(prim! GK 'well-formed-unmark-edge '(host-roots-revoked-rest-unmark-edge w x R))
(prim! GK 'well-formed-remove-edge '(host-roots-revoked-rest-remove-edge w x R))
(prim! GK 'well-formed-drop-cred-edges '(host-roots-revoked-rest-drop-cred w a R))
(prim! GK 'well-formed-drop-act '(host-roots-revoked-rest-drop-act w a R))
(prim! GK 'well-formed-drop-edges '(host-roots-revoked-rest-drop-edges w p R))
(prim! GK 'well-formed-filter-world '(host-roots-revoked-rest-filter w K R))
(prim! GK 'well-formed-comp-del-unref '(host-roots-revoked-rest-comp-del w x R))

;; row edits: a zero count stays zero (default: the count is copied); handle-new's h1 only while not released
(a/theorem host-roots-revoked-comp-upd [w :- World, x :- Nat, f :- (=> CompRow CompRow),
                        hid :- (forall [c :- CompRow] (= (comp-id (f c)) (comp-id c))),
                        hp :- (forall [c :- CompRow] (= (:pending (f c)) (:pending c))),
                        hz :- (forall [c :- CompRow] (=> (= (:handles c) 0) (= (:handles (f c)) 0)))]
  (=> (= (host-roots-revoked w) true) (= (host-roots-revoked (comp-upd w x f)) true))
  (intro h) (exact (host-roots-revoked-intro _ (well-formed-comp-upd w x f hid hp (host-roots-revoked-well-formed w h)) (host-roots-revoked-rest-comp-upd w x f hz (host-roots-revoked-rest-of w h)))))
(a/theorem host-roots-revoked-task-upd [w :- World, x :- Nat, f :- (=> TaskRow TaskRow),
                        hf :- (forall [r :- TaskRow] (= (task-id (f r)) (task-id r))),
                        hz :- (forall [t :- TaskRow] (=> (= (:handles t) 0) (= (:handles (f t)) 0)))]
  (=> (= (host-roots-revoked w) true) (= (host-roots-revoked (task-upd w x f)) true))
  (intro h) (exact (host-roots-revoked-intro _ (well-formed-task-upd w x f hf (host-roots-revoked-well-formed w h)) (host-roots-revoked-rest-task-upd w x f hz (host-roots-revoked-rest-of w h)))))
(a/theorem host-roots-revoked-source-upd [w :- World, x :- Nat, f :- (=> SourceRow SourceRow),
                          hf :- (forall [r :- SourceRow] (= (source-id (f r)) (source-id r))),
                          hz :- (forall [t :- SourceRow] (=> (= (:handles t) 0) (= (:handles (f t)) 0)))]
  (=> (= (host-roots-revoked w) true) (= (host-roots-revoked (source-upd w x f)) true))
  (intro h) (exact (host-roots-revoked-intro _ (well-formed-source-upd w x f hf (host-roots-revoked-well-formed w h)) (host-roots-revoked-rest-source-upd w x f hz (host-roots-revoked-rest-of w h)))))
(a/theorem host-roots-revoked-comp-upd-open [w :- World, x :- Nat, f :- (=> CompRow CompRow),
                             hid :- (forall [c :- CompRow] (= (comp-id (f c)) (comp-id c))),
                             hp :- (forall [c :- CompRow] (= (:pending (f c)) (:pending c)))]
  (=> (= (world-released w) false) (= (host-roots-revoked w) true) (= (host-roots-revoked (comp-upd w x f)) true))
  (intros hr0 h) (exact (host-roots-revoked-intro _ (well-formed-comp-upd w x f hid hp (host-roots-revoked-well-formed w h)) (host-roots-revoked-rest-open (comp-upd w x f) (root-open w hr0) (Eq.trans (rfl) (host-roots-revoked-rest-k0 w (host-roots-revoked-rest-of w h)))))))
(a/theorem host-roots-revoked-task-upd-open [w :- World, x :- Nat, f :- (=> TaskRow TaskRow),
                             hf :- (forall [r :- TaskRow] (= (task-id (f r)) (task-id r)))]
  (=> (= (world-released w) false) (= (host-roots-revoked w) true) (= (host-roots-revoked (task-upd w x f)) true))
  (intros hr0 h) (exact (host-roots-revoked-intro _ (well-formed-task-upd w x f hf (host-roots-revoked-well-formed w h)) (host-roots-revoked-rest-open (task-upd w x f) (root-open w hr0) (Eq.trans (rfl) (host-roots-revoked-rest-k0 w (host-roots-revoked-rest-of w h)))))))
(a/theorem host-roots-revoked-source-upd-open [w :- World, x :- Nat, f :- (=> SourceRow SourceRow),
                               hf :- (forall [r :- SourceRow] (= (source-id (f r)) (source-id r)))]
  (=> (= (world-released w) false) (= (host-roots-revoked w) true) (= (host-roots-revoked (source-upd w x f)) true))
  (intros hr0 h) (exact (host-roots-revoked-intro _ (well-formed-source-upd w x f hf (host-roots-revoked-well-formed w h)) (host-roots-revoked-rest-open (source-upd w x f) (root-open w hr0) (Eq.trans (rfl) (host-roots-revoked-rest-k0 w (host-roots-revoked-rest-of w h)))))))
;; creations (handles 1): only while not released
(a/theorem host-roots-revoked-comp-ins-fresh [w :- World, r :- CompRow]
  (=> (= (world-released w) false) (= (comp-id r) (:next-id w)) (= (:pending r) (marked-in (:id r) (:edges w)))
      (= (host-roots-revoked w) true) (= (host-roots-revoked (bump (comp-ins w r))) true))
  (intros hr0 hr hp h) (exact (host-roots-revoked-intro _ (well-formed-comp-ins-fresh w r hr hp (host-roots-revoked-well-formed w h)) (host-roots-revoked-rest-open (bump (comp-ins w r)) (root-open w hr0) (Eq.trans (rfl) (host-roots-revoked-rest-k0 w (host-roots-revoked-rest-of w h)))))))
(a/theorem host-roots-revoked-task-ins-fresh [w :- World, r :- TaskRow]
  (=> (= (world-released w) false) (= (task-id r) (:next-id w)) (= (host-roots-revoked w) true) (= (host-roots-revoked (bump (task-ins w r))) true))
  (intros hr0 hr h) (exact (host-roots-revoked-intro _ (well-formed-task-ins-fresh w r hr (host-roots-revoked-well-formed w h)) (host-roots-revoked-rest-open (bump (task-ins w r)) (root-open w hr0) (Eq.trans (rfl) (host-roots-revoked-rest-k0 w (host-roots-revoked-rest-of w h)))))))
(a/theorem host-roots-revoked-source-ins-fresh [w :- World, r :- SourceRow]
  (=> (= (world-released w) false) (= (source-id r) (:next-id w)) (= (host-roots-revoked w) true) (= (host-roots-revoked (bump (source-ins w r))) true))
  (intros hr0 hr h) (exact (host-roots-revoked-intro _ (well-formed-source-ins-fresh w r hr (host-roots-revoked-well-formed w h)) (host-roots-revoked-rest-open (bump (source-ins w r)) (root-open w hr0) (Eq.trans (rfl) (host-roots-revoked-rest-k0 w (host-roots-revoked-rest-of w h)))))))
(swap! (:renames GK) assoc
       'well-formed-comp-upd 'host-roots-revoked-comp-upd 'well-formed-task-upd 'host-roots-revoked-task-upd 'well-formed-source-upd 'host-roots-revoked-source-upd
       'well-formed-comp-ins-fresh 'host-roots-revoked-comp-ins-fresh 'well-formed-task-ins-fresh 'host-roots-revoked-task-ins-fresh 'well-formed-source-ins-fresh 'host-roots-revoked-source-ins-fresh)

;; row functions that keep the count only per case
(a/theorem task-cancel-result-hk [t :- TaskRow] (= (:handles (task-cancel-result t)) (:handles t))
  (cases hb (Nat.beq (:tag (:result t)) res-none)) (all_goals (simp only [task-cancel-result hb])))
(a/theorem source-consume-hk [s :- SourceRow] (= (:handles (source-consume s)) (:handles s))
  (cases ha (source-available s))
  (all_goals (simp only [source-consume ha]))
  (cases hk (Nat.beq (:kind s) sk-mailbox)) (all_goals (simp only [hk])))
(a/theorem await-edge-nh [w :- World, r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, d :- Nat]
  (=> (= (Nat.beq a 0) false) (= (not-host (await-edge w r a mode k d)) true))
  (intro ha)
  (cases hd (as-dep w r d))
  (all_goals (simp only [not-host host-cred await-edge hd ek-wait ek-dep ek-observe ha])))

;; The handle clause at a row edit that sets the count: a decrement, a zeroing and the two per-case
;; functions keep a zero count (the cell's last argument); handle-new's h1 takes the guard (`-open`).
(def ^:private gk-row-sites
  (let [upd '{comp [well-formed-comp-upd host-roots-revoked-comp-upd CompRow [hid hp]] task [well-formed-task-upd host-roots-revoked-task-upd TaskRow [hf]]
              source [well-formed-source-upd host-roots-revoked-source-upd SourceRow [hf]]}
        zero (fn [row pf] (list 'fn ['c :- row 'z :- '(= (:handles c) 0)] pf))]
    (into {} (for [[F pf] '{comp-dec-handles (sub1-zero (:handles c) z) task-dec-handles (sub1-zero (:handles c) z)
                            source-dec-handles (sub1-zero (:handles c) z)
                            comp-no-handles (Eq.refl 0) task-no-handles (Eq.refl 0) source-no-handles (Eq.refl 0)
                            task-cancel-result (Eq.trans (task-cancel-result-hk c) z)
                            source-consume (Eq.trans (source-consume-hk c) z)
                            comp-first-handle :open task-first-handle :open source-first-handle :open
                            source-handle-inc :open}
                   :let [[p cell row hs] (upd (symbol (first (str/split (name F) #"-"))))]]
               [[p F] (if (= pf :open)
                        (concat [(symbol (str cell "-open")) 'w 'x F] hs '[h0 h1])
                        (concat [cell 'w 'x F] hs [(zero row pf) 'h0]))]))))

(tree/part! GK
  :over '{well-formed-t20-pin         host-roots-revoked-t20-pin
          well-formed-t20-unpin       host-roots-revoked-t20-unpin
          well-formed-t21-release-world host-roots-revoked-t21-release-world
          well-formed-serve-or        host-roots-revoked-serve-or
          well-formed-await-wire      host-roots-revoked-await-wire
          well-formed-await-raw       host-roots-revoked-await-raw
          well-formed-t-inherit       host-roots-revoked-t-inherit}
  ;; ---- sites: the row edits that set a handle count; the creations (their cells take the guard first)
  :sites (merge gk-row-sites
                (tree/row-sites 'well-formed-comp-ins-fresh (constantly true) (fn [F] (list 'host-roots-revoked-comp-ins-fresh 'w F 'h2 'h0 'h1 'h3)))
                (tree/row-sites 'well-formed-task-ins-fresh (constantly true) (fn [F] (list 'host-roots-revoked-task-ins-fresh 'w F 'h1 'h0 'h2)))
                (tree/row-sites 'well-formed-source-ins-fresh (constantly true) (fn [F] (list 'host-roots-revoked-source-ins-fresh 'w F 'h1 'h0 'h2))))
  ;; ---- facts from the path: a creation, handle-new's h1 and pin run only while not released
  ;; (transition's guards); a new edge is no host root, or the world is not released
  :ctx '{well-formed-comp-ins-fresh             [(= (world-released w) false)]
         well-formed-task-ins-fresh             [(= (world-released w) false)]
         well-formed-source-ins-fresh           [(= (world-released w) false)]
         [well-formed-comp-upd comp-first-handle]         [(= (world-released w) false)]
         [well-formed-task-upd task-first-handle]         [(= (world-released w) false)]
         [well-formed-source-upd source-first-handle]     [(= (world-released w) false)]
         [well-formed-source-upd source-handle-inc]       [(= (world-released w) false)]   ; §4.3: an alias's allowance
         well-formed-t20-pin                    [(= (world-released w) false)]
         well-formed-insert-edge-fresh   [(= (host-free w e) true)]
         well-formed-insert-edge-checked        [(= (host-free w e) true)]}
  :own '{well-formed-await-step     [ha0 (= (Nat.beq a 0) false)]     ; the fresh activation's id
         well-formed-t8-observe-any-kind        [hr0 (= (world-released w) false)]
         well-formed-host-await-raw [hr0 (= (world-released w) false)]
         well-formed-stream-rows    [hr0 (= (world-released w) false)]     ; the second row is inserted after the first:
         well-formed-append-raw     [hr0 (= (world-released w) false)]     ; the guard is of the world before both
         ;; §4.3: a router's rows are made in a world after R's row (or a link's end): the guard of the item's world
         well-formed-router-rows    [hr0 (= (world-released w) false)]
         well-formed-t-router-sealed [hr0 (= (world-released w) false)]
         well-formed-sub-enqueue    [hr0 (= (world-released w) false)]
         well-formed-sub-sealed     [hr0 (= (world-released w) false)]
         well-formed-t-router-serve [hr0 (= (world-released w) false)]}
  :pass '{;; edges that are no host root: track, reactivation (dep edges), await (a dep edge, or a wait
          ;; edge whose creditor is the fresh activation), take (a wait edge, creditor the fresh activation)
          well-formed-track-raw  {[well-formed-insert-edge-fresh (track-edge r x s k)] [(host-free-nh w (track-edge r x s k) (Eq.refl true))]}
          well-formed-react-add  {[well-formed-insert-edge-checked (valid-edge w c v)] [(host-free-nh w (valid-edge w c v) (Eq.refl true))]}
          well-formed-await-step {[well-formed-insert-edge-checked (await-edge (:world acc) r a mode k d)] [(host-free-nh _ _ (await-edge-nh _ r a mode k d ha0))]}
          well-formed-take-park  {[well-formed-insert-edge-checked (take-edge r (:next-id w) x)] [(host-free-nh _ _ (take-edge-nh r w x (base-of w h)))]}
          ;; host roots: T8 and T22 add one, refused by transition once released (world-released, host-await-refused)
          well-formed-t8-observe-any-kind        {[well-formed-insert-edge-fresh (observe-edge w d cb)] [(host-free-open w _ hr0)]}
          well-formed-host-await-raw {[well-formed-insert-edge-checked (host-wait-edge d)] [(host-free-open w _ hr0)]}
          well-formed-stream-rows    {well-formed-source-ins-fresh [hr0]}
          well-formed-append-raw     {well-formed-source-ins-fresh [hr0]}
          ;; §4.3 routers; an alias is counted only on a world not released (alias-count's guard)
          well-formed-alias-count    {[well-formed-source-upd source-handle-inc] [(bool-or-false-right _ _ hi)]}
          well-formed-router-rows    {well-formed-router-stream-rows [(released-at w (router-ins (bump w) (router-new-row (:next-id w) scope)) (rfl) hr0)]
                                      well-formed-terminal-link [(released-at w (router-stream-rows (router-ins (bump w) (router-new-row (:next-id w) scope))) (rfl) hr0)]
                                      well-formed-spawn-rows [(released-at w (terminal-link (router-stream-rows (router-ins (bump w) (router-new-row (:next-id w) scope)))) (rfl) hr0)]}
          well-formed-t-router-sealed {well-formed-terminal-link [(released-at w (router-ins (bump w) (RouterRow.mk x rs-failed 0 (List.nil Nat) (List.nil Nat) (+ x 1) 0 0 0 0 1)) (rfl) hr0)]}
          well-formed-sub-enqueue    {well-formed-append-raw [(released-at w (reply-rows w) (rfl) hr0)]}
          well-formed-t-router-serve {well-formed-router-stream-rows [(released-at w (router-upd w x (router-served-row s true)) (rfl) hr0)]}
          well-formed-sub-sealed     {well-formed-reply-rows [(sealed-link-unreleased w v (base-of w h) hr0)]}
          ;; transition: the guards give the facts
          well-formed-transition-create-source     {well-formed-t1-create-source [(body-root w st hc)]}
          well-formed-transition-create-source-top {well-formed-t1-create-source-top [hc]}
          well-formed-transition-observe           {well-formed-t8-observe [hc]}
          well-formed-transition-pin               {well-formed-t20-pin [hc]}
          well-formed-transition-create-comp       {well-formed-t3-create [(cc-root w st hc)]}
          well-formed-transition-create-comp-top   {well-formed-t3-create-top [hc]}
          well-formed-transition-spawn             {well-formed-t4-spawn [(body-root w st hc)]}
          well-formed-transition-spawn-top         {well-formed-t4-spawn-top [hc]}
          well-formed-transition-host-await        {well-formed-t22-host-await [(host-await-root w _ hc)]}
          well-formed-transition-handle-new        {well-formed-t-handle-new-own [hc]}
          well-formed-transition-create-link       {well-formed-t-create-link [(cc-root w st hc)]}
          well-formed-transition-create-link-top   {well-formed-t-create-link-top [hc]}
          well-formed-transition-link-demand       {well-formed-t-link-demand [hc]}
          well-formed-transition-link-realize      {well-formed-t-link-realize [hc]}
          well-formed-transition-append            {well-formed-t-append [hc]}
          well-formed-transition-router-create     {well-formed-t-router-create [(body-root w st hc)]}
          well-formed-transition-router-create-top {well-formed-t-router-create-top [hc]}
          well-formed-transition-router-sealed     {well-formed-t-router-sealed [hc]}
          well-formed-transition-router-sub        {well-formed-t-router-sub [hc]}
          well-formed-transition-router-serve      {well-formed-t-router-serve [hc]}})

;; await: the member edges' creditor is the fresh activation, whose id is not 0
(tree/restate! GK '[well-formed-await-step well-formed-await-pre well-formed-await-post])
(a/theorem host-roots-revoked-await-wire [r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, ds :- (List Nat)]
  (=> (= (Nat.beq a 0) false)
      (forall [acc :- AwAcc] (=> (= (host-roots-revoked (:world acc)) true) (= (host-roots-revoked (:world (await-wire r a mode k acc ds))) true))))
  (intro ha0)
  (induction ds)
  (case' [cons d t ih])
  (case' [nil])
  (intros acc h) (simp only [await-wire]) (exact h)
  (intros acc h) (simp only [await-wire]) (exact (ih _ (host-roots-revoked-await-step r a mode k acc d ha0 h))))
(a/theorem host-roots-revoked-await-raw [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
  (=> (= (host-roots-revoked w) true) (= (host-roots-revoked (await-raw w r ds mode k mine)) true))
  (intro h)
  (have h1 (= (host-roots-revoked (:world (await-acc w r ds mode k mine))) true))
  (exact (host-roots-revoked-await-wire r (:next-id w) mode k (nat-distinct ds) (next-pos w (host-roots-revoked-well-formed w h))
           (AwAcc.mk (await-pre w r ds mode k mine) (List.nil DE) true) (host-roots-revoked-await-pre w r ds mode k mine h)))
  (exact (host-roots-revoked-await-post (:next-id w) (:id r) ds (await-acc w r ds mode k mine) h1)))

;; pin and unpin
(a/theorem gk0-set-pins-cons [w :- World, x :- Nat] (=> (= (world-released w) false) (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (set-pins w (List.cons Nat x (:pins w)))) true))
  (intros hr h) (simp only [world-released] at hr)
  (have hr2 (= (:released (set-pins w (List.cons Nat x (:pins w)))) false)) (exact hr)
  (simp only [host-roots-revoked-pending-rest hr2 Bool.not_false Bool.true_or]))
(a/theorem nat-del1-empty [x :- Nat, xs :- (List Nat)] (=> (= (nats-empty xs) true) (= (nats-empty (nat-del1 x xs)) true))
  (intro h) (cases xs) (case [nil] (simp only [nat-del1 nats-empty])) (case [cons y t] (simp [nats-empty] at h)))
(a/theorem gk0-set-pins-del [w :- World, x :- Nat] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (set-pins w (nat-del1 x (:pins w)))) true))
  (intro h)
  (change (= (Bool.or (Bool.not (:released w))
               (Bool.and (Nat.beq (:pending-act w) 0)
                 (Bool.and (nats-empty (nat-del1 x (:pins w))) (tbl-all not-host (:edges w))))) true))
  (cases hr (:released w))
  (case [false] (simp only [Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [host-roots-revoked-pending-rest hr Bool.not_true Bool.false_or Bool.and_eq_true] at h)
    (have pins := (nat-del1-empty x (:pins w) (And.left (And.right h))))
    (simp only [pins (And.left h) (And.right (And.right h))
                Bool.not_true Bool.false_or Bool.and_self])))

(a/theorem host-roots-revoked-set-pins-cons [w :- World, x :- Nat] (=> (= (world-released w) false) (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (set-pins w (List.cons Nat x (:pins w)))) true))
  (intros hr h) (apply host-roots-revoked-rest-mk) (exact (gk0-set-pins-cons w x hr (host-roots-revoked-rest-k0 w h))) (exact (Eq.trans (rfl) (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-set-pins-del [w :- World, x :- Nat] (=> (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (set-pins w (nat-del1 x (:pins w)))) true))
  (intro h) (apply host-roots-revoked-rest-mk) (exact (gk0-set-pins-del w x (host-roots-revoked-rest-k0 w h))) (exact (Eq.trans (rfl) (host-roots-revoked-rest-gh w h))))
(a/theorem host-roots-revoked-t20-pin [w :- World, x :- Nat]
  (=> (= (world-released w) false) (= (host-roots-revoked w) true) (= (host-roots-revoked (:world (t20-pin w x))) true))
  (intros hr0 h)
  (cases hg (pin-target w x))
  (simp only [t20-pin hg refuse]) (exact h)
  (simp only [t20-pin hg accept])
  (exact (host-roots-revoked-intro _ (well-formed-set-pins w (List.cons Nat x (:pins w)) (host-roots-revoked-well-formed w h)) (host-roots-revoked-set-pins-cons w x hr0 (host-roots-revoked-rest-of w h)))))
;; Item.inherit: only while not released, which the facts do not constrain (its handle zeroing keeps released)
(a/theorem inherit-zero-rel [w :- World] (= (:released (inherit-zero w)) (:released w))
  (simp only [inherit-zero])
  (exact (Eq.trans (nat-fold-frame Bool (fn [v :- World] (:released v)) router-zero-handles (fn [v :- World, y :- Nat] (Eq.refl (:released v))) _ _)
         (Eq.trans (nat-fold-frame Bool (fn [v :- World] (:released v)) source-zero-handles (fn [v :- World, y :- Nat] (Eq.refl (:released v))) _ _)
           (Eq.trans (nat-fold-frame Bool (fn [v :- World] (:released v)) task-zero-handles (fn [v :- World, y :- Nat] (Eq.refl (:released v))) _ _)
             (nat-fold-frame Bool (fn [v :- World] (:released v)) comp-zero-handles (fn [v :- World, y :- Nat] (Eq.refl (:released v))) _ _))))))
(tree/restate! GU '[well-formed-inherit-owed])
;; a fork's owed router obligations (`inherit-owed`) keep a world unreleased
(a/theorem inherit-owed-unreleased [w :- World, z :- Nat]
  (=> (= (well-formed w) true) (= (:released w) false) (= (:released (inherit-owed w z)) false))
  (intros hw hr)
  (have u (= (unreleased (inherit-owed w z)) true))
  (exact (unreleased-inherit-owed w z (unreleased-intro w hw (Eq.trans (congrArg Bool.not hr) (Eq.refl true)))))
  (have r := (unreleased-rest-of _ u))
  (cases hx (:released (inherit-owed w z)))
  (case [false] (rfl))
  (case [true] (simp [unreleased-rest hx] at r)))
(a/theorem host-roots-revoked-t-inherit [w :- World, z :- Nat]
  (=> (= (host-roots-revoked w) true) (= (host-roots-revoked (:world (t-inherit w z))) true))
  (intro h)
  (cases hr (:released w))
  (case [false]
    (simp only [t-inherit hr accept])
    (have wf := (well-formed-inherit-raw w z (host-roots-revoked-well-formed w h)))
    (have e (= (:released (inherit-owed (inherit-raw w z) z)) false))
    (exact (inherit-owed-unreleased _ z wf (Eq.trans (inherit-zero-rel w) hr)))
    (have p (= (host-roots-revoked-pending-rest (inherit-owed (inherit-raw w z) z)) true))
    (simp only [host-roots-revoked-pending-rest e Bool.not_false Bool.true_or])
    (exact (host-roots-revoked-intro _ (well-formed-inherit-owed _ z wf)
             (host-roots-revoked-rest-open _ e p))))
  (case [true] (simp only [t-inherit hr refuse]) (exact h)))
(a/theorem host-roots-revoked-t20-unpin [w :- World, x :- Nat]
  (=> (= (host-roots-revoked w) true) (= (host-roots-revoked (:world (t20-unpin w x))) true))
  (intro h)
  (cases hm (nat-mem x (:pins w)))
  (simp only [t20-unpin hm refuse]) (exact h)
  (simp only [t20-unpin hm accept])
  (exact (host-roots-revoked-intro _ (well-formed-set-pins w (nat-del1 x (:pins w)) (host-roots-revoked-well-formed w h)) (host-roots-revoked-set-pins-del w x (host-roots-revoked-rest-of w h)))))
;; T21 revokes the roots: no pin, no host-creditor edge, no pending activation
(a/theorem host-roots-revoked-pending-rest-revoke [w :- World] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (revoke-roots w)) true))
  (intro h)
  (have e1 (= (:edges (revoke-roots w)) (tbl-filter not-host (:edges w)))) (rfl)
  (have e3 (= (:released (revoke-roots w)) true)) (rfl)
  (have e4 (= (:pins (revoke-roots w)) (List.nil Nat))) (rfl)
  (have e5 (= (:pending-act (revoke-roots w)) 0)) (rfl)
  (simp only [host-roots-revoked-pending-rest e1 e3 e4 e5 tbl-all (tbl-all-filter-self EdgeRow not-host (:edges w))
              nats-empty Nat.beq_refl Bool.not_true Bool.false_or Bool.and_self]))
(a/theorem fold-h0-c [ys :- (List Nat)]
  (forall [w :- World] (=> (= (tbl-all (h0-or-c ys) (:comps w)) true) (= (tbl-all h0-c (:comps (nat-fold comp-zero-handles w ys))) true)))
  (induction ys)
  (case [nil]
    (intros w h) (simp only [nat-fold])
    (apply (tbl-all-mono CompRow (h0-or-c (List.nil Nat)) h0-c _ (:comps w) h))
    (intros r q) (simp only [h0-or-c nat-mem Bool.or_false] at q) (exact q))
  (case [cons y t ih]
    (intros w h) (simp only [nat-fold]) (apply (ih (comp-zero-handles w y)))
    (have hin (forall [r :- CompRow] (=> (= (h0-or-c (List.cons Nat y t) r) true) (= (Nat.beq (comp-id r) y) true) (= (h0-or-c t (comp-no-handles r)) true))))
    (intros r h1 h2) (simp only [h0-or-c h0-c comp-no-handles Nat.beq_refl Bool.true_or])
    (have hout (forall [r :- CompRow] (=> (= (h0-or-c (List.cons Nat y t) r) true) (= (Nat.beq (comp-id r) y) false) (= (h0-or-c t r) true))))
    (intros r h1 h2) (simp only [h0-or-c nat-mem (beq-symm-false _ _ h2)] at h1) (simp only [h0-or-c]) (exact h1)
    (exact (tbl-all-upd CompRow comp-id y comp-no-handles _ _ hin hout (:comps w) h))))
(a/theorem fold-h0-t [ys :- (List Nat)]
  (forall [w :- World] (=> (= (tbl-all (h0-or-t ys) (:tasks w)) true) (= (tbl-all h0-t (:tasks (nat-fold task-zero-handles w ys))) true)))
  (induction ys)
  (case [nil]
    (intros w h) (simp only [nat-fold])
    (apply (tbl-all-mono TaskRow (h0-or-t (List.nil Nat)) h0-t _ (:tasks w) h))
    (intros r q) (simp only [h0-or-t nat-mem Bool.or_false] at q) (exact q))
  (case [cons y t ih]
    (intros w h) (simp only [nat-fold]) (apply (ih (task-zero-handles w y)))
    (have hin (forall [r :- TaskRow] (=> (= (h0-or-t (List.cons Nat y t) r) true) (= (Nat.beq (task-id r) y) true) (= (h0-or-t t (task-no-handles r)) true))))
    (intros r h1 h2) (simp only [h0-or-t h0-t task-no-handles Nat.beq_refl Bool.true_or])
    (have hout (forall [r :- TaskRow] (=> (= (h0-or-t (List.cons Nat y t) r) true) (= (Nat.beq (task-id r) y) false) (= (h0-or-t t r) true))))
    (intros r h1 h2) (simp only [h0-or-t nat-mem (beq-symm-false _ _ h2)] at h1) (simp only [h0-or-t]) (exact h1)
    (exact (tbl-all-upd TaskRow task-id y task-no-handles _ _ hin hout (:tasks w) h))))
(a/theorem fold-h0-s [ys :- (List Nat)]
  (forall [w :- World] (=> (= (tbl-all (h0-or-s ys) (:sources w)) true) (= (tbl-all h0-s (:sources (nat-fold source-zero-handles w ys))) true)))
  (induction ys)
  (case [nil]
    (intros w h) (simp only [nat-fold])
    (apply (tbl-all-mono SourceRow (h0-or-s (List.nil Nat)) h0-s _ (:sources w) h))
    (intros r q) (simp only [h0-or-s nat-mem Bool.or_false] at q) (exact q))
  (case [cons y t ih]
    (intros w h) (simp only [nat-fold]) (apply (ih (source-zero-handles w y)))
    (have hin (forall [r :- SourceRow] (=> (= (h0-or-s (List.cons Nat y t) r) true) (= (Nat.beq (source-id r) y) true) (= (h0-or-s t (source-no-handles r)) true))))
    (intros r h1 h2) (simp only [h0-or-s h0-s source-no-handles Nat.beq_refl Bool.true_or])
    (have hout (forall [r :- SourceRow] (=> (= (h0-or-s (List.cons Nat y t) r) true) (= (Nat.beq (source-id r) y) false) (= (h0-or-s t r) true))))
    (intros r h1 h2) (simp only [h0-or-s nat-mem (beq-symm-false _ _ h2)] at h1) (simp only [h0-or-s]) (exact h1)
    (exact (tbl-all-upd SourceRow source-id y source-no-handles _ _ hin hout (:sources w) h))))

;; the folds are frames for the other tables (`ff-<field>-<fold>`)
(doseq [[fld ty] '[[comps (List CompRow)] [tasks (List TaskRow)] [sources (List SourceRow)] [released Bool] [base Nat] [routers (List RouterRow)]]
        fo '[comp-zero-handles task-zero-handles source-zero-handles pub-zero-handles router-zero-handles]
        :when (not (#{'[comps comp-zero-handles] '[tasks task-zero-handles] '[sources source-zero-handles] '[routers router-zero-handles]} [fld fo]))]
  (let [k (keyword (name fld))]
    (eval `(a/theorem ~(symbol (str "ff-" fld "-" fo)) [~'w :- ~'World, ~'ys :- (~'List ~'Nat)]
             (~'= (~k (~'nat-fold ~fo ~'w ~'ys)) (~k ~'w))
             (~'exact (~'nat-fold-frame ~ty (~'fn [~'v :- ~'World] (~k ~'v)) ~fo (~'fn [~'v :- ~'World, ~'y :- ~'Nat] (~'Eq.refl (~k ~'v))) ~'ys ~'w))))))

(a/theorem zero-handles-hz [w :- World] (=> (= (:base w) 0) (= (hz-all (zero-handles w)) true))
  (intro hb)
  (have c0 (= (tbl-all (h0-or-c (tbl-ids comp-id (:comps w))) (:comps w)) true))
  (apply all-of-mem) (intros c hm) (simp only [h0-or-c (mem-ids-has CompRow comp-id c (:comps w) hm) Bool.or_true])
  (have t0 (= (tbl-all (h0-or-t (tbl-ids task-id (:tasks w))) (:tasks w)) true))
  (apply all-of-mem) (intros c hm) (simp only [h0-or-t (mem-ids-has TaskRow task-id c (:tasks w) hm) Bool.or_true])
  (have s0 (= (tbl-all (h0-or-s (tbl-ids source-id (:sources w))) (:sources w)) true))
  (apply all-of-mem) (intros c hm) (simp only [h0-or-s (mem-ids-has SourceRow source-id c (:sources w) hm) Bool.or_true])
  (have c1 := (fold-h0-c (tbl-ids comp-id (:comps w)) w c0))
  (have t1 (= (tbl-all (h0-or-t (tbl-ids task-id (:tasks w))) (:tasks (nat-fold comp-zero-handles w (tbl-ids comp-id (:comps w))))) true))
  (rw [ff-tasks-comp-zero-handles]) (exact t0)
  (have t2 := (fold-h0-t (tbl-ids task-id (:tasks w)) _ t1))
  (have s1 (= (tbl-all (h0-or-s (tbl-ids source-id (:sources w))) (:sources (nat-fold task-zero-handles (nat-fold comp-zero-handles w (tbl-ids comp-id (:comps w))) (tbl-ids task-id (:tasks w))))) true))
  (rw [ff-sources-task-zero-handles ff-sources-comp-zero-handles]) (exact s0)
  (have s2 := (fold-h0-s (tbl-ids source-id (:sources w)) _ s1))
  (simp only [zero-handles hz-all ff-comps-router-zero-handles ff-tasks-router-zero-handles ff-sources-router-zero-handles ff-base-router-zero-handles
              ff-comps-pub-zero-handles ff-comps-source-zero-handles ff-comps-task-zero-handles
              ff-tasks-pub-zero-handles ff-tasks-source-zero-handles ff-sources-pub-zero-handles c1 t2 s2
              ff-base-pub-zero-handles ff-base-source-zero-handles ff-base-task-zero-handles ff-base-comp-zero-handles hb Nat.beq_refl Bool.and_self]))

(a/theorem zero-handles-rel [w :- World] (= (:released (zero-handles w)) (:released w))
  (simp only [zero-handles ff-released-router-zero-handles ff-released-pub-zero-handles ff-released-source-zero-handles ff-released-task-zero-handles ff-released-comp-zero-handles]))

(a/theorem gk0-zero-handles [w :- World] (=> (= (host-roots-revoked-pending-rest w) true) (= (host-roots-revoked-pending-rest (zero-handles w)) true))
  (intro h)
  (have hp (forall [v :- World, y :- Nat] (=> (= (host-roots-revoked-pending-rest v) true) (= (host-roots-revoked-pending-rest (pub-zero-handles v y)) true))))
  (intros v y q) (exact (host-roots-revoked-pending-rest-pub-upd v y pub-no-handles q))
  (have hs (forall [v :- World, y :- Nat] (=> (= (host-roots-revoked-pending-rest v) true) (= (host-roots-revoked-pending-rest (source-zero-handles v y)) true))))
  (intros v y q) (exact (Eq.trans (rfl) q))
  (have ht (forall [v :- World, y :- Nat] (=> (= (host-roots-revoked-pending-rest v) true) (= (host-roots-revoked-pending-rest (task-zero-handles v y)) true))))
  (intros v y q) (exact (Eq.trans (rfl) q))
  (have hc (forall [v :- World, y :- Nat] (=> (= (host-roots-revoked-pending-rest v) true) (= (host-roots-revoked-pending-rest (comp-zero-handles v y)) true))))
  (intros v y q) (exact (Eq.trans (rfl) q))
  (have hx (forall [v :- World, y :- Nat] (=> (= (host-roots-revoked-pending-rest v) true) (= (host-roots-revoked-pending-rest (router-zero-handles v y)) true))))
  (intros v y q) (exact (Eq.trans (rfl) q))
  (simp only [zero-handles])
  (exact (nat-fold-pres host-roots-revoked-pending-rest router-zero-handles hx _ _
          (nat-fold-pres host-roots-revoked-pending-rest pub-zero-handles hp _ _ (nat-fold-pres host-roots-revoked-pending-rest source-zero-handles hs _ _
           (nat-fold-pres host-roots-revoked-pending-rest task-zero-handles ht _ _ (nat-fold-pres host-roots-revoked-pending-rest comp-zero-handles hc _ _ h)))))))

(a/theorem host-roots-revoked-zero-revoke [w :- World] (=> (= (host-roots-revoked w) true) (= (host-roots-revoked (zero-handles (revoke-roots w))) true))
  (intro h)
  (have k0 := (gk0-zero-handles _ (host-roots-revoked-pending-rest-revoke w (host-roots-revoked-rest-k0 w (host-roots-revoked-rest-of w h)))))
  (have hr (= (:released (zero-handles (revoke-roots w))) true)) (exact (Eq.trans (zero-handles-rel _) (rfl)))
  (have g (= (host-roots-revoked-handles-rest (zero-handles (revoke-roots w))) true))
  (simp only [host-roots-revoked-handles-rest hr (zero-handles-hz (revoke-roots w) (rfl)) Bool.or_true])
  (exact (host-roots-revoked-intro _ (well-formed-zero-handles _ (well-formed-revoke-roots w (host-roots-revoked-well-formed w h))) (host-roots-revoked-rest-mk _ k0 g))))

;; T21 (`t21-release-world`): revoke, zero the handles, then the wind-down (`wind-start`'s resource cancels,
;; `wind-close`'s closes, the cancel cascade)
(tree/restate! GK '[well-formed-run-cascade well-formed-wind-close well-formed-done-res-cancel well-formed-nat-fold well-formed-set-winding well-formed-oblig-sweep])
(a/theorem host-roots-revoked-t21-release-world [w :- World]
  (=> (= (host-roots-revoked w) true) (= (host-roots-revoked (:world (t21-release-world w))) true))
  (intro h)
  (cases hr (:released w))
  (simp only [t21-release-world hr accept release-world-raw])
  (exact (host-roots-revoked-set-winding _ false (host-roots-revoked-oblig-sweep _ (host-roots-revoked-run-cascade _ _ (host-roots-revoked-wind-close w _
           (host-roots-revoked-nat-fold done-res-cancel host-roots-revoked-done-res-cancel (tbl-ids run-id (:runs w)) _
             (host-roots-revoked-zero-revoke _ (host-roots-revoked-set-winding w true h))))))))
  (simp only [t21-release-world hr refuse]) (exact h))

;; serve-or's `keep` row edit keeps a zero count (its callers: enqueue, permit)
(tree/restate! GK '[well-formed-fire-edge])
(a/theorem host-roots-revoked-serve-or [w :- World, x :- Nat, res :- RunResult, keep :- (=> SourceRow SourceRow),
                        hk :- (forall [s :- SourceRow] (= (source-id (keep s)) (source-id s))),
                        hz :- (forall [t :- SourceRow] (=> (= (:handles t) 0) (= (:handles (keep t)) 0)))]
  (=> (= (host-roots-revoked w) true) (= (host-roots-revoked (serve-or w x res keep)) true))
  (intro h)
  (cases hz0 (Nat.beq (oldest-waiter w x) 0))
  (simp only [serve-or hz0]) (exact (host-roots-revoked-fire-edge res w _ h))
  (simp only [serve-or hz0]) (exact (host-roots-revoked-source-upd w x keep hk hz h)))

(tree/restate! GK '[well-formed-raw well-formed-normalize])

(a/theorem host-roots-revoked-rule-r-round [w :- World]
  (=> (= (host-roots-revoked w) true) (= (filter-safe (normalize w)) true) (= (host-roots-revoked (rule-r-round w)) true))
  (intros h hf)
  (simp only [rule-r-round])
  (rw [rule-r-filter-eq])
  (exact (host-roots-revoked-filter-world _ (keep-fn (normalize w)) (host-roots-revoked-normalize w h) hf)))

(a/theorem host-roots-revoked-rule-r-loop [fuel :- (List Nat)]
  (forall [w0 :- World] (=> (= (host-roots-revoked w0) true) (= (rounds-safe-loop fuel w0) true) (= (host-roots-revoked (rule-r-loop fuel (rule-r-round w0))) true)))
  (induction fuel)
  (case [nil] (intros w0 h hs) (simp only [rounds-safe-loop] at hs) (simp only [rule-r-loop]) (exact (host-roots-revoked-rule-r-round w0 h hs)))
  (case [cons x f ih]
    (intros w0 h hs)
    (simp only [rounds-safe-loop Bool.and_eq_true] at hs)
    (have h1 := (host-roots-revoked-rule-r-round w0 h (And.left hs)))
    (cases ho (no-orphans (rule-r-round w0)))
    (case [false] (simp only [ho] at hs) (simp only [rule-r-loop ho]) (exact (ih (rule-r-round w0) h1 (And.right hs))))
    (case [true] (simp only [rule-r-loop ho]) (exact h1))))

(a/theorem host-roots-revoked-rule-r [w :- World]
  (=> (= (host-roots-revoked w) true) (= (rule-r-safe w) true) (= (host-roots-revoked (rule-r w)) true))
  (intros h hs) (simp only [rule-r-safe] at hs) (simp only [rule-r]) (exact (host-roots-revoked-rule-r-loop (rule-r-fuel w) w h hs)))

(a/theorem step-host-roots-revoked [w :- World, it :- Item]
  (=> (= (host-roots-revoked w) true) (= (rule-r-safe (:world (raw w it))) true) (= (host-roots-revoked (:world (world-step w it))) true))
  (intros h hs)
  (cases ha (:accepted (raw w it)))
  (case [false] (have e1 := (step-refuse w it ha)) (simp only [e1 refuse]) (exact h))
  (case [true] (have e2 := (step-accepted w it ha)) (rw [e2]) (exact (host-roots-revoked-rule-r (:world (raw w it)) (host-roots-revoked-raw w it h) hs))))

;; Theorem (K): no pending activation, no publication, and once released no pin and no host-creditor
;; edge, through every step from a chain-start world; the empty world has it
(a/theorem step-k [w :- World, it :- Item]
  (=> (= (chain-start w) true) (= (host-roots-revoked-rest w) true) (= (host-roots-revoked-rest (:world (world-step w it))) true))
  (intros h hk)
  (exact (host-roots-revoked-rest-of _ (step-host-roots-revoked w it (host-roots-revoked-intro w (acts-parked-well-formed w (And.left (chain-start-parts w h))) hk) (step-rule-r-safe w it h)))))
(a/theorem k-empty [] (= (host-roots-revoked-rest empty-world) true) (rfl))

(a/theorem savepoints-revoked-well-formed [w :- World] (=> (= (savepoints-revoked w) true) (= (well-formed w) true))
  (intro h) (simp only [savepoints-revoked Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem savepoints-revoked-rest-of [w :- World] (=> (= (savepoints-revoked w) true) (= (savepoints-revoked-rest w) true))
  (intro h) (simp only [savepoints-revoked Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem savepoints-revoked-intro [w :- World] (=> (= (well-formed w) true) (= (savepoints-revoked-rest w) true) (= (savepoints-revoked w) true))
  (intros h1 h2) (simp only [savepoints-revoked h1 h2 Bool.and_self]))
(a/theorem savepoints-revoked-parts [w :- World]
  (=> (= (savepoints-revoked w) true)
      (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (savepoints-revoked-well-formed w h))))

;; ---- cells: a resource update that leaves the row unheld (cancel, fire), a delete, Rule R's filter
(a/theorem savepoints-revoked-rest-res [w :- World, w2 :- World]
  (=> (= (:released w2) (:released w)) (=> (= (tbl-all res-unheld (:res w)) true) (= (tbl-all res-unheld (:res w2)) true))
      (= (savepoints-revoked-rest w) true) (= (savepoints-revoked-rest w2) true))
  (intros e hu h)
  (cases hr (:released w))
  (case [false] (simp only [savepoints-revoked-rest e hr Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [savepoints-revoked-rest hr Bool.not_true Bool.false_or] at h)
    (simp only [savepoints-revoked-rest e hr (hu h) Bool.not_true Bool.false_or])))
(a/theorem savepoints-revoked-resource-upd-unheld [w :- World, x :- Nat, f :- (=> ResRow ResRow),
                                                   hf :- (forall [z :- ResRow] (= (resource-id (f z)) (resource-id z))),
                                                   hn :- (forall [z :- ResRow] (= (res-held (f z)) false))]
  (=> (= (savepoints-revoked w) true) (= (savepoints-revoked (resource-upd w x f)) true))
  (intro h)
  (exact (savepoints-revoked-intro _ (well-formed-resource-upd w x f hf (savepoints-revoked-well-formed w h))
           (savepoints-revoked-rest-res w (resource-upd w x f) (rfl)
             (fn [q :- (= (tbl-all res-unheld (:res w)) true)]
               (tbl-all-upd ResRow resource-id x f res-unheld res-unheld
                 (fn [z :- ResRow, h1 :- (= (res-unheld z) true), h2 :- (= (Nat.beq (resource-id z) x) true)]
                   (Eq.trans (congrArg Bool.not (hn z)) (Eq.refl true)))
                 (fn [z :- ResRow, h1 :- (= (res-unheld z) true), h2 :- (= (Nat.beq (resource-id z) x) false)] h1)
                 (:res w) q))
             (savepoints-revoked-rest-of w h)))))
(a/theorem savepoints-revoked-rest-resource-del [w :- World, x :- Nat]
  (=> (= (savepoints-revoked-rest w) true) (= (savepoints-revoked-rest (resource-del w x)) true))
  (intro h)
  (exact (savepoints-revoked-rest-res w (resource-del w x) (rfl)
           (fn [q :- (= (tbl-all res-unheld (:res w)) true)]
             (tbl-all-del ResRow resource-id x res-unheld res-unheld
               (fn [z :- ResRow, h1 :- (= (res-unheld z) true), h2 :- (= (Nat.beq (resource-id z) x) false)] h1) (:res w) q)) h)))
(a/theorem savepoints-revoked-rest-filter [w :- World, K :- (=> Nat Bool)]
  (=> (= (savepoints-revoked-rest w) true) (= (savepoints-revoked-rest (filter-world K w)) true))
  (intro h)
  (exact (savepoints-revoked-rest-res w (filter-world K w) (rfl)
           (fn [q :- (= (tbl-all res-unheld (:res w)) true)] (tbl-all-keep-same ResRow K resource-id res-unheld (:res w) q)) h)))

(def GKS (mk-bundle 'savepoints-revoked [] "savepoints-revoked-" {}))
(swap! (:renames GKS) assoc 'well-formed-parts 'savepoints-revoked-parts)
(defpart GKS :reads '[released res]
  :cells {'well-formed-resource-del '(savepoints-revoked-rest-resource-del w x R)
          'well-formed-filter-world '(savepoints-revoked-rest-filter w K R)})

;; ---- T17's arm: a savepoint only while not released (the guard `arm-allowed`)
(a/theorem gks-arm-guard [w :- World, r :- RunRow, kind :- Nat, fresh :- Nat]
  (=> (= (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (arm-allowed w r kind))) true)
      (= (Bool.or (Bool.not (:released w)) (Bool.not (Nat.beq kind rk-savepoint))) true))
  (intro h)
  (simp only [arm-allowed Bool.and_eq_true] at h)
  (have q := (And.right (And.right (And.right h))))
  (cases hk (Nat.beq kind rk-savepoint))
  (case [false] (simp only [Bool.not_false Bool.or_true]))
  (case [true]
    (cases hr (:released w))
    (case [false] (simp only [Bool.not_false Bool.true_or]))
    (case [true] (simp only [hk hr Bool.true_or Bool.true_and Bool.not_true] at q) (cases q))))
(a/theorem savepoints-revoked-arm-raw [w :- World, r :- RunRow, kind :- Nat]
  (=> (= (Bool.or (Bool.not (:released w)) (Bool.not (Nat.beq kind rk-savepoint))) true) (= (savepoints-revoked w) true)
      (= (savepoints-revoked (arm-raw w r kind)) true))
  (intros hg h)
  (have hs := (savepoints-revoked-well-formed w h))
  (apply (savepoints-revoked-intro _ (well-formed-arm-raw w r kind hs)))
  (have e1 (= (:released (arm-raw w r kind)) (:released w))) (rfl)
  (have e2 (= (:res (arm-raw w r kind)) (List.cons ResRow (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed) (:res w)))) (rfl)
  (cases hr (:released w))
  (case [false] (simp only [savepoints-revoked-rest e1 hr Bool.not_false Bool.true_or]))
  (case [true]
    (have h1 := (savepoints-revoked-rest-of w h))
    (simp only [savepoints-revoked-rest hr Bool.not_true Bool.false_or] at h1)
    (simp only [hr Bool.not_true Bool.false_or] at hg)
    (have ek (= (:kind (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed)) kind)) (rfl)
    (have u (= (res-unheld (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed)) true))
    (have hk := (bnot-true _ hg))
    (simp only [res-unheld res-held ek hk Bool.false_and Bool.not_false])
    (simp only [savepoints-revoked-rest e1 e2 hr tbl-all u h1 Bool.not_true Bool.false_or Bool.and_self])))
(tree/restate! GKS '[well-formed-take-park])
(a/theorem savepoints-revoked-arm-park [w :- World, r :- RunRow, kind :- Nat, k :- Nat]
  (=> (= (Bool.or (Bool.not (:released w)) (Bool.not (Nat.beq kind rk-savepoint))) true) (= (savepoints-revoked w) true)
      (= (savepoints-revoked (arm-park w r kind k)) true))
  (intros hg h)
  (simp only [arm-park])
  (exact (savepoints-revoked-take-park _ (run-arm (:next-id w) r) (:next-id w) k (savepoints-revoked-arm-raw w r kind hg h))))

(tree/part! GKS
  :sites '{[well-formed-resource-upd res-cancel-row]          (savepoints-revoked-resource-upd-unheld w x res-cancel-row hf cancel-row-unheld h0)
           [well-formed-resource-upd (res-set-phase rp-fired)] (savepoints-revoked-resource-upd-unheld w x (res-set-phase rp-fired) hf fired-row-unheld h0)}
  :over '{well-formed-t21-release-world savepoints-revoked-t21-release-world   ; T21: the wind-down cancels every run
          well-formed-arm-park          savepoints-revoked-arm-park}           ; T17: no savepoint once released
  :ctx '{well-formed-t21-release-world [(= (acts-parked w) true) (= (i1-runs w) true) (= (savepoint-owner-alive w) true)]
         well-formed-arm-park          [(= (Bool.or (Bool.not (:released w)) (Bool.not (Nat.beq kind rk-savepoint))) true)]}
  :own '{well-formed-raw                     [hga (= (acts-parked w) true) hi1 (= (i1-runs w) true) hsv (= (savepoint-owner-alive w) true)]
         well-formed-host-guarded-transition [hga (= (acts-parked w) true) hi1 (= (i1-runs w) true) hsv (= (savepoint-owner-alive w) true)]
         well-formed-transition              [hga (= (acts-parked w) true) hi1 (= (i1-runs w) true) hsv (= (savepoint-owner-alive w) true)]}
  :pass '{well-formed-t17-arm {well-formed-arm-park [(gks-arm-guard w r kind fresh hg)]}})

;; ---- T21: the wind-down leaves no armed savepoint (spindel.completion.savepoint-owner `t21-no-held-savepoint`);
;; its sweep arms none
(tree/restate! GKS '[well-formed-oblig-sweep well-formed-set-winding])
(a/theorem savepoints-revoked-t21-release-world [w :- World]
  (=> (= (acts-parked w) true) (= (i1-runs w) true) (= (savepoint-owner-alive w) true) (= (savepoints-revoked w) true)
      (= (savepoints-revoked (:world (t21-release-world w))) true))
  (intros hga hi hq h)
  (cases hr (:released w))
  (case [true] (simp only [t21-release-world hr refuse]) (exact h))
  (case [false]
    (simp only [t21-release-world hr accept release-world-raw])
    (have c (= (savepoints-revoked (run-cascade (wind-close w (wind-start (set-winding w true))) (cancel-jobs (tbl-ids run-id (:runs w))))) true))
    (apply (savepoints-revoked-intro _ (well-formed-run-cascade _ _ (well-formed-wind-close w _ (well-formed-wind-start _
             (well-formed-set-winding w true (savepoints-revoked-well-formed w h)))))))
    (simp only [savepoints-revoked-rest (t21-no-held-savepoint w hga hi hq) Bool.or_true])
    (exact (savepoints-revoked-set-winding _ false (savepoints-revoked-oblig-sweep _ c)))))

(tree/restate! GKS '[well-formed-raw well-formed-rule-r])
(a/theorem step-savepoints-revoked [w :- World, it :- Item]
  (=> (= (acts-parked w) true) (= (i1-runs w) true) (= (savepoint-owner-alive w) true) (= (savepoints-revoked w) true)
      (= (rule-r-safe (:world (raw w it))) true) (= (savepoints-revoked (:world (world-step w it))) true))
  (intros hga hi hq h hs)
  (cases ha (:accepted (raw w it)))
  (case [false] (have e1 := (step-refuse w it ha)) (simp only [e1 refuse]) (exact h))
  (case [true] (have e2 := (step-accepted w it ha)) (rw [e2])
    (exact (savepoints-revoked-rule-r (:world (raw w it)) (savepoints-revoked-raw w it hga hi hq h) hs))))
(a/theorem savepoints-revoked-empty [] (= (savepoints-revoked-rest empty-world) true) (rfl))

;; ===========================================================================
;; Part D. GK's router clause (`routers-revoked`): once released, no router is running and none holds an
;; allowance. Its own T21 proof goes through `routers-winding` (every count 0, every router stopped or its ID one
;; the sweep has yet to visit) from the zeroing to the sweep's end.
;; ===========================================================================

(a/theorem routers-revoked-well-formed [w :- World] (=> (= (routers-revoked w) true) (= (well-formed w) true))
  (intro h) (simp only [routers-revoked Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem routers-revoked-rest-of [w :- World] (=> (= (routers-revoked w) true) (= (routers-revoked-rest w) true))
  (intro h) (simp only [routers-revoked Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem routers-revoked-intro [w :- World] (=> (= (well-formed w) true) (= (routers-revoked-rest w) true) (= (routers-revoked w) true))
  (intros h1 h2) (simp only [routers-revoked h1 h2 Bool.and_self]))
(a/theorem routers-revoked-parts [w :- World]
  (=> (= (routers-revoked w) true) (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (routers-revoked-well-formed w h))))
(a/theorem routers-revoked-rest-mono [w :- World, w2 :- World]
  (=> (= (:released w2) (:released w)) (=> (= (tbl-all router-revoked (:routers w)) true) (= (tbl-all router-revoked (:routers w2)) true))
      (= (routers-revoked-rest w) true) (= (routers-revoked-rest w2) true))
  (intros e hu h)
  (cases hr (:released w))
  (case [false] (simp only [routers-revoked-rest e hr Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [routers-revoked-rest hr Bool.not_true Bool.false_or] at h)
    (simp only [routers-revoked-rest e hr (hu h) Bool.not_true Bool.false_or])))
(a/theorem routers-revoked-rest-open [w :- World] (=> (= (world-released w) false) (= (routers-revoked-rest w) true))
  (intro h) (simp only [world-released] at h) (simp only [routers-revoked-rest h Bool.not_false Bool.true_or]))

;; ---- cells: a row edit that keeps a revoked row revoked; a creation only while not released; Rule R's filter
(a/theorem routers-revoked-router-upd [w :- World, x :- Nat, f :- (=> RouterRow RouterRow),
                                       hk :- (forall [y :- RouterRow] (=> (= (router-revoked y) true) (= (router-revoked (f y)) true)))]
  (=> (= (routers-revoked w) true) (= (routers-revoked (router-upd w x f)) true))
  (intro h)
  (exact (routers-revoked-intro _ (well-formed-router-upd w x f (routers-revoked-well-formed w h))
           (routers-revoked-rest-mono w (router-upd w x f) (rfl)
             (fn [q :- (= (tbl-all router-revoked (:routers w)) true)] (all-upd-keep RouterRow router-id x f router-revoked hk (:routers w) q))
             (routers-revoked-rest-of w h)))))
(a/theorem routers-revoked-router-ins [w :- World, r :- RouterRow]
  (=> (= (world-released w) false) (= (routers-revoked w) true) (= (routers-revoked (router-ins w r)) true))
  (intros hr h)
  (exact (routers-revoked-intro _ (well-formed-router-ins w r (routers-revoked-well-formed w h))
           (routers-revoked-rest-open (router-ins w r) (released-at w (router-ins w r) (rfl) hr)))))
(a/theorem routers-revoked-rest-filter [w :- World, K :- (=> Nat Bool)]
  (=> (= (routers-revoked-rest w) true) (= (routers-revoked-rest (filter-world K w)) true))
  (intro h)
  (exact (routers-revoked-rest-mono w (filter-world K w) (rfl)
           (fn [q :- (= (tbl-all router-revoked (:routers w)) true)] (tbl-all-filter RouterRow router-revoked (router-kept (:base w)) (:routers w) q)) h)))

;; the row functions that set the state or the count
(a/theorem done-tag-stops [x :- RouterRow, res :- RunResult] (= (Nat.beq (done-tag x res) rs-running) false)
  (cases hs (Nat.beq (:staged x) 0))
  (case [false] (simp only [done-tag hs]) (exact hs))
  (case [true] (cases he (Nat.beq (:tag res) res-err)) (all_goals (simp only [done-tag hs he])) (all_goals (rfl))))
(a/theorem done-row-revoked [tag :- Nat, y :- RouterRow]
  (=> (= (Nat.beq tag rs-running) false) (= (router-revoked y) true) (= (router-revoked (router-done-row tag y)) true))
  (intros ht q)
  (simp only [router-revoked Bool.and_eq_true] at q)
  (simp only [router-revoked router-done-row ht (And.right q) Bool.not_false Bool.and_self]))
(a/theorem dec-row-revoked [y :- RouterRow] (=> (= (router-revoked y) true) (= (router-revoked (router-dec-handles y)) true))
  (intro q)
  (simp only [router-revoked Bool.and_eq_true] at q)
  (have e := (sub1-zero _ (beq0-eq _ (And.right q))))
  (simp only [router-revoked router-dec-handles e (And.left q) Nat.beq_refl Bool.and_self]))

(def GKR (mk-bundle 'routers-revoked [] "routers-revoked-"
           ;; a row edit's cell takes "a revoked row stays revoked"; by default the state and the count are copied
           {'well-formed-router-upd ['(fn [y :- RouterRow, q :- (= (router-revoked y) true)] q) 3]}))
(swap! (:renames GKR) assoc 'well-formed-parts 'routers-revoked-parts
       'well-formed-router-upd 'routers-revoked-router-upd 'well-formed-router-ins 'routers-revoked-router-ins)
(defpart GKR :reads '[released routers]
  :cells {'well-formed-filter-world '(routers-revoked-rest-filter w K R)})

;; ---- the obligation: the tails and replies keep the routers; R's row then takes the obligation's tag, which
;; is never `running` (its callers: :cancelled, or T12's `done-tag`)
(tree/restate! GKR '[well-formed-oblig-tails well-formed-oblig-replies])
(a/theorem routers-revoked-oblig-run [w :- World, x :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (Nat.beq tag rs-running) false) (= (routers-revoked w) true) (= (routers-revoked (oblig-run w x tag v)) true))
  (intros ht h)
  (simp only [oblig-run])
  (exact (routers-revoked-router-upd _ (:id x) (router-done-row tag)
           (fn [y :- RouterRow, q :- (= (router-revoked y) true)] (done-row-revoked tag y ht q))
           (routers-revoked-oblig-replies _ x (routers-revoked-oblig-tails _ v w x h)))))
;; T19 on a router: a count 0 stays 0
(a/theorem routers-revoked-drop-router-handle [w :- World, x :- Nat]
  (=> (= (routers-revoked w) true) (= (routers-revoked (:world (drop-router-handle w x))) true))
  (intro h)
  (cases hc (router-find w x)) (case' [some c]) (case' [none])
  (simp only [drop-router-handle hc refuse]) (exact h)
  (cases hn (Nat.blt 0 (:handles c)))
  (simp only [drop-router-handle hc hn refuse]) (exact h)
  (simp only [drop-router-handle hc hn accept])
  (exact (routers-revoked-router-upd w x router-dec-handles dec-row-revoked h)))
;; Item.inherit: only while not released
(a/theorem routers-revoked-t-inherit [w :- World, z :- Nat]
  (=> (= (routers-revoked w) true) (= (routers-revoked (:world (t-inherit w z))) true))
  (intro h)
  (cases hr (:released w))
  (case [false]
    (simp only [t-inherit hr accept])
    (have wf := (well-formed-inherit-raw w z (routers-revoked-well-formed w h)))
    (have e (= (world-released (inherit-owed (inherit-raw w z) z)) false))
    (simp only [world-released]) (exact (inherit-owed-unreleased _ z wf (Eq.trans (inherit-zero-rel w) hr)))
    (exact (routers-revoked-intro _ (well-formed-inherit-owed _ z wf) (routers-revoked-rest-open _ e))))
  (case [true] (simp only [t-inherit hr refuse]) (exact h)))

;; ---- T21: routers-winding from the zeroing to the sweep's end
(a/theorem routers-winding-well-formed [ys :- (List Nat), w :- World] (=> (= (routers-winding ys w) true) (= (well-formed w) true))
  (intro h) (simp only [routers-winding Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem routers-winding-rest-of [ys :- (List Nat), w :- World] (=> (= (routers-winding ys w) true) (= (routers-winding-rest ys w) true))
  (intro h) (simp only [routers-winding Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem routers-winding-intro [ys :- (List Nat), w :- World]
  (=> (= (well-formed w) true) (= (routers-winding-rest ys w) true) (= (routers-winding ys w) true))
  (intros h1 h2) (simp only [routers-winding h1 h2 Bool.and_self]))
(a/theorem routers-winding-parts [ys :- (List Nat), w :- World]
  (=> (= (routers-winding ys w) true) (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (routers-winding-well-formed ys w h))))
(a/theorem routers-winding-router-upd [ys :- (List Nat), w :- World, x :- Nat, f :- (=> RouterRow RouterRow),
                                       hk :- (forall [y :- RouterRow] (=> (= (router-winding ys y) true) (= (router-winding ys (f y)) true)))]
  (=> (= (routers-winding ys w) true) (= (routers-winding ys (router-upd w x f)) true))
  (intro h)
  (exact (routers-winding-intro ys _ (well-formed-router-upd w x f (routers-winding-well-formed ys w h))
           (all-upd-keep RouterRow router-id x f (router-winding ys) hk (:routers w) (routers-winding-rest-of ys w h)))))
(a/theorem done-row-winding [ys :- (List Nat), zs :- (List Nat), tag :- Nat, y :- RouterRow]
  (=> (= (Nat.beq tag rs-running) false) (= (router-winding ys y) true) (= (router-winding zs (router-done-row tag y)) true))
  (intros ht q)
  (simp only [router-winding Bool.and_eq_true] at q)
  (simp only [router-winding router-done-row ht (And.right q) Bool.not_false Bool.true_or Bool.and_self]))

(def GRW (mk-bundle 'routers-winding '[ys :- (List Nat)] "routers-winding-"
           {'well-formed-router-upd ['(fn [y :- RouterRow, q :- (= (router-winding ys y) true)] q) 3]}))
(swap! (:renames GRW) assoc 'well-formed-parts 'routers-winding-parts 'well-formed-router-upd 'routers-winding-router-upd)
(defpart GRW :reads '[routers])
(tree/restate! GRW '[well-formed-oblig-tails well-formed-oblig-replies])
(a/theorem routers-winding-oblig-run [ys :- (List Nat), w :- World, x :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (Nat.beq tag rs-running) false) (= (routers-winding ys w) true) (= (routers-winding ys (oblig-run w x tag v)) true))
  (intros ht h)
  (simp only [oblig-run])
  (exact (routers-winding-router-upd ys _ (:id x) (router-done-row tag)
           (fn [y :- RouterRow, q :- (= (router-winding ys y) true)] (done-row-winding ys ys tag y ht q))
           (routers-winding-oblig-replies ys _ x (routers-winding-oblig-tails ys _ v w x h)))))

;; the obligation callers' tags: never `running`
(a/theorem cancelled-stops [] (= (Nat.beq rs-cancelled rs-running) false) (rfl))
(def ^:private oblig-tag-ctx '{well-formed-oblig-run [(= (Nat.beq tag rs-running) false)]})
(def ^:private oblig-tag-pass
  '{well-formed-oblig-done    {well-formed-oblig-run [(done-tag-stops x res)]}
    well-formed-debtor-side   {well-formed-oblig-worker [cancelled-stops]}
    well-formed-oblig-local   {well-formed-oblig-run [cancelled-stops]}
    well-formed-oblig-running {well-formed-oblig-run [cancelled-stops]}})
(tree/part! GRW
  :over '{well-formed-oblig-run routers-winding-oblig-run}
  :ctx oblig-tag-ctx
  :pass oblig-tag-pass)
(tree/restate! GRW '[well-formed-run-cascade well-formed-wind-close well-formed-done-res-cancel well-formed-nat-fold])

;; the zeroing: every count 0
(a/theorem fold-h0-r [ys :- (List Nat)]
  (forall [w :- World] (=> (= (tbl-all (h0-or-r ys) (:routers w)) true) (= (tbl-all h0-r (:routers (nat-fold router-zero-handles w ys))) true)))
  (induction ys)
  (case [nil]
    (intros w h) (simp only [nat-fold])
    (apply (tbl-all-mono RouterRow (h0-or-r (List.nil Nat)) h0-r _ (:routers w) h))
    (intros r q) (simp only [h0-or-r nat-mem Bool.or_false] at q) (exact q))
  (case [cons y t ih]
    (intros w h) (simp only [nat-fold]) (apply (ih (router-zero-handles w y)))
    (have hin (forall [r :- RouterRow] (=> (= (h0-or-r (List.cons Nat y t) r) true) (= (Nat.beq (router-id r) y) true) (= (h0-or-r t (router-no-handles r)) true))))
    (intros r h1 h2) (simp only [h0-or-r h0-r router-no-handles Nat.beq_refl Bool.true_or])
    (have hout (forall [r :- RouterRow] (=> (= (h0-or-r (List.cons Nat y t) r) true) (= (Nat.beq (router-id r) y) false) (= (h0-or-r t r) true))))
    (intros r h1 h2) (simp only [h0-or-r nat-mem (beq-symm-false _ _ h2)] at h1) (simp only [h0-or-r]) (exact h1)
    (exact (tbl-all-upd RouterRow router-id y router-no-handles _ _ hin hout (:routers w) h))))
(a/theorem zero-handles-h0r [w :- World] (= (tbl-all h0-r (:routers (zero-handles w))) true)
  (have r0 (= (tbl-all (h0-or-r (tbl-ids router-id (:routers w))) (:routers w)) true))
  (apply all-of-mem) (intros c hm) (simp only [h0-or-r (mem-ids-has RouterRow router-id c (:routers w) hm) Bool.or_true])
  (have r1 (= (tbl-all (h0-or-r (tbl-ids router-id (:routers w)))
                 (:routers (nat-fold pub-zero-handles (nat-fold source-zero-handles (nat-fold task-zero-handles (nat-fold comp-zero-handles w (tbl-ids comp-id (:comps w))) (tbl-ids task-id (:tasks w))) (tbl-ids source-id (:sources w))) (tbl-ids pub-id (:pubs w))))) true))
  (rw [ff-routers-pub-zero-handles ff-routers-source-zero-handles ff-routers-task-zero-handles ff-routers-comp-zero-handles]) (exact r0)
  (simp only [zero-handles]) (exact (fold-h0-r _ _ r1)))
;; every ID is one the sweep visits
(a/theorem winding-of-h0 [rs :- (List RouterRow)]
  (=> (= (tbl-all h0-r rs) true) (= (tbl-all (router-winding (tbl-ids router-id rs)) rs) true))
  (intro h)
  (apply all-of-mem) (intros r hm)
  (have q := (tbl-all-mem RouterRow h0-r r rs h hm))
  (have m := (mem-ids-has RouterRow router-id r rs hm))
  (simp only [router-id] at m) (simp only [h0-r] at q)
  (simp only [router-winding m q Bool.or_true Bool.and_self]))
(a/theorem winding-h0 [ys :- (List Nat), rs :- (List RouterRow)]
  (=> (= (tbl-all (router-winding ys) rs) true) (= (tbl-all h0-r rs) true))
  (intro h)
  (apply (tbl-all-mono RouterRow (router-winding ys) h0-r _ rs h))
  (intros r q) (simp only [router-winding Bool.and_eq_true] at q) (simp only [h0-r]) (exact (And.right q)))

;; the sweep: the first running row of y runs its obligation (:cancelled), after which no row of y is running
(a/theorem running-of-some [y :- Nat, rx :- RouterRow, rs :- (List RouterRow)]
  (=> (= (router-running-of y rs) (Option.some RouterRow rx)) (= (Nat.beq (:id rx) y) true))
  (induction rs)
  (case [nil] (intro hn) (simp [router-running-of] at hn))
  (case [cons hd r ih]
    (intro hn)
    (cases hi (router-is-running y hd))
    (case [false] (simp only [router-running-of hi] at hn) (exact (ih hn)))
    (case [true]
      (simp only [router-running-of hi] at hn) (have e := (Option.some.inj hn)) (rw [← e])
      (simp only [router-is-running Bool.and_eq_true] at hi) (exact (And.right hi)))))
(a/theorem winding-other [y :- Nat, t :- (List Nat), r :- RouterRow]
  (=> (= (Nat.beq (:id r) y) false) (= (router-winding (List.cons Nat y t) r) true) (= (router-winding t r) true))
  (intros he q)
  (simp only [router-winding nat-mem (beq-symm-false _ _ he)] at q) (simp only [router-winding]) (exact q))
(a/theorem winding-none [y :- Nat, t :- (List Nat), rs :- (List RouterRow)]
  (=> (= (router-running-of y rs) (Option.none RouterRow)) (= (tbl-all (router-winding (List.cons Nat y t)) rs) true)
      (= (tbl-all (router-winding t) rs) true))
  (induction rs)
  (case [nil] (intros hn h) (simp only [tbl-all]))
  (case [cons hd r ih]
    (intros hn h)
    (simp only [tbl-all Bool.and_eq_true] at h)
    (cases hi (router-is-running y hd))
    (case [true] (simp [router-running-of hi] at hn))
    (case [false]
      (simp only [router-running-of hi] at hn)
      (have g (= (router-winding t hd) true))
      (cases he (Nat.beq (:id hd) y))
      (case [false] (exact (winding-other y t hd he (And.left h))))
      (case [true]
        (have q := (And.left h))
        (simp only [router-winding Bool.and_eq_true] at q)
        (cases hs (Nat.beq (:state hd) rs-running))
        (case [true] (simp [router-is-running hs he] at hi))
        (case [false] (simp only [router-winding hs (And.right q) Bool.not_false Bool.true_or Bool.and_self])))
      (simp only [tbl-all g (ih hn (And.right h)) Bool.and_self]))))
(a/theorem winding-step [y :- Nat, t :- (List Nat), w :- World]
  (=> (= (routers-winding (List.cons Nat y t) w) true) (= (routers-winding t (oblig-running w y)) true))
  (intro h)
  (cases hf (router-running-of y (:routers w))) (case' [some rx]) (case' [none])
  (simp only [oblig-running hf])
  (exact (routers-winding-intro t w (routers-winding-well-formed _ w h) (winding-none y t (:routers w) hf (routers-winding-rest-of _ w h))))
  (simp only [oblig-running hf oblig-run])
  (have ey := (Nat.eq_of_beq_eq_true (running-of-some y rx (:routers w) hf)))
  (have g := (routers-winding-oblig-replies _ _ rx (routers-winding-oblig-tails _ (Bool.not (Nat.beq rs-cancelled rs-ended)) cancelled-code w rx h)))
  (exact (routers-winding-intro t _ (well-formed-router-upd _ (:id rx) (router-done-row rs-cancelled) (routers-winding-well-formed _ _ g))
           (tbl-all-upd RouterRow router-id (:id rx) (router-done-row rs-cancelled) (router-winding (List.cons Nat y t)) (router-winding t)
             (fn [r :- RouterRow, h1 :- (= (router-winding (List.cons Nat y t) r) true), h2 :- (= (Nat.beq (router-id r) (:id rx)) true)]
               (done-row-winding (List.cons Nat y t) t rs-cancelled r (Eq.refl false) h1))
             (fn [r :- RouterRow, h1 :- (= (router-winding (List.cons Nat y t) r) true), h2 :- (= (Nat.beq (router-id r) (:id rx)) false)]
               (winding-other y t r (Eq.trans (congrArg (Nat.beq (:id r)) (Eq.symm ey)) h2) h1))
             _ (routers-winding-rest-of _ _ g)))))
(a/theorem winding-sweep [ys :- (List Nat)]
  (forall [w :- World] (=> (= (routers-winding ys w) true) (= (routers-winding (List.nil Nat) (nat-fold oblig-running w ys)) true)))
  (induction ys)
  (case [nil] (intros w h) (simp only [nat-fold]) (exact h))
  (case [cons y t ih] (intros w h) (simp only [nat-fold]) (exact (ih _ (winding-step y t w h)))))
(a/theorem sweep-revoked [ys :- (List Nat), w :- World]
  (=> (= (routers-winding ys w) true) (= (tbl-all router-revoked (:routers (oblig-sweep w))) true))
  (intro h)
  (have h1 := (routers-winding-intro (tbl-ids router-id (:routers w)) w (routers-winding-well-formed ys w h)
                (winding-of-h0 (:routers w) (winding-h0 ys (:routers w) (routers-winding-rest-of ys w h)))))
  (have h2 := (routers-winding-rest-of _ _ (winding-sweep (tbl-ids router-id (:routers w)) w h1)))
  (simp only [oblig-sweep])
  (apply (tbl-all-mono RouterRow (router-winding (List.nil Nat)) router-revoked _ _ h2))
  (intros r q) (simp only [router-winding nat-mem Bool.or_false] at q) (simp only [router-revoked]) (exact q))

(a/theorem routers-revoked-t21-release-world [w :- World]
  (=> (= (routers-revoked w) true) (= (routers-revoked (:world (t21-release-world w))) true))
  (intro h)
  (have wf := (well-formed-t21-release-world w (routers-revoked-well-formed w h)))
  (cases hr (:released w))
  (case [true] (simp only [t21-release-world hr refuse]) (exact h))
  (case [false]
    (apply (routers-revoked-intro _ wf))
    (simp only [t21-release-world hr accept release-world-raw])
    (have g0 := (routers-winding-intro (tbl-ids router-id (:routers (zero-handles (revoke-roots (set-winding w true))))) _
                  (well-formed-zero-handles _ (well-formed-revoke-roots _ (well-formed-set-winding w true (routers-revoked-well-formed w h))))
                  (winding-of-h0 _ (zero-handles-h0r (revoke-roots (set-winding w true))))))
    (have g1 := (routers-winding-run-cascade _ _ (cancel-jobs (tbl-ids run-id (:runs w))) (routers-winding-wind-close _ w _
                  (routers-winding-nat-fold _ done-res-cancel (routers-winding-done-res-cancel _) (tbl-ids run-id (:runs (set-winding w true))) _ g0))))
    (have g2 (= (tbl-all router-revoked (:routers (set-winding (oblig-sweep (run-cascade (wind-close w (wind-start (set-winding w true)))
                                                                             (cancel-jobs (tbl-ids run-id (:runs w))))) false))) true))
    (exact (sweep-revoked _ _ g1))
    (simp only [routers-revoked-rest g2 Bool.or_true])))

;; the other row edits of a router keep its state and count (the cell's default; by hand, as every caller of
;; router-upd: a cell with an extra argument is not dispatched per row function)
(tree/restate! GKR '[well-formed-append-raw well-formed-reply-rows well-formed-settle-reply well-formed-router-stream-rows])
(a/theorem routers-revoked-sub-enqueue [w :- World, x :- RouterRow, d :- Nat, e :- Nat]
  (=> (= (routers-revoked w) true) (= (routers-revoked (:world (sub-enqueue w x d e))) true))
  (intro h)
  (cases hf (source-find w (:ctl x))) (case' [some c]) (case' [none])
  (simp only [sub-enqueue hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream c) (link-pending w (:tail c))))
  (simp only [sub-enqueue hf hg refuse]) (exact h)
  (simp only [sub-enqueue hf hg accept])
  (exact (routers-revoked-router-upd _ (:id x) (router-enqueue-row d) (fn [y :- RouterRow, q :- (= (router-revoked y) true)] q)
           (routers-revoked-append-raw _ (:ctl x) e (:tail c) (routers-revoked-reply-rows w h)))))
(a/theorem routers-revoked-t-router-serve [w :- World, x :- Nat, d :- Nat, s :- Nat, v :- Nat]
  (=> (= (routers-revoked w) true) (= (routers-revoked (:world (t-router-serve w x d s v))) true))
  (intro h)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [t-router-serve hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.and (Nat.beq d (pending-head rx)) (Nat.blt 0 d))))
  (simp only [t-router-serve hf hg refuse]) (exact h)
  (cases hs (Nat.beq s (:next-id w)))
  (case [true] (simp only [t-router-serve hf hg hs accept])
    (exact (routers-revoked-settle-reply _ d v (routers-revoked-router-stream-rows _
             (routers-revoked-router-upd w x (router-served-row s true) (fn [y :- RouterRow, q :- (= (router-revoked y) true)] q) h)))))
  (case [false]
    (cases hm (reach-mem s (:streams rx)))
    (case [false] (simp only [t-router-serve hf hg hs hm refuse]) (exact h))
    (case [true] (simp only [t-router-serve hf hg hs hm accept])
      (exact (routers-revoked-router-upd _ x (router-served-row s false) (fn [y :- RouterRow, q :- (= (router-revoked y) true)] q)
               (routers-revoked-settle-reply w d v h))))))
(a/theorem routers-revoked-t-router-stage [w :- World, x :- Nat, tag :- Nat, v :- Nat]
  (=> (= (routers-revoked w) true) (= (routers-revoked (:world (t-router-stage w x tag v))) true))
  (intro h)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [t-router-stage hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.or (Nat.beq tag rs-ended) (Nat.beq tag rs-failed))))
  (simp only [t-router-stage hf hg refuse]) (exact h)
  (simp only [t-router-stage hf hg accept])
  (exact (routers-revoked-router-upd w x (router-stage-row tag v) (fn [y :- RouterRow, q :- (= (router-revoked y) true)] q) h)))

(tree/part! GKR
  :over '{well-formed-oblig-run           routers-revoked-oblig-run            ; the obligation's tag is never running
          well-formed-sub-enqueue         routers-revoked-sub-enqueue
          well-formed-t-router-serve      routers-revoked-t-router-serve
          well-formed-t-router-stage      routers-revoked-t-router-stage
          well-formed-drop-router-handle  routers-revoked-drop-router-handle   ; T19: a count 0 stays 0
          well-formed-t-inherit           routers-revoked-t-inherit            ; only while not released
          well-formed-t21-release-world   routers-revoked-t21-release-world}   ; T21: the zeroing and the sweep
  :ctx (merge oblig-tag-ctx '{well-formed-router-ins [(= (world-released w) false)]})
  ;; a router is created only while not released (transition's guards): the guard of the item's world
  :own '{well-formed-router-rows      [hr0 (= (world-released w) false)]
         well-formed-t-router-sealed  [hr0 (= (world-released w) false)]}
  :pass (merge oblig-tag-pass
               '{well-formed-router-rows                  {well-formed-router-ins [(released-at w (bump w) (rfl) hr0)]}
                 well-formed-t-router-sealed              {well-formed-router-ins [(released-at w (bump w) (rfl) hr0)]}
                 well-formed-transition-router-create     {well-formed-t-router-create [(body-root w st hc)]}
                 well-formed-transition-router-create-top {well-formed-t-router-create-top [hc]}
                 well-formed-transition-router-sealed     {well-formed-t-router-sealed [hc]}}))

(tree/restate! GKR '[well-formed-raw well-formed-normalize])
(a/theorem routers-revoked-rule-r-round [w :- World]
  (=> (= (routers-revoked w) true) (= (filter-safe (normalize w)) true) (= (routers-revoked (rule-r-round w)) true))
  (intros h hf)
  (simp only [rule-r-round])
  (rw [rule-r-filter-eq])
  (exact (routers-revoked-filter-world _ (keep-fn (normalize w)) (routers-revoked-normalize w h) hf)))
(a/theorem routers-revoked-rule-r-loop [fuel :- (List Nat)]
  (forall [w0 :- World] (=> (= (routers-revoked w0) true) (= (rounds-safe-loop fuel w0) true) (= (routers-revoked (rule-r-loop fuel (rule-r-round w0))) true)))
  (induction fuel)
  (case [nil] (intros w0 h hs) (simp only [rounds-safe-loop] at hs) (simp only [rule-r-loop]) (exact (routers-revoked-rule-r-round w0 h hs)))
  (case [cons x f ih]
    (intros w0 h hs)
    (simp only [rounds-safe-loop Bool.and_eq_true] at hs)
    (have h1 := (routers-revoked-rule-r-round w0 h (And.left hs)))
    (cases ho (no-orphans (rule-r-round w0)))
    (case [false] (simp only [ho] at hs) (simp only [rule-r-loop ho]) (exact (ih (rule-r-round w0) h1 (And.right hs))))
    (case [true] (simp only [rule-r-loop ho]) (exact h1))))
(a/theorem routers-revoked-rule-r [w :- World]
  (=> (= (routers-revoked w) true) (= (rule-r-safe w) true) (= (routers-revoked (rule-r w)) true))
  (intros h hs) (simp only [rule-r-safe] at hs) (simp only [rule-r]) (exact (routers-revoked-rule-r-loop (rule-r-fuel w) w h hs)))
(a/theorem step-routers-revoked [w :- World, it :- Item]
  (=> (= (routers-revoked w) true) (= (rule-r-safe (:world (raw w it))) true) (= (routers-revoked (:world (world-step w it))) true))
  (intros h hs)
  (cases ha (:accepted (raw w it)))
  (case [false] (have e1 := (step-refuse w it ha)) (simp only [e1 refuse]) (exact h))
  (case [true] (have e2 := (step-accepted w it ha)) (rw [e2]) (exact (routers-revoked-rule-r (:world (raw w it)) (routers-revoked-raw w it h) hs))))
(a/theorem routers-revoked-empty [] (= (routers-revoked-rest empty-world) true) (rfl))
