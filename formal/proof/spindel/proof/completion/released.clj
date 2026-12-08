(ns ^:ansatz/lean spindel.proof.completion.released
  "C1 completion stability, released half (notes/history/PLAN.md C1, `hq`; Part A of spindel.completion.quiet before
  the wind-down, moved here so that spindel.inv.i10 can use it): a step keeps a released world released.

    stays-released rb w   well-formed w and (b -> released w): the bundle copy of every well-formed lemma of the step
               (`step-stays-released`), so released stays released (`step-released`). i10 uses the copies
               `stays-released-job-apply` and `-run-cascade` (the cascade's job condition: a cancel in a released world).

  Restated from the generic step tree (spindel.proof.pres.tree); the bundle record and the primitive cells are
  spindel.inv.copier's (`mk-bundle`, `prim!`)."
  (:require [ansatz.core :as a]
            [spindel.completion.released :refer :all]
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
            [spindel.proof.inv.base :refer :all]))

(a/theorem stays-released-well-formed [rb :- Bool, w :- World] (=> (= (stays-released rb w) true) (= (well-formed w) true))
  (intro h) (simp only [stays-released Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem stays-released-rest-of [rb :- Bool, w :- World] (=> (= (stays-released rb w) true) (= (stays-released-rest rb w) true))
  (intro h) (simp only [stays-released Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem stays-released-intro [rb :- Bool, w :- World] (=> (= (well-formed w) true) (= (stays-released-rest rb w) true) (= (stays-released rb w) true))
  (intros h1 h2) (simp only [stays-released h1 h2 Bool.and_self]))
(a/theorem stays-released-parts [rb :- Bool, w :- World]
  (=> (= (stays-released rb w) true)
      (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (stays-released-well-formed rb w h))))

(a/theorem stays-released-rest-set-released [rb :- Bool, w :- World]
  (= (stays-released-rest rb (set-released w true)) true)
  (simp only [stays-released-rest set-released Bool.or_true]))

(def GR (mk-bundle 'stays-released '[rb :- Bool] "stays-released-" {}))
(swap! (:renames GR) assoc 'well-formed-parts 'stays-released-parts)

(defpart GR :reads '[released])
(frames/frame-theorem! 'stays-released-rest-mark-edge 'stays-released-rest 'well-formed-mark-edge)
(frames/frame-theorem! 'stays-released-rest-unmark-edge 'stays-released-rest 'well-formed-unmark-edge)
(frames/frame-theorem! 'stays-released-rest-remove-edge 'stays-released-rest 'well-formed-remove-edge)
;; stays-released on the generic tree (spindel.proof.pres.tree): one own proof
(tree/part! GR :over '{well-formed-revoke-roots stays-released-revoke-roots})
(a/theorem stays-released-revoke-roots [rb :- Bool, w :- World]
  (=> (= (stays-released rb w) true) (= (stays-released rb (revoke-roots w)) true))
  (intro h)
  (have r (= (stays-released-rest rb (revoke-roots w)) true))
  (change (= (Bool.or (Bool.not rb) true) true))
  (exact (Bool.or_true (Bool.not rb)))
  (exact (stays-released-intro rb _ (well-formed-revoke-roots w (stays-released-well-formed rb w h)) r)))

(tree/restate! GR '[well-formed-raw well-formed-normalize])

(a/theorem stays-released-rule-r-round [rb :- Bool, w :- World]
  (=> (= (stays-released rb w) true) (= (filter-safe (normalize w)) true) (= (stays-released rb (rule-r-round w)) true))
  (intros h hf)
  (simp only [rule-r-round])
  (rw [rule-r-filter-eq])
  (exact (stays-released-filter-world rb _ (keep-fn (normalize w)) (stays-released-normalize rb w h) hf)))

(a/theorem stays-released-rule-r-loop [rb :- Bool, fuel :- (List Nat)]
  (forall [w0 :- World] (=> (= (stays-released rb w0) true) (= (rounds-safe-loop fuel w0) true) (= (stays-released rb (rule-r-loop fuel (rule-r-round w0))) true)))
  (induction fuel)
  (case [nil] (intros w0 h hs) (simp only [rounds-safe-loop] at hs) (simp only [rule-r-loop]) (exact (stays-released-rule-r-round rb w0 h hs)))
  (case [cons x f ih]
    (intros w0 h hs)
    (simp only [rounds-safe-loop Bool.and_eq_true] at hs)
    (have h1 := (stays-released-rule-r-round rb w0 h (And.left hs)))
    (cases ho (no-orphans (rule-r-round w0)))
    (case [false] (simp only [ho] at hs) (simp only [rule-r-loop ho]) (exact (ih (rule-r-round w0) h1 (And.right hs))))
    (case [true] (simp only [rule-r-loop ho]) (exact h1))))

(a/theorem stays-released-rule-r [rb :- Bool, w :- World]
  (=> (= (stays-released rb w) true) (= (rule-r-safe w) true) (= (stays-released rb (rule-r w)) true))
  (intros h hs) (simp only [rule-r-safe] at hs) (simp only [rule-r]) (exact (stays-released-rule-r-loop rb (rule-r-fuel w) w h hs)))

(a/theorem step-stays-released [rb :- Bool, w :- World, it :- Item]
  (=> (= (stays-released rb w) true) (= (rule-r-safe (:world (raw w it))) true) (= (stays-released rb (:world (world-step w it))) true))
  (intros h hs)
  (cases ha (:accepted (raw w it)))
  (case [false] (have e1 := (step-refuse w it ha)) (simp only [e1 refuse]) (exact h))
  (case [true] (have e2 := (step-accepted w it ha)) (rw [e2]) (exact (stays-released-rule-r rb (:world (raw w it)) (stays-released-raw rb w it h) hs))))

;; Theorem (hq, released half): a step from a chain-start world keeps a released world released
(a/theorem step-released [w :- World, it :- Item]
  (=> (= (chain-start w) true) (= (:released w) true) (= (:released (:world (world-step w it))) true))
  (intros h hr)
  (have g (= (stays-released true w) true))
  (exact (stays-released-intro true w (acts-parked-well-formed w (And.left (chain-start-parts w h))) (Eq.trans (congrArg (fn [x :- Bool] (Bool.or false x)) hr) (rfl))))
  (have g2 := (stays-released-rest-of true _ (step-stays-released true w it g (step-rule-r-safe w it h))))
  (simp only [stays-released-rest Bool.not_true Bool.false_or] at g2)
  (exact g2))
