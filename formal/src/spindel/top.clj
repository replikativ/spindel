(ns ^:ansatz/lean spindel.top
  "Reading map: `inv` below is the top invariant; `chain` is the last of the nested conjunctions
  chain-start ⊂ … ⊂ chain, each adding one part (README.md, \"The invariant: bundles and the chain\");
  a part `<part>` has its step lemma `step-<part>` in its own namespace under inv/.

  Headline statements of layer 1 (layer 2's are in spindel.layer2.top):

    inv w := chain w && i5-seen w && inv-i9 w && inv-i10-slice w && i3 w        (the single top invariant)
      chain            the bundle chain chain-start ⊂ … ⊂ chain (spindel.inv.members.step): activations, I12 ranks, I10, I11a and the
                     fork markers, I1, I5 dep-final, I8, the L5 computation facts, I14, h-mark, the
                     alive runs and edge kinds, h-mem2
      i5-seen            I5 observe (`seen` never ahead of the debtor's version)          (inv/base.clj)
      inv-i9         I9 (no activation of an unwinding run outside its cleanup)        (inv.clj)
      inv-i10-slice  I10, D0 half (one slice holder)                                    (inv.clj)
      i3             I3 (every row live, storage, in a cleanup entry or admitted)      (completion/quiet_world.clj)

    inv-empty   inv empty-world
    inv-step    inv w -> inv (world-step w it)            (every item, accepted or refused; `step-well-formed`
                is the older well-formed statement of engine.clj)
    inv-bump    inv w -> inv (bump w)                     (an id taken by a sibling world of the family)
    WorldReach      the worlds reachable from the empty world by steps and allocator skips
    reach-inv   WorldReach w -> inv w
    reach-d0    WorldReach w -> at most one run holds the slice (L3, D0)
    reach-i4    WorldReach w -> every run that is not done is live (I4, first half)
    reach-l1    WorldReach w -> every row outside live is in a cleanup entry, admitted or in storage (L1)"
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.step :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.base :refer [i5-seen]]
            [spindel.inv :refer [inv-i9 inv-i10-slice]]
            [spindel.inv.marks-step :refer [chain-to-marks-waiting]]
            [spindel.inv.members.step :refer [chain]]
            [spindel.completion.quiet-world :refer [i3]]
            [spindel.skip]))

;; ===========================================================================
;; Layer 1: one world
;; ===========================================================================

(a/defn inv [w :- World] Bool
  (Bool.and (chain w) (Bool.and (i5-seen w) (Bool.and (inv-i9 w) (Bool.and (inv-i10-slice w) (i3 w))))))

(a/theorem inv-top-parts [w :- World]
  (=> (= (inv w) true)
      (And (= (chain w) true) (And (= (i5-seen w) true) (And (= (inv-i9 w) true) (And (= (inv-i10-slice w) true) (= (i3 w) true))))))
  (intro h) (simp only [inv Bool.and_eq_true] at h) (exact h))

(a/theorem inv-chain [w :- World] (=> (= (inv w) true) (= (chain w) true))
  (intro h) (exact (And.left (inv-top-parts w h))))
(a/theorem inv-chain-to-marks-waiting [w :- World] (=> (= (inv w) true) (= (chain-to-marks-waiting w) true))
  (intro h) (exact (chain-to-edge-kinds-prev w (And.left (chain-parts w (inv-chain w h))))))

;; Theorem: the empty world satisfies inv
(a/theorem inv-empty [] (= (inv empty-world) true) (rfl))

;; Theorem: every step (every item, accepted or refused) keeps inv
(a/theorem inv-step [w :- World, it :- Item] (=> (= (inv w) true) (= (inv (:world (world-step w it))) true))
  (intro h)
  (have p := (inv-top-parts w h))
  (have hm := (And.left p))
  (have hv := (And.left (And.right p)))
  (have h9 := (And.left (And.right (And.right p))))
  (have h10 := (And.left (And.right (And.right (And.right p)))))
  (have hi3 := (And.right (And.right (And.right (And.right p)))))
  (have la := (And.left (chain-parts w hm)))
  (have pb := (chain-to-edge-kinds-implies-chain-start w la))
  (have hs := (chain-to-marks-waiting-well-formed w (chain-to-edge-kinds-prev w la)))
  (have a1 := (step-chain w it hm))
  (have a2 := (step-i5-seen-total w it pb hv))
  (have a3 := (step-i9 w it hs h9))
  (have a4 := (step-i10-slice w it h10))
  (have a5 := (step-i3-inv w it hi3))
  (simp only [inv a1 a2 a3 a4 a5 Bool.and_self]))

;; Theorem: skipping an id keeps inv. The worlds of a family draw their ids from one allocator, so a
;; world's `next-id` jumps past the ids its siblings took between two of its own items (spindel.skip).
(a/theorem inv-bump [w :- World] (=> (= (inv w) true) (= (inv (bump w)) true))
  (intro h)
  (have p := (inv-top-parts w h))
  (simp only [inv (chain-skip w (And.left p)) (i5-seen-skip w (And.left (And.right p))) sk-i9 sk-i10-slice sk-i3
              (And.left (And.right (And.right p))) (And.left (And.right (And.right (And.right p)))) (And.right (And.right (And.right (And.right p))))
              Bool.and_self]))

;; the worlds reachable from the empty world by steps (every item; a refused one changes nothing) and by
;; allocator skips (`bump`: an id taken by a sibling world, spindel.skip)
(a/inductive WorldReach [] :in Prop :indices [w World]
  (start [w World] [e (= w empty-world)] :where [w])
  (step [w World] [it Item] [r (WorldReach w)] :where [(:world (world-step w it))])
  (skip [w World] [r (WorldReach w)] :where [(bump w)]))

;; Theorem: every reachable world satisfies inv
(a/theorem reach-inv [w :- World] (=> (WorldReach w) (= (inv w) true))
  (intro hr)
  (induction hr)
  (case [start w1 e] (exact (Eq.trans (congrArg inv e) inv-empty)))
  (case [step w1 it r ih] (exact (inv-step w1 it ih)))
  (case [skip w1 r ih] (exact (inv-bump w1 ih))))

;; D0 in every committed world reachable from the empty world.
(a/theorem reach-d0 [w :- World]
  (=> (WorldReach w) (= (Nat.ble (tbl-count run-slice (:runs w)) 1) true))
  (intro hw)
  (have p := (inv-top-parts w (reach-inv w hw)))
  (have h0 := (chain-to-edge-kinds-implies-chain-start w (And.left (chain-parts w (And.left p)))))
  (have ha := (And.left (chain-start-parts w h0)))
  (have hs := (And.left (And.right (And.right (And.right p)))))
  (exact (i10-slice-count w (acts-parked-well-formed w ha) hs)))

;; a skip changes only the allocator: live, the cleanup entries, admissions and storage read the rows only
(a/theorem in-live-bump [w :- World, y :- Nat] (= (in-live (bump w) y) (in-live w y)) (rfl))

;; I4, first half, in every reachable world: a run that is not done is live (`step-i4-p3` is the step
;; lemma for accepted steps; a refused step changes nothing)
(a/theorem reach-i4 [w :- World, r :- RunRow]
  (=> (WorldReach w) (List.Mem r (:runs w)) (= (run-alive r) true) (= (in-live w (:id r)) true))
  (intro hw)
  (induction hw)
  (case [start w1 e]
    (intros hm hr)
    (rw [e] at hm)
    (have e2 (= (:runs empty-world) (List.nil RunRow))) (rfl)
    (rw [e2] at hm)
    (cases hm))
  (case [step w1 it r1 ih]
    (intros hm hr)
    (cases ha (:accepted (raw w1 it)))
    (case [false]
      (rw [(step-refuse w1 it ha)] at hm)
      (simp only [refuse] at hm)
      (rw [(step-refuse w1 it ha)])
      (simp only [refuse])
      (exact (ih hm hr)))
    (case [true]
      (exact (step-i4-p3 w1 it r ha
               (chain-to-edge-kinds-implies-chain-start w1 (And.left (chain-parts w1 (inv-chain w1 (reach-inv w1 r1)))))
               hm hr))))
  ;; a skip changes only the allocator, which neither the run table nor live reads
  (case [skip w1 r1 ih]
    (intros hm hr)
    (exact (Eq.trans (in-live-bump w1 (:id r)) (ih hm hr)))))

;; L1 in every reachable world, as the post-state property `step-l1-total` states for one accepted step:
;; a row outside live is in a cleanup entry, admitted (§3.4) or in storage
(a/theorem reach-l1 [w :- World, y :- Nat]
  (=> (WorldReach w) (List.Mem y (all-ids w)) (= (in-live w y) false)
      (= (Bool.or (in-cleanup-rows w y) (Bool.or (admitted w y) (reach-mem y (storage w)))) true))
  (intro hw)
  (induction hw)
  (case [start w1 e]
    (intros hm hl)
    (rw [e] at hm)
    (rw [e] at hl)
    (have e2 (= (all-ids empty-world) (List.cons Nat 2 (List.nil Nat)))) (rfl)
    (rw [e2] at hm)
    (cases hm)
    (case [head]
      (have t (= (in-live empty-world 2) true)) (rfl)
      (rw [t] at hl)
      (cases hl))
    (case [tail m2] (cases m2)))
  (case [step w1 it r1 ih]
    (intros hm hl)
    (cases ha (:accepted (raw w1 it)))
    (case [false]
      (rw [(step-refuse w1 it ha)] at hm)
      (simp only [refuse] at hm)
      (rw [(step-refuse w1 it ha)] at hl)
      (simp only [refuse] at hl)
      (rw [(step-refuse w1 it ha)])
      (simp only [refuse])
      (exact (ih hm hl)))
    (case [true] (exact (step-l1-total w1 it y ha hm hl))))
  (case [skip w1 r1 ih]
    (intros hm hl)
    (have hl2 (= (in-live w1 y) false)) (exact (Eq.trans (Eq.symm (in-live-bump w1 y)) hl))
    (exact (ih hm hl2))))
