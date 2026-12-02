(ns ^:ansatz/lean spindel.progress.measures
  "Progress (spec §6 L2, L5 safety half) as kernel-checked measure lemmas over the model's step
  `world-step` (Init only).

  L2, the join measure. For a run row r:
    mu-f r = |r.finalizers| + pend r      pend r = 1 if r has a finalizer or holds the slice, else 0
  where |fs| weighs a region 2 (its `finally-exit`, then its clause's `finally-leave`) and a
  running clause 1 (C1: `finally-exit` turns the head region into a running clause, `finally-leave`
  pops it)
    mu-z r = |r.resources|
  mu-f counts the remaining finalizers plus the cleanup slice that still has to return (Z#35: one
  cleanup slice runs the whole chain, each region's exit is a `finally-exit`, the slice's return is
  `slice-exit`); mu-z counts the outstanding resources. The measure of a cancelled-unretired run
  (`act = done`, row still present) is the pair (mu-f, mu-z), ordered lexicographically as the spec's
  two phases (finalizers, then resources); both components are monotone, so the sum and the product
  order decrease as well.

  Theorems (all under the safety bundle `chain-start` of spindel.inv.base and `slice-holder-ok`, which is proved
  invariant here):
    slice-holder-ok                   every run that holds the slice is alive or unwinding (a completed run holds
                          no slice); `step-slice-holder-ok`, `slice-holder-ok-empty`
    step-mu-le      (b)   a run that is done in w is, after any step, absent or done with mu-f and
                          mu-z each at most its value in w (no transition increases the measure of an
                          existing cancelled run; runs that become done in the step are new to the
                          measure, their measure is whatever their cancel left)
    finally-exit-dec (a)  an accepted `finally-exit` of a done run drops its mu-f by one
    finally-leave-dec (a) an accepted `finally-leave` of a done run drops its mu-f by one (C1)
    slice-exit-dec  (a)   an accepted `slice-exit r` drops mu-f (from 1 to 0)
    ack-dec         (a)   an accepted resource acknowledgement (T15) drops its owner's mu-z
    slice-exit-retires, ack-retires (c)
                          when that event leaves the run with mu = (0, 0) (no finalizer, no slice, no
                          resource) the run is retired (T13) in the same step: no row with its id
                          remains in the step's world
  The resource fire of an offload return (T18) does not change the measure: a done run's resources
  are cancelling or fired (I9), the fire only enables the acknowledgement (T15), which drops mu-z.
  `finalize r` (the cleanup slice is scheduled) leaves mu-f unchanged (pend was already 1).

  For a done run, `l2-eventually-retires` proves eventual retirement under `l2-fair-cleanup`
  on a sequence of snapshots. On an actual step trace, `l2-fair-selection` supplies later
  retirement or selection of an accepted cleanup action for that run: a finalizer exit or
  leave, a slice exit, or a resource acknowledgement. `l2-eventually-retires-under-selection`
  derives retirement from this premise and the trace's chain and slice invariants. Deriving
  selection from scheduler and environment fairness (B9), and lifting retirement to
  release-world, remain open.

  L5, safety half (`l5-safety`, `l5-dirty`): in a quiescent world (`quiescent`: every run parked
  or done, none holding the slice), a computation c0 that is not idle and not live (in particular
  a dirty one) has in its cone (`csucc`: dep debtors and the debtors of the unfilled members of the
  current run, transitively; generic `Reach`) an entity that is Blocked (`Derive`, the least
  fixpoint of §4.5.6), or a non-idle, needs-run, eligible computation (T11 is enabled), or a task
  whose current run is parked and that is not Blocked. Proof: induction on rank (I12, `ranks-ok`
  in chain-start) over the waiting computations of the cone; a minimal one is eligible if it needs a run
  (its dirty dep debtors have smaller ranks), has no marked in-edge if done-epoch = epoch, and
  otherwise its current run is parked and every member is a leaf, a parked task or a smaller
  waiting computation, so it is Blocked unless a task is not. Three state facts are hypotheses
  here (also checked as tripwires at every quiescent point of the random drivers, progress_test):
  `h-cur` (a done current run has set done-epoch), `h-mark` (a marked edge is a dep edge on a
  waiting computation), `h-mem` (an unfilled member of a parked computation run is a leaf, a task
  with a parked current run, or a waiting computation it has a dep edge on). They are discharged
  on every chain world: h-cur from i10-current (spindel.progress.l5 `l5-h-cur`), h-mark (spindel.inv.marks-step), and
  h-mem at a quiescent point from the step invariant h-mem2 (spindel.inv.members.step); the result is
  `l5-safety-total` (spindel.inv.members.step).
  The third disjunct can coexist with eligible work. The engine_test trace
  `unblocked-task-in-a-dirty-cone-can-lead-to-eligible-work` ends at an eligible fresh debtor.
  The finite-cycle argument needs a successor in the remaining cone when the first two
  alternatives are absent. That successor property and the cycle consequence remain open.
  Under weak fairness of T11 selection, a continuously eligible computation gets an accepted
  dispatch (`l5-eventually-dispatches`).

  How: the bundle `l2-measure mux mf mz mg w` = well-formed w, mux < next-id, and every run row satisfies
  `slice-ok` and the tracking constraint `mu-at` on the rows with id mux (mode mg: 0 = such rows are
  done with mu-f <= mf and mu-z <= mz, 1 = there is no such row, otherwise off). Every composite
  well-formed lemma of `well-formed-raw` and `well-formed-normalize` is restated for the bundle by the generic step tree
  (spindel.pres.tree); run edits by a row function that cannot raise the measure go through `l2-measure-run-upd`
  (with a per-function lemma `<f>-mb`), the ones that can (arm, finally-enter, park, take-park,
  schedule, finalize) only touch an alive run, or a cleanup-ready one (`l2-measure-run-upd-ne`,
  `l2-measure-run-upd-q`); their callers are overridden."
  (:require [ansatz.core :as a]
            [spindel.pres.frames :as frames]
            [clojure.string :as str]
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
            [spindel.pres.tree :as tree]
            [spindel.pres.part :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.inv.base :refer :all]))

;; ===========================================================================
;; Part A. The measure and the bundle
;; ===========================================================================

;; C1: a region weighs 2 (its `finally-exit`, then its clause's `finally-leave`), a running clause 1
(a/defn fin-w [fz :- Finalizer] Nat (if (fin-region fz) 2 1))
(a/theorem fin-w-pos [fz :- Finalizer] (<= 1 (fin-w fz))
  (cases h (fin-region fz)) (all_goals (simp only [fin-w h])) (all_goals (omega)))
(a/theorem fin-w-le [fz :- Finalizer] (<= (fin-w fz) 2)
  (cases h (fin-region fz)) (all_goals (simp only [fin-w h])) (all_goals (omega)))
(a/defn fins-len [fs :- (List Finalizer)] Nat (match fs nil 0 (cons h t) (+ (fins-len t) (fin-w h))))
(a/defn pend [r :- RunRow] Nat (if (Bool.or (Bool.not (fins-empty (:finalizers r))) (:slice r)) 1 0))
(a/defn mu-f [r :- RunRow] Nat (+ (fins-len (:finalizers r)) (pend r)))
(a/defn mu-z [r :- RunRow] Nat (nat-len (:resources r)))
(a/defn run-done [r :- RunRow] Bool (Nat.beq (:act r) act-done))
;; a run that holds the slice is alive or unwinding (a completed run holds none)
(a/defn slice-ok [r :- RunRow] Bool
  (Bool.or (Bool.not (:slice r)) (Bool.or (Bool.not (run-done r)) (run-unwinding r))))
;; the tracking constraint on the rows with id mux
(a/defn mu-at [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id r) mux))
   (Bool.or (Nat.blt 1 mg)
    (Bool.and (Nat.beq mg 0)
     (Bool.and (run-done r) (Bool.and (Nat.ble (mu-f r) mf) (Nat.ble (mu-z r) mz)))))))
(a/defn l2-measure-row [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow] Bool
  (Bool.and (slice-ok r) (mu-at mux mf mz mg r)))
(a/defn l2-measure-rest [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World] Bool
  (Bool.and (Nat.blt mux (:next-id w)) (tbl-all (l2-measure-row mux mf mz mg) (:runs w))))
(a/defn l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World] Bool
  (Bool.and (well-formed w) (l2-measure-rest mux mf mz mg w)))
;; the untracked bundle: slice-ok for every run
(a/defn slice-holder-ok [w :- World] Bool (l2-measure 0 0 0 2 w))

(a/theorem l2-measure-well-formed [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World]
  (=> (= (l2-measure mux mf mz mg w) true) (= (well-formed w) true))
  (intro h) (simp only [l2-measure Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem l2-measure-rest-of [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World]
  (=> (= (l2-measure mux mf mz mg w) true) (= (l2-measure-rest mux mf mz mg w) true))
  (intro h) (simp only [l2-measure Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem l2-measure-intro [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World]
  (=> (= (well-formed w) true) (= (l2-measure-rest mux mf mz mg w) true) (= (l2-measure mux mf mz mg w) true))
  (intros h1 h2) (simp only [l2-measure h1 h2 Bool.and_self]))
(a/theorem l2-measure-parts [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World]
  (=> (= (l2-measure mux mf mz mg w) true)
      (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (l2-measure-well-formed mux mf mz mg w h))))
(a/theorem l2-measure-rest-parts [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World]
  (=> (= (l2-measure-rest mux mf mz mg w) true)
      (And (< mux (:next-id w)) (= (tbl-all (l2-measure-row mux mf mz mg) (:runs w)) true)))
  (intro h) (simp only [l2-measure-rest Bool.and_eq_true Nat.blt_eq] at h) (exact h))
(a/theorem l2-measure-rest-mk [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World]
  (=> (< mux (:next-id w)) (= (tbl-all (l2-measure-row mux mf mz mg) (:runs w)) true) (= (l2-measure-rest mux mf mz mg w) true))
  (intros h1 h2) (simp only [l2-measure-rest Bool.and_eq_true Nat.blt_eq]) (exact (And.intro h1 h2)))

;; ===========================================================================
;; Part B. Rows: which run-row functions keep the bundle's row predicate
;; ===========================================================================

(a/theorem mu-at-ne [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow]
  (=> (= (Nat.beq (:id r) mux) false) (= (mu-at mux mf mz mg r) true))
  (intro h) (simp only [mu-at h Bool.not_false Bool.true_or]))

(a/theorem mu-at-mono [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow, r2 :- RunRow]
  (=> (= (:id r2) (:id r)) (=> (= (run-done r) true) (= (run-done r2) true)) (<= (mu-f r2) (mu-f r)) (<= (mu-z r2) (mu-z r))
      (= (mu-at mux mf mz mg r) true) (= (mu-at mux mf mz mg r2) true))
  (intros hi hd hf hz h)
  (cases hx (Nat.beq (:id r) mux))
  (case [false] (exact (mu-at-ne mux mf mz mg r2 (Eq.trans (congrArg (fn [n :- Nat] (Nat.beq n mux)) hi) hx))))
  (case [true]
    (have hx2 (= (Nat.beq (:id r2) mux) true)) (exact (Eq.trans (congrArg (fn [n :- Nat] (Nat.beq n mux)) hi) hx))
    (simp only [mu-at hx Bool.not_true Bool.false_or] at h)
    (simp only [mu-at hx2 Bool.not_true Bool.false_or])
    (cases hb (Nat.blt 1 mg))
    (case [true] (simp only [Bool.true_or]))
    (case [false]
      (simp only [hb Bool.false_or Bool.and_eq_true Nat.ble_eq] at h)
      (simp only [Bool.false_or Bool.and_eq_true Nat.ble_eq])
      (exact (And.intro (And.left h)
               (And.intro (hd (And.left (And.right h)))
                 (And.intro (Nat.le_trans hf (And.left (And.right (And.right h))))
                            (Nat.le_trans hz (And.right (And.right (And.right h)))))))))))

(a/theorem l2-measure-row-mono [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow, r2 :- RunRow]
  (=> (= (:id r2) (:id r)) (=> (= (slice-ok r) true) (= (slice-ok r2) true))
      (=> (= (run-done r) true) (= (run-done r2) true)) (<= (mu-f r2) (mu-f r)) (<= (mu-z r2) (mu-z r))
      (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg r2) true))
  (intros hi hs hd hf hz h)
  (simp only [l2-measure-row Bool.and_eq_true] at h)
  (simp only [l2-measure-row Bool.and_eq_true])
  (exact (And.intro (hs (And.left h)) (mu-at-mono mux mf mz mg r r2 hi hd hf hz (And.right h)))))

;; x is untracked: the mode is off, or x is not the tracked id
(a/defn untracked [mux :- Nat, mg :- Nat, x :- Nat] Bool (Bool.or (Nat.blt 1 mg) (Bool.not (Nat.beq x mux))))

(a/theorem mu-at-un [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow]
  (=> (= (untracked mux mg (:id r)) true) (= (mu-at mux mf mz mg r) true))
  (intro h)
  (cases hb (Nat.blt 1 mg))
  (case [true] (simp only [mu-at hb Bool.true_or Bool.or_true]))
  (case [false]
    (simp only [untracked hb Bool.false_or] at h)
    (simp only [mu-at h Bool.true_or])))

;; an alive row is untracked
(a/theorem l2-measure-row-alive-un [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow]
  (=> (= (l2-measure-row mux mf mz mg r) true) (= (run-done r) false) (= (untracked mux mg (:id r)) true))
  (intros h hd)
  (cases hx (Nat.beq (:id r) mux))
  (case [false] (simp only [untracked hx Bool.not_false Bool.or_true]))
  (case [true]
    (cases hb (Nat.blt 1 mg))
    (case [true] (simp only [untracked hb Bool.true_or]))
    (case [false]
      (simp [l2-measure-row mu-at hx hb hd] at h))))

;; ---- the measure under row functions

(a/theorem mu-f-off [r :- RunRow, r2 :- RunRow]
  (=> (= (:finalizers r2) (:finalizers r)) (= (:slice r2) false) (<= (mu-f r2) (mu-f r)))
  (intros hf hs)
  (simp only [mu-f pend hf hs Bool.or_false])
  (cases he (fins-empty (:finalizers r)))
  (all_goals (cases hl (:slice r)))
  (all_goals (simp only [he hl Bool.not_true Bool.not_false Bool.or_true Bool.or_false Bool.true_or Bool.false_or]))
  (all_goals (omega)))

;; mu-f on the raw fields
(a/defn mfv [fs :- (List Finalizer), s :- Bool] Nat (+ (fins-len fs) (if (Bool.or (Bool.not (fins-empty fs)) s) 1 0)))
(a/theorem fe-nil [] (= (fins-empty (List.nil Finalizer)) true) (rfl))
(a/theorem fe-cons [h :- Finalizer, t :- (List Finalizer)] (= (fins-empty (List.cons Finalizer h t)) false) (rfl))
(a/theorem bite-le [b :- Bool] (<= (if b 1 0) 1) (cases b) (all_goals (simp)))
(a/theorem mfv-pop [fs :- (List Finalizer), s :- Bool, s2 :- Bool]
  (=> (=> (= s2 true) (= s true)) (<= (mfv (fins-tail fs) s2) (mfv fs s)))
  (intro hs) (cases fs)
  (case [nil] (cases s) (all_goals (cases s2))
    (all_goals (simp only [mfv fins-tail fins-len fe-nil Bool.not_true Bool.not_false Bool.or_true Bool.or_false Bool.true_or Bool.false_or]))
    (all_goals (try (omega)))
    (have c := (hs (rfl))) (simp at c))
  (case [cons fh ft]
    (have b := (bite-le (Bool.or (Bool.not (fins-empty ft)) s2)))
    (have b2 := (fin-w-pos fh))
    (simp only [mfv fins-tail fins-len fe-cons Bool.not_false Bool.true_or])
    (cases s) (all_goals (simp only [Bool.true_or Bool.or_true Bool.not_false])) (all_goals (omega))))

(a/theorem mu-f-pop [r :- RunRow, r2 :- RunRow]
  (=> (= (:finalizers r2) (fins-tail (:finalizers r))) (=> (= (:slice r2) true) (= (:slice r) true)) (<= (mu-f r2) (mu-f r)))
  (intros hf hs)
  (have e1 (= (mu-f r2) (mfv (:finalizers r2) (:slice r2)))) (rfl)
  (have e2 (= (mu-f r) (mfv (:finalizers r) (:slice r)))) (rfl)
  (rw [e1 e2 hf])
  (exact (mfv-pop (:finalizers r) (:slice r) (:slice r2) hs)))

(a/theorem nat-del-len [z :- Nat, xs :- (List Nat)] (<= (nat-len (nat-del z xs)) (nat-len xs))
  (induction xs)
  (case [nil] (simp only [nat-del nat-len]) (exact (Nat.le_refl 0)))
  (case [cons h t ih]
    (cases hb (Nat.beq h z))
    (all_goals (simp only [nat-del nat-len hb]))
    (omega) (omega)))

(a/theorem wake-done-eq [r :- RunRow] (= (run-done (run-wake r)) (run-done r))
  (cases hp (Nat.beq (:act r) act-parked))
  (case [false] (simp only [run-done run-wake wake-act hp]))
  (case [true]
    (have e (= (:act r) act-parked)) (exact (Nat.eq_of_beq_eq_true hp))
    (simp only [run-done run-wake wake-act hp e])))

(a/theorem done-of-eq [r :- RunRow, r2 :- RunRow] (=> (= (run-done r2) (run-done r)) (= (run-done r) true) (= (run-done r2) true))
  (intros e h) (exact (Eq.trans e h)))
(a/theorem slice-holder-ok-of-eq [r :- RunRow, r2 :- RunRow]
  (=> (= (:slice r2) (:slice r)) (= (run-done r2) (run-done r)) (= (run-unwinding r2) (run-unwinding r))
      (= (slice-ok r) true) (= (slice-ok r2) true))
  (intros e1 e2 e3 h) (simp only [slice-ok e1 e2 e3]) (exact h))

(a/theorem run-wake-l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow]
  (=> (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (run-wake r)) true))
  (intro h)
  (exact (l2-measure-row-mono mux mf mz mg r (run-wake r) (rfl) (slice-holder-ok-of-eq r (run-wake r) (rfl) (wake-done-eq r) (rfl))
           (done-of-eq r (run-wake r) (wake-done-eq r)) (Nat.le_refl _) (Nat.le_refl _) h)))

(a/theorem run-complete-row-l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow]
  (=> (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (run-complete-row r)) true))
  (intro h)
  (have s (forall [hs :- (= (slice-ok r) true)] (= (slice-ok (run-complete-row r)) true)))
  (intro hs) (simp only [slice-ok run-complete-row Bool.not_false Bool.true_or])
  (have d (forall [hd :- (= (run-done r) true)] (= (run-done (run-complete-row r)) true)))
  (intro hd) (simp only [run-done run-complete-row act-done Nat.beq_refl])
  (exact (l2-measure-row-mono mux mf mz mg r (run-complete-row r) (rfl) s d (mu-f-off r (run-complete-row r) (rfl) (rfl)) (Nat.le_refl _) h)))

(a/theorem run-cancel-row-l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow]
  (=> (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (run-cancel-row r)) true))
  (intro h)
  (have s (forall [hs :- (= (slice-ok r) true)] (= (slice-ok (run-cancel-row r)) true)))
  (intro hs) (simp only [slice-ok run-cancel-row run-unwinding mode-unwinding Nat.beq_refl Bool.or_true])
  (have d (forall [hd :- (= (run-done r) true)] (= (run-done (run-cancel-row r)) true)))
  (intro hd) (simp only [run-done run-cancel-row act-done Nat.beq_refl])
  (exact (l2-measure-row-mono mux mf mz mg r (run-cancel-row r) (rfl) s d (Nat.le_refl _) (Nat.le_refl _) h)))

(a/theorem run-unres-l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, z :- Nat, r :- RunRow]
  (=> (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (run-unres z r)) true))
  (intro h)
  (exact (l2-measure-row-mono mux mf mz mg r (run-unres z r) (rfl) (fn [hs :- (= (slice-ok r) true)] hs) (fn [hd :- (= (run-done r) true)] hd)
           (Nat.le_refl _) (nat-del-len z (:resources r)) h)))

(a/theorem run-fin-pop-l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow]
  (=> (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (run-fin-pop r)) true))
  (intro h)
  (exact (l2-measure-row-mono mux mf mz mg r (run-fin-pop r) (rfl) (fn [hs :- (= (slice-ok r) true)] hs) (fn [hd :- (= (run-done r) true)] hd)
           (mu-f-pop r (run-fin-pop r) (rfl) (fn [q :- (= (:slice r) true)] q)) (Nat.le_refl _) h)))

;; C1: `finally-exit` replaces the head region by a running clause (weight 2 -> 1)
(a/theorem mfv-exit [ei :- Nat, fs :- (List Finalizer), s :- Bool]
  (<= (mfv (fins-exit (active-region ei (empty-finalizer-body ei)) fs) s) (mfv fs s))
  (cases fs)
  (case [nil] (simp only [fins-exit]) (exact (Nat.le_refl _)))
  (case [cons fh ft]
    (have b2 := (fin-w-pos fh))
    (have m1 (= (fin-w (active-region ei (empty-finalizer-body ei))) 1)) (rfl)
    (simp only [mfv fins-exit fins-len fe-cons m1])
    (omega)))
(a/theorem run-fin-exit-l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow]
  (=> (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (run-fin-exit r)) true))
  (intro h)
  (have e1 (= (mu-f (run-fin-exit r)) (mfv (fins-exit (active-region (:effect-index r) (empty-finalizer-body (:effect-index r))) (:finalizers r)) (:slice r)))) (rfl)
  (have e2 (= (mu-f r) (mfv (:finalizers r) (:slice r)))) (rfl)
  (have le (<= (mu-f (run-fin-exit r)) (mu-f r))) (rw [e1 e2]) (exact (mfv-exit (:effect-index r) (:finalizers r) (:slice r)))
  (exact (l2-measure-row-mono mux mf mz mg r (run-fin-exit r) (rfl) (fn [hs :- (= (slice-ok r) true)] hs) (fn [hd :- (= (run-done r) true)] hd)
           le (Nat.le_refl _) h)))

(a/theorem run-fin-pop-end-l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow]
  (=> (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (run-fin-pop-end r)) true))
  (intro h)
  (have s (forall [hs :- (= (slice-ok r) true)] (= (slice-ok (run-fin-pop-end r)) true)))
  (intro hs) (simp only [slice-ok run-fin-pop-end Bool.not_false Bool.true_or])
  (exact (l2-measure-row-mono mux mf mz mg r (run-fin-pop-end r) (rfl) s (fn [hd :- (= (run-done r) true)] hd)
           (mu-f-pop r (run-fin-pop-end r) (rfl) (fn [q :- (= (:slice (run-fin-pop-end r)) true)] (Bool.noConfusion q))) (Nat.le_refl _) h)))

;; Z#77 T28: a retired run loses its finalizers and its slice (weight 0)
(a/theorem run-drop-fins-l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, r :- RunRow]
  (=> (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (run-drop-fins r)) true))
  (intro h)
  (have s (forall [hs :- (= (slice-ok r) true)] (= (slice-ok (run-drop-fins r)) true)))
  (intro hs) (simp only [slice-ok run-drop-fins Bool.not_false Bool.true_or])
  (have e (= (mu-f (run-drop-fins r)) 0)) (rfl)
  (have le (<= (mu-f (run-drop-fins r)) (mu-f r))) (rw [e]) (exact (Nat.zero_le _))
  (exact (l2-measure-row-mono mux mf mz mg r (run-drop-fins r) (rfl) s (fn [hd :- (= (run-done r) true)] hd) le (Nat.le_refl _) h)))

;; ===========================================================================
;; Part C. The bundle under the primitive edits
;; ===========================================================================

(a/theorem l2-measure-rest-next [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, v :- Nat]
  (=> (= (l2-measure-rest mux mf mz mg w) true) (<= (:next-id w) v) (= (l2-measure-rest mux mf mz mg (set-next-id w v)) true))
  (intros h hv)
  (have p := (l2-measure-rest-parts mux mf mz mg w h))
  (exact (l2-measure-rest-mk mux mf mz mg (set-next-id w v) (Nat.lt_of_lt_of_le (And.left p) hv) (And.right p))))
(a/theorem l2-measure-rest-bump [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World]
  (=> (= (l2-measure-rest mux mf mz mg w) true) (= (l2-measure-rest mux mf mz mg (bump w)) true))
  (intro h) (simp only [bump]) (exact (l2-measure-rest-next mux mf mz mg w (+ (:next-id w) 1) h (Nat.le_succ (:next-id w)))))


;; a run edit by a row function that keeps the row predicate
(a/theorem l2-measure-run-upd [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, x :- Nat, f :- (=> RunRow RunRow),
                       hf :- (forall [r :- RunRow] (= (run-id (f r)) (run-id r))),
                       hk :- (forall [r :- RunRow] (=> (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (f r)) true)))]
  (=> (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (run-upd w x f)) true))
  (intro h)
  (have p := (l2-measure-rest-parts mux mf mz mg w (l2-measure-rest-of mux mf mz mg w h)))
  (have q (= (tbl-all (l2-measure-row mux mf mz mg) (tbl-upd run-id x f (:runs w))) true))
  (exact (tbl-all-upd RunRow run-id x f (l2-measure-row mux mf mz mg) (l2-measure-row mux mf mz mg)
           (fn [r :- RunRow, a1 :- (= (l2-measure-row mux mf mz mg r) true), a2 :- (= (Nat.beq (run-id r) x) true)] (hk r a1))
           (fn [r :- RunRow, a1 :- (= (l2-measure-row mux mf mz mg r) true), a2 :- (= (Nat.beq (run-id r) x) false)] a1)
           (:runs w) (And.right p)))
  (have r1 (= (l2-measure-rest mux mf mz mg (run-upd w x f)) true))
  (exact (l2-measure-rest-mk mux mf mz mg (run-upd w x f) (And.left p) q))
  (exact (l2-measure-intro mux mf mz mg _ (well-formed-run-upd w x f hf (l2-measure-well-formed mux mf mz mg w h)) r1)))

;; a run edit of an untracked id by a row function that keeps slice-ok
(a/theorem l2-measure-run-upd-ne [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, x :- Nat, f :- (=> RunRow RunRow),
                          hf :- (forall [r :- RunRow] (= (run-id (f r)) (run-id r))),
                          hne :- (= (untracked mux mg x) true),
                          hs :- (forall [r :- RunRow] (=> (= (slice-ok r) true) (= (slice-ok (f r)) true)))]
  (=> (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (run-upd w x f)) true))
  (intro h)
  (have p := (l2-measure-rest-parts mux mf mz mg w (l2-measure-rest-of mux mf mz mg w h)))
  (have hin (forall [r :- RunRow] (=> (= (l2-measure-row mux mf mz mg r) true) (= (Nat.beq (run-id r) x) true) (= (l2-measure-row mux mf mz mg (f r)) true))))
  (intros r a1 a2)
  (have ex (= (:id (f r)) x)) (exact (Eq.trans (hf r) (Nat.eq_of_beq_eq_true a2)))
  (have u (= (untracked mux mg (:id (f r))) true)) (rw [ex]) (exact hne)
  (simp only [l2-measure-row Bool.and_eq_true] at a1)
  (simp only [l2-measure-row Bool.and_eq_true])
  (exact (And.intro (hs r (And.left a1)) (mu-at-un mux mf mz mg (f r) u)))
  (have q (= (tbl-all (l2-measure-row mux mf mz mg) (tbl-upd run-id x f (:runs w))) true))
  (exact (tbl-all-upd RunRow run-id x f (l2-measure-row mux mf mz mg) (l2-measure-row mux mf mz mg) hin
           (fn [r :- RunRow, a1 :- (= (l2-measure-row mux mf mz mg r) true), a2 :- (= (Nat.beq (run-id r) x) false)] a1)
           (:runs w) (And.right p)))
  (have r1 (= (l2-measure-rest mux mf mz mg (run-upd w x f)) true))
  (exact (l2-measure-rest-mk mux mf mz mg (run-upd w x f) (And.left p) q))
  (exact (l2-measure-intro mux mf mz mg _ (well-formed-run-upd w x f hf (l2-measure-well-formed mux mf mz mg w h)) r1)))

;; a run edit of the rows with id x, all of which satisfy Q
(a/theorem l2-measure-run-upd-q [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, x :- Nat, f :- (=> RunRow RunRow),
                         hf :- (forall [r :- RunRow] (= (run-id (f r)) (run-id r))),
                         Q :- (=> RunRow Bool), hq :- (= (tbl-all (same-id-then run-id x Q) (:runs w)) true),
                         hk :- (forall [r :- RunRow] (=> (= (Q r) true) (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (f r)) true)))]
  (=> (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (run-upd w x f)) true))
  (intro h)
  (have p := (l2-measure-rest-parts mux mf mz mg w (l2-measure-rest-of mux mf mz mg w h)))
  (have hin (forall [r :- RunRow] (=> (= (l2-measure-row mux mf mz mg r) true) (= (same-id-then run-id x Q r) true) (= (Nat.beq (run-id r) x) true)
                                      (= (l2-measure-row mux mf mz mg (f r)) true))))
  (intros r a1 a2 a3)
  (simp only [same-id-then a3 Bool.not_true Bool.false_or] at a2)
  (exact (hk r a2 a1))
  (have q (= (tbl-all (l2-measure-row mux mf mz mg) (tbl-upd run-id x f (:runs w))) true))
  (exact (all-upd2 RunRow run-id x f (l2-measure-row mux mf mz mg) (same-id-then run-id x Q) (l2-measure-row mux mf mz mg) hin
           (fn [r :- RunRow, a1 :- (= (l2-measure-row mux mf mz mg r) true), a2 :- (= (same-id-then run-id x Q r) true), a3 :- (= (Nat.beq (run-id r) x) false)] a1)
           (:runs w) (And.right p) hq))
  (have r1 (= (l2-measure-rest mux mf mz mg (run-upd w x f)) true))
  (exact (l2-measure-rest-mk mux mf mz mg (run-upd w x f) (And.left p) q))
  (exact (l2-measure-intro mux mf mz mg _ (well-formed-run-upd w x f hf (l2-measure-well-formed mux mf mz mg w h)) r1)))

;; a fresh run row (id next-id, which is not mux) that satisfies slice-ok
(a/theorem l2-measure-run-ins [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, r :- RunRow, hs :- (= (slice-ok r) true)]
  (=> (= (run-id r) (:next-id w)) (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (bump (run-ins w r))) true))
  (intros hr h)
  (have p := (l2-measure-rest-parts mux mf mz mg w (l2-measure-rest-of mux mf mz mg w h)))
  (have hn (= (Nat.beq (:id r) mux) false))
  (have e (= (:id r) (:next-id w))) (exact hr)
  (have l := (And.left p))
  (cases hb (Nat.beq (:id r) mux))
  (case [false] (rfl))
  (case [true] (have q := (Nat.eq_of_beq_eq_true hb)) (omega))
  (have hrow (= (l2-measure-row mux mf mz mg r) true)) (simp only [l2-measure-row hs (mu-at-ne mux mf mz mg r hn) Bool.and_self])
  (have r0 (= (l2-measure-rest mux mf mz mg (run-ins w r)) true))
  (have q (= (tbl-all (l2-measure-row mux mf mz mg) (List.cons RunRow r (:runs w))) true))
  (simp only [tbl-all hrow (And.right p) Bool.and_self])
  (exact (l2-measure-rest-mk mux mf mz mg (run-ins w r) (And.left p) q))
  (exact (l2-measure-intro mux mf mz mg _ (well-formed-run-ins-fresh w r hr (l2-measure-well-formed mux mf mz mg w h)) (l2-measure-rest-bump mux mf mz mg _ r0))))

(a/theorem l2-measure-rest-run-del [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, x :- Nat]
  (=> (= (l2-measure-rest mux mf mz mg w) true) (= (l2-measure-rest mux mf mz mg (run-del w x)) true))
  (intro h)
  (have p := (l2-measure-rest-parts mux mf mz mg w h))
  (exact (l2-measure-rest-mk mux mf mz mg (run-del w x) (And.left p)
             (tbl-all-del RunRow run-id x (l2-measure-row mux mf mz mg) (l2-measure-row mux mf mz mg)
               (fn [r :- RunRow, a1 :- (= (l2-measure-row mux mf mz mg r) true), a2 :- (= (Nat.beq (run-id r) x) false)] a1)
               (:runs w) (And.right p)))))

(a/theorem l2-measure-rest-filter [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, K :- (=> Nat Bool)]
  (=> (= (l2-measure-rest mux mf mz mg w) true) (= (l2-measure-rest mux mf mz mg (filter-world K w)) true))
  (intro h)
  (have p := (l2-measure-rest-parts mux mf mz mg w h))
  (exact (l2-measure-rest-mk mux mf mz mg (filter-world K w) (And.left p)
           (tbl-all-keep-same RunRow K run-id (l2-measure-row mux mf mz mg) (:runs w) (And.right p)))))

;; ---- facts for the run edits that may raise the measure (they touch an alive run, or a
;; cleanup-ready one)

(a/theorem l2-measure-row-mem [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, r :- RunRow]
  (=> (= (l2-measure mux mf mz mg w) true) (List.Mem r (:runs w)) (= (l2-measure-row mux mf mz mg r) true))
  (intros h hm)
  (exact (tbl-all-mem RunRow (l2-measure-row mux mf mz mg) r (:runs w) (And.right (l2-measure-rest-parts mux mf mz mg w (l2-measure-rest-of mux mf mz mg w h))) hm)))
(a/theorem l2-measure-un-alive [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, r :- RunRow]
  (=> (List.Mem r (:runs w)) (= (run-done r) false) (= (l2-measure mux mf mz mg w) true) (= (untracked mux mg (:id r)) true))
  (intros hm hd h) (exact (l2-measure-row-alive-un mux mf mz mg r (l2-measure-row-mem mux mf mz mg w r h hm) hd)))
(a/theorem slice-holder-ok-slice-done [r :- RunRow]
  (=> (= (slice-ok r) true) (= (:slice r) true) (= (run-unwinding r) false) (= (run-done r) false))
  (intros h hs hu)
  (simp only [slice-ok hs hu Bool.not_true Bool.false_or Bool.or_false] at h)
  (cases hd (run-done r)) (case [false] (rfl)) (case [true] (simp [hd] at h)))
(a/theorem l2-measure-un-slice [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, r :- RunRow]
  (=> (List.Mem r (:runs w)) (= (:slice r) true) (= (run-unwinding r) false) (= (l2-measure mux mf mz mg w) true)
      (= (untracked mux mg (:id r)) true))
  (intros hm hs hu h)
  (have row := (l2-measure-row-mem mux mf mz mg w r h hm))
  (have so (= (slice-ok r) true)) (simp only [l2-measure-row Bool.and_eq_true] at row) (exact (And.left row))
  (exact (l2-measure-un-alive mux mf mz mg w r hm (slice-holder-ok-slice-done r so hs hu) h)))
(a/theorem normal-not-done [r :- RunRow] (=> (= (run-normal r) true) (= (run-done r) false))
  (intro h) (simp only [run-normal run-alive Bool.and_eq_true] at h)
  (cases hd (run-done r)) (case [false] (rfl)) (case [true] (simp only [run-done] at hd) (simp [hd] at h)))

(a/theorem run-arm-slice-holder-ok [n :- Nat] (forall [r :- RunRow] (=> (= (slice-ok r) true) (= (slice-ok (run-arm n r)) true)))
  (intros r h) (exact h))
(a/theorem run-fin-push-slice-holder-ok [fz :- Finalizer] (forall [r :- RunRow] (=> (= (slice-ok r) true) (= (slice-ok (run-fin-push fz r)) true)))
  (intros r h) (exact h))
(a/theorem run-park-row-slice-holder-ok [] (forall [r :- RunRow] (=> (= (slice-ok r) true) (= (slice-ok (run-park-row r)) true)))
  (intros r h) (simp only [slice-ok run-park-row Bool.not_false Bool.true_or]))
(a/theorem run-tick-park-slice-holder-ok [] (forall [r :- RunRow] (=> (= (slice-ok r) true) (= (slice-ok (run-tick-park r)) true)))
  (intros r h) (simp only [slice-ok run-tick-park Bool.not_false Bool.true_or]))

;; the scheduling choice gives the slice to an alive run, `finalize` to a cleanup-ready one
(a/defn q-alive [r :- RunRow] Bool (Bool.not (run-done r)))
(a/defn q-cleanup [r :- RunRow] Bool (Bool.and (run-unwinding r) (Bool.not (fins-empty (:finalizers r)))))
(a/theorem enter-alive-l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat]
  (forall [r :- RunRow] (=> (= (q-alive r) true) (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (run-enter-row r)) true)))
  (intros r hq h)
  (have hd (= (run-done r) false)) (exact (bnot-true _ hq))
  (have u := (l2-measure-row-alive-un mux mf mz mg r h hd))
  (have so (= (slice-ok (run-enter-row r)) true)) (simp only [slice-ok run-enter-row run-done] at hd) (simp only [slice-ok run-enter-row run-done hd Bool.not_false Bool.true_or Bool.or_true])
  (simp only [l2-measure-row so Bool.true_and]) (exact (mu-at-un mux mf mz mg (run-enter-row r) u)))
(a/theorem enter-cleanup-l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat]
  (forall [r :- RunRow] (=> (= (q-cleanup r) true) (= (l2-measure-row mux mf mz mg r) true) (= (l2-measure-row mux mf mz mg (run-enter-row r)) true)))
  (intros r hq h)
  (simp only [q-cleanup Bool.and_eq_true] at hq)
  (have so (forall [hs :- (= (slice-ok r) true)] (= (slice-ok (run-enter-row r)) true)))
  (intro hs) (have u2 (= (run-unwinding (run-enter-row r)) true)) (exact (And.left hq)) (simp only [slice-ok u2 Bool.or_true])
  (have e (= (fins-empty (:finalizers r)) false)) (exact (bnot-true _ (And.right hq)))
  (have fl (<= (mu-f (run-enter-row r)) (mu-f r)))
  (have e1 (= (mu-f (run-enter-row r)) (mfv (:finalizers r) true))) (rfl)
  (have e2 (= (mu-f r) (mfv (:finalizers r) (:slice r)))) (rfl)
  (rw [e1 e2]) (simp only [mfv e Bool.not_false Bool.true_or]) (exact (Nat.le_refl _))
  (exact (l2-measure-row-mono mux mf mz mg r (run-enter-row r) (rfl) so (fn [hd :- (= (run-done r) true)] hd) fl (Nat.le_refl _) h)))
(a/theorem t-schedule-q [w :- World, r :- RunRow] (=> (= (schedule-ok w r) true) (= (q-alive r) true))
  (intro h) (simp only [schedule-ok Bool.and_eq_true] at h)
  (have e (= (:act r) act-active)) (exact (Nat.eq_of_beq_eq_true (And.left h)))
  (simp only [q-alive run-done e act-active act-done]))
(a/theorem cleanup-q [w :- World, r :- RunRow] (=> (= (cleanup-ready w r) true) (= (q-cleanup r) true))
  (intro h) (simp only [cleanup-ready Bool.and_eq_true] at h)
  (simp only [q-cleanup Bool.and_eq_true]) (exact (And.intro (And.left (And.right h)) (And.left (And.right (And.right h))))))
(a/theorem found-uniq [w :- World, rid :- Nat, r :- RunRow, Q :- (=> RunRow Bool)]
  (=> (= (well-formed w) true) (= (run-find w rid) (Option.some RunRow r)) (= (Q r) true)
      (= (tbl-all (same-id-then run-id rid Q) (:runs w)) true))
  (intros h hf hq)
  (have hm := (tbl-find-mem RunRow run-id rid r (:runs w) hf))
  (have e := (tbl-find-id RunRow run-id rid r (:runs w) hf))
  (have u := (uniq-all RunRow run-id Q r (:runs w) (lit-runs-nodup w h) hm hq))
  (rw [e] at u) (exact u))

;; ===========================================================================
;; Part D. The bundle copy over the raw step and the normalization
;; ===========================================================================

(def MB (mk-bundle 'l2-measure '[mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat] "l2-measure-"
          {'well-formed-run-upd ['(fn [q :- RunRow, hq :- (= (l2-measure-row mux mf mz mg q) true)] hq) 4]
           'well-formed-run-ins-fresh ['(Eq.refl true) 2]}))
;; row functions that cannot raise the measure, with the lemma (it takes the bundle parameters)
(def ^:private mb-fns '{run-wake run-wake-l2-measure run-complete-row run-complete-row-l2-measure run-cancel-row run-cancel-row-l2-measure
                        run-unres run-unres-l2-measure run-fin-pop run-fin-pop-l2-measure run-fin-exit run-fin-exit-l2-measure run-fin-pop-end run-fin-pop-end-l2-measure
                        run-drop-fins run-drop-fins-l2-measure})
(swap! (:renames MB) merge
       '{well-formed-parts l2-measure-parts well-formed-run-upd l2-measure-run-upd well-formed-run-ins-fresh l2-measure-run-ins})

(defpart MB :reads '[next-id runs])
(frames/frame-theorem! 'l2-measure-rest-mark-edge 'l2-measure-rest 'well-formed-mark-edge)
(frames/frame-theorem! 'l2-measure-rest-unmark-edge 'l2-measure-rest 'well-formed-unmark-edge)
(frames/frame-theorem! 'l2-measure-rest-remove-edge 'l2-measure-rest 'well-formed-remove-edge)
(doseq [o '[well-formed-source-ins-fresh well-formed-fork-ins-fresh well-formed-resource-ins-fresh well-formed-scope-ins-fresh well-formed-comp-ins-fresh well-formed-act-ins-fresh well-formed-task-ins-fresh]]
  (prim! MB o (list 'l2-measure-rest-bump 'mux 'mf 'mz 'mg (list (symbol (str/replace (subs (name o) 12) "-fresh" "")) 'w 'r)
                    (list 'Eq.trans '(rfl) 'R))))
(prim! MB 'well-formed-bump '(l2-measure-rest-bump mux mf mz mg w R))
(prim! MB 'well-formed-insert-edge-fresh '(l2-measure-rest-bump mux mf mz mg (insert-edge w (edge-set-id (:next-id w) e)) (Eq.trans (rfl) R)))
(prim! MB 'well-formed-run-del '(l2-measure-rest-run-del mux mf mz mg w x R))
(prim! MB 'well-formed-filter-world '(l2-measure-rest-filter mux mf mz mg w K R))

;; l2-measure on the generic tree (spindel.pres.tree): its table. Its own proofs follow.
(defn- mb-lemma [F]   ; the row function's lemma, at the bundle's parameters
  (concat (list (mb-fns (if (seq? F) (first F) F)) 'mux 'mf 'mz 'mg) (when (seq? F) (repeat (count (rest F)) '_))))
(tree/part! MB
  :over '{well-formed-t-finally-enter l2-measure-t-finally-enter
          well-formed-park-if         l2-measure-park-if
          well-formed-t6-await              l2-measure-t6-await
          well-formed-t-take          l2-measure-t-take
          well-formed-arm-park        l2-measure-arm-park
          well-formed-t17-arm             l2-measure-t17-arm
          well-formed-t-schedule           l2-measure-t-schedule
          well-formed-t-finalize      l2-measure-t-finalize}
  ;; ---- sites: a run edit by a row function that cannot raise the measure, by its lemma; the
  ;; take's park is on an untracked run
  :sites (merge (tree/row-sites 'well-formed-run-upd mb-fns (fn [F] (list 'l2-measure-run-upd 'mux 'mf 'mz 'mg 'w 'x F 'hf (mb-lemma F) 'h0)))
                '{[well-formed-run-upd run-tick-park] (l2-measure-run-upd-ne mux mf mz mg w x run-tick-park hf h0 run-tick-park-slice-holder-ok h1)})
  ;; ---- facts from the path: the parking run is not the tracked one
  :ctx '{well-formed-park-if                   [(= (untracked mux mg rid) true)]
         well-formed-arm-park                  [(= (untracked mux mg (:id r)) true)]
         [well-formed-run-upd run-tick-park]   [(= (untracked mux mg x) true)]
         well-formed-t17-arm                       [(= (arm-refused w st) false)]}
  :own '{well-formed-await-post [hne (= (untracked mux mg rid) true)]
         well-formed-await-raw  [hne (= (untracked mux mg (:id r)) true)]
         well-formed-take-park  [hne (= (untracked mux mg (:id r)) true)]}
  :pass '{well-formed-await-post {well-formed-park-if [hne]}
          well-formed-await-raw  {well-formed-await-post [hne]}
          well-formed-take-park  {[well-formed-run-upd run-tick-park] [hne]}
          well-formed-transition-arm   {well-formed-t17-arm [hc]}})                         ; T17's guard: the run's finally is not shut

;; finally-enter: a normal run
(a/theorem l2-measure-t-finally-enter [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, st :- Nat]
  (=> (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (:world (t-finally-enter w st))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-finally-enter ht refuse]) (exact h)
  (cases hg (region-open-ok r))
  (simp only [t-finally-enter ht hg refuse]) (exact h)
  (simp only [t-finally-enter ht hg accept])
  (exact (l2-measure-run-upd-ne mux mf mz mg w (:id r) (run-fin-push (open-region (:effect-index r))) (run-fin-push-id _)
           (l2-measure-un-alive mux mf mz mg w r (And.left (tok-facts w st r ht)) (normal-not-done r (region-open-normal r hg)) h)
           (run-fin-push-slice-holder-ok (open-region (:effect-index r))) h)))

;; T6 parks its (normal) token run; take parks it as well
(a/theorem l2-measure-park-if [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, a :- Nat, rid :- Nat,
                       hne :- (= (untracked mux mg rid) true)]
  (=> (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (park-if w a rid)) true))
  (intro h)
  (cases ha (act-has w a))
  (simp only [park-if ha]) (exact h)
  (simp only [park-if ha]) (exact (l2-measure-run-upd-ne mux mf mz mg w rid run-park-row run-park-row-id hne run-park-row-slice-holder-ok h)))
(tree/restate! MB '[well-formed-await-raw])
(a/theorem l2-measure-t6-await [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, st :- Nat, ds :- (List Nat), mode :- Nat, k :- Nat,
                  fresh :- Nat, mine :- (List Nat)]
  (=> (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (:world (t6-await w st ds mode k fresh mine))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t6-await ht refuse]) (exact h)
  (cases hg (Bool.and (await-ok w r ds mode fresh) (:ok (await-acc w r ds mode k mine))))
  (simp only [t6-await ht hg refuse]) (exact h)
  (simp only [t6-await ht hg accept])
  (have hn (= (run-normal r) true)) (simp only [await-ok Bool.and_eq_true] at hg) (exact (And.left (And.right (And.left hg))))
  (exact (l2-measure-await-raw mux mf mz mg w r ds mode k mine
           (l2-measure-un-alive mux mf mz mg w r (And.left (tok-facts w st r ht)) (normal-not-done r hn) h) h)))
(tree/restate! MB '[well-formed-take-park well-formed-take-now])
(a/theorem l2-measure-t-take [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, st :- Nat, x :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (:world (t-take w st x k fresh))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-take ht refuse]) (exact h)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-take ht hs refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (takeable s))))
  (simp only [t-take ht hs hg refuse]) (exact h)
  (cases hv (take-ready w r s))
  (simp only [t-take ht hs hg hv accept])
  (have hn (= (run-normal r) true)) (simp only [Bool.and_eq_true] at hg) (exact (And.left (And.right hg)))
  (exact (l2-measure-take-park mux mf mz mg w r x k (l2-measure-un-alive mux mf mz mg w r (And.left (tok-facts w st r ht)) (normal-not-done r hn) h) h))
  (simp only [t-take ht hs hg hv accept]) (exact (l2-measure-take-now mux mf mz mg w r x h)))

;; T17 arm (Z#55): the resource on the (normal, untracked) token run, then its park (take-park)
(tree/restate! MB '[well-formed-take-park well-formed-resource-ins-fresh])
(a/theorem l2-measure-arm-park [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, r :- RunRow, kind :- Nat, k :- Nat,
                        hne :- (= (untracked mux mg (:id r)) true)]
  (=> (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (arm-park w r kind k)) true))
  (intro h)
  (have h1 (= (l2-measure mux mf mz mg (arm-raw w r kind)) true))
  (simp only [arm-raw])
  (exact (l2-measure-run-upd-ne mux mf mz mg _ (:id r) (run-arm (:next-id w)) (run-arm-run-id _) hne (run-arm-slice-holder-ok (:next-id w))
           (l2-measure-resource-ins-fresh mux mf mz mg w (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed) (rfl) h)))
  (simp only [arm-park])
  (exact (l2-measure-take-park mux mf mz mg _ (run-arm (:next-id w) r) (:next-id w) k hne h1)))
(a/theorem l2-measure-t17-arm [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, st :- Nat, kind :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (arm-refused w st) false) (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (:world (t17-arm w st kind k fresh))) true))
  (intros hc h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t17-arm ht refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (arm-allowed w r kind))))
  (simp only [t17-arm ht hg refuse]) (exact h)
  (have hn (= (run-normal r) true)) (simp only [Bool.and_eq_true] at hg) (exact (And.left (And.right hg)))
  (simp only [t17-arm ht hg accept])
  (have h2 := (arm-pub-frame (l2-measure mux mf mz mg) (fn [w2 :- World, v :- (List PubRow)] (Eq.refl (l2-measure mux mf mz mg w2))) w kind (:next-id w) h))
  (exact (l2-measure-arm-park mux mf mz mg (arm-pub w kind (:next-id w)) r kind k (l2-measure-un-alive mux mf mz mg (arm-pub w kind (:next-id w)) r (And.left (tok-facts w st r ht)) (normal-not-done r hn) h2) h2)))

;; the scheduling choice (an alive run) and finalize (a cleanup-ready run) give the slice
(a/theorem l2-measure-t-schedule [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, rid :- Nat]
  (=> (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (:world (t-schedule w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-schedule hf refuse]) (exact h)
  (cases hg (schedule-ok w r))
  (simp only [t-schedule hf hg refuse]) (exact h)
  (simp only [t-schedule hf hg accept])
  (exact (l2-measure-run-upd-q mux mf mz mg w rid run-enter-row run-enter-row-id q-alive
           (found-uniq w rid r q-alive (l2-measure-well-formed mux mf mz mg w h) hf (t-schedule-q w r hg)) (enter-alive-l2-measure mux mf mz mg) h)))
(a/theorem l2-measure-t-finalize [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, rid :- Nat]
  (=> (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (:world (t-finalize w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-finalize hf refuse]) (exact h)
  (cases hg (cleanup-ready w r))
  (simp only [t-finalize hf hg refuse]) (exact h)
  (simp only [t-finalize hf hg accept])
  (exact (l2-measure-run-upd-q mux mf mz mg w rid run-enter-row run-enter-row-id q-cleanup
           (found-uniq w rid r q-cleanup (l2-measure-well-formed mux mf mz mg w h) hf (cleanup-q w r hg)) (enter-cleanup-l2-measure mux mf mz mg) h)))

(tree/restate! MB '[well-formed-raw well-formed-normalize])

;; ---- Rule R and the step

(a/theorem l2-measure-rule-r-round [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World]
  (=> (= (l2-measure mux mf mz mg w) true) (= (filter-safe (normalize w)) true) (= (l2-measure mux mf mz mg (rule-r-round w)) true))
  (intros h hf)
  (simp only [rule-r-round])
  (rw [rule-r-filter-eq])
  (exact (l2-measure-filter-world mux mf mz mg _ (keep-fn (normalize w)) (l2-measure-normalize mux mf mz mg w h) hf)))

(a/theorem l2-measure-rule-r-loop [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, fuel :- (List Nat)]
  (forall [w0 :- World] (=> (= (l2-measure mux mf mz mg w0) true) (= (rounds-safe-loop fuel w0) true) (= (l2-measure mux mf mz mg (rule-r-loop fuel (rule-r-round w0))) true)))
  (induction fuel)
  (case [nil] (intros w0 h hs) (simp only [rounds-safe-loop] at hs) (simp only [rule-r-loop]) (exact (l2-measure-rule-r-round mux mf mz mg w0 h hs)))
  (case [cons x f ih]
    (intros w0 h hs)
    (simp only [rounds-safe-loop Bool.and_eq_true] at hs)
    (have h1 := (l2-measure-rule-r-round mux mf mz mg w0 h (And.left hs)))
    (cases ho (no-orphans (rule-r-round w0)))
    (case [false] (simp only [ho] at hs) (simp only [rule-r-loop ho]) (exact (ih (rule-r-round w0) h1 (And.right hs))))
    (case [true] (simp only [rule-r-loop ho]) (exact h1))))

(a/theorem l2-measure-rule-r [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World]
  (=> (= (l2-measure mux mf mz mg w) true) (= (rule-r-safe w) true) (= (l2-measure mux mf mz mg (rule-r w)) true))
  (intros h hs) (simp only [rule-r-safe] at hs) (simp only [rule-r]) (exact (l2-measure-rule-r-loop mux mf mz mg (rule-r-fuel w) w h hs)))

(a/theorem step-l2-measure [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, it :- Item]
  (=> (= (l2-measure mux mf mz mg w) true) (= (rule-r-safe (:world (raw w it))) true) (= (l2-measure mux mf mz mg (:world (world-step w it))) true))
  (intros h hs)
  (cases ha (:accepted (raw w it)))
  (case [false] (have e1 := (step-refuse w it ha)) (simp only [e1 refuse]) (exact h))
  (case [true] (have e2 := (step-accepted w it ha)) (rw [e2]) (exact (l2-measure-rule-r mux mf mz mg (:world (raw w it)) (l2-measure-raw mux mf mz mg w it h) hs))))

;; Theorem: the bundle (in each mode) is preserved by every step
(a/theorem step-l2-measure-total [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, it :- Item]
  (=> (= (chain-start w) true) (= (l2-measure mux mf mz mg w) true) (= (l2-measure mux mf mz mg (:world (world-step w it))) true))
  (intros h hb) (exact (step-l2-measure mux mf mz mg w it hb (step-rule-r-safe w it h))))

;; the bundle after an accepted transition outcome carries over to the step's world (the loser cancel,
;; then Rule R)
(a/theorem l2-measure-step-of-transition [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, w :- World, it :- Item]
  (=> (= (host-item it) false) (= (chain-start w) true) (= (:accepted (transition w it)) true) (= (l2-measure mux mf mz mg (:world (transition w it))) true)
      (= (l2-measure mux mf mz mg (:world (world-step w it))) true))
  (intros hh h ha hb)
  (have eg := (host-guarded-transition-non-host w it hh))
  (have a2 (= (:accepted (raw w it)) true)) (simp only [raw then-cancel-losers eg ha accept])
  (have e1 (= (:world (raw w it)) (cancel-losers w (:world (transition w it))))) (simp only [raw then-cancel-losers eg ha accept])
  (have e2 := (step-accepted w it a2))
  (rw [e2])
  (have hr (= (l2-measure mux mf mz mg (:world (raw w it))) true)) (rw [e1]) (exact (l2-measure-cancel-losers mux mf mz mg w _ hb))
  (exact (l2-measure-rule-r mux mf mz mg _ hr (step-rule-r-safe w it h))))

(a/theorem slice-holder-ok-empty [] (= (slice-holder-ok empty-world) true) (rfl))

;; Theorem: slice-ok for every run is invariant (a completed run never holds the slice)
(a/theorem step-slice-holder-ok [w :- World, it :- Item]
  (=> (= (chain-start w) true) (= (slice-holder-ok w) true) (= (slice-holder-ok (:world (world-step w it))) true))
  (intros h hs) (exact (step-l2-measure-total 0 0 0 2 w it h hs)))

;; ===========================================================================
;; Part E. L2: the measure lemmas
;; ===========================================================================

(a/defn mu-bound [mf :- Nat, mz :- Nat, r :- RunRow] Bool
  (Bool.and (run-done r) (Bool.and (Nat.ble (mu-f r) mf) (Nat.ble (mu-z r) mz))))

(a/theorem l2-measure-row-track [x :- Nat, mf :- Nat, mz :- Nat, q :- RunRow]
  (=> (= (l2-measure-row x mf mz 0 q) true) (= (:id q) x)
      (And (= (run-done q) true) (And (<= (mu-f q) mf) (<= (mu-z q) mz))))
  (intros h e)
  (have hx (= (Nat.beq (:id q) x) true)) (rw [e]) (exact (Nat.beq_refl x))
  (simp [l2-measure-row mu-at hx] at h)
  (exact (And.right h)))

(a/theorem l2-measure-row-gone [x :- Nat, mf :- Nat, mz :- Nat, q :- RunRow]
  (=> (= (l2-measure-row x mf mz 1 q) true) (= (:id q) x) False)
  (intros h e)
  (have hx (= (Nat.beq (:id q) x) true)) (rw [e]) (exact (Nat.beq_refl x))
  (simp [l2-measure-row mu-at hx] at h))

(a/theorem slice-holder-ok-row [w :- World, q :- RunRow] (=> (= (slice-holder-ok w) true) (List.Mem q (:runs w)) (= (slice-ok q) true))
  (intros h hm)
  (have r := (l2-measure-row-mem 0 0 0 2 w q h hm))
  (simp only [l2-measure-row Bool.and_eq_true] at r) (exact (And.left r)))

(a/theorem row-snap [x :- Nat, mf :- Nat, mz :- Nat, q :- RunRow]
  (=> (= (slice-ok q) true) (= (same-id-then run-id x (mu-bound mf mz) q) true) (= (l2-measure-row x mf mz 0 q) true))
  (intros hs hq)
  (cases hx (Nat.beq (:id q) x))
  (case [false] (simp only [l2-measure-row hs (mu-at-ne x mf mz 0 q hx) Bool.and_self]))
  (case [true]
    (have hx2 (= (Nat.beq (run-id q) x) true)) (exact hx)
    (simp only [same-id-then hx2 Bool.not_true Bool.false_or mu-bound] at hq)
    (simp only [l2-measure-row mu-at hs hx hq Bool.not_true Bool.false_or Nat.beq_refl Bool.true_and Bool.or_true])))

;; a done run's current measure is a bound for the bundle in mode 0
(a/theorem l2-measure-row-slice-holder-ok [mux :- Nat, mf :- Nat, mz :- Nat, mg :- Nat, q :- RunRow]
  (=> (= (l2-measure-row mux mf mz mg q) true) (= (slice-ok q) true))
  (intro h) (simp only [l2-measure-row Bool.and_eq_true] at h) (exact (And.left h)))

(a/theorem l2-measure-of-done [w :- World, r :- RunRow]
  (=> (= (slice-holder-ok w) true) (List.Mem r (:runs w)) (= (run-done r) true) (= (l2-measure (:id r) (mu-f r) (mu-z r) 0 w) true))
  (intros h hm hd)
  (have hs := (l2-measure-well-formed 0 0 0 2 w h))
  (have hb (= (mu-bound (mu-f r) (mu-z r) r) true)) (simp [mu-bound hd])
  (have u (= (tbl-all (same-id-then run-id (:id r) (mu-bound (mu-f r) (mu-z r))) (:runs w)) true))
  (exact (uniq-all RunRow run-id (mu-bound (mu-f r) (mu-z r)) r (:runs w) (lit-runs-nodup w hs) hm hb))
  (have so (= (tbl-all (l2-measure-row 0 0 0 2) (:runs w)) true)) (exact (And.right (l2-measure-rest-parts 0 0 0 2 w (l2-measure-rest-of 0 0 0 2 w h))))
  (have step (forall [q :- RunRow] (=> (= (l2-measure-row 0 0 0 2 q) true) (= (same-id-then run-id (:id r) (mu-bound (mu-f r) (mu-z r)) q) true)
                                       (= (l2-measure-row (:id r) (mu-f r) (mu-z r) 0 q) true))))
  (intros q a1 a2) (exact (row-snap (:id r) (mu-f r) (mu-z r) q (l2-measure-row-slice-holder-ok 0 0 0 2 q a1) a2))
  (have rows (= (tbl-all (l2-measure-row (:id r) (mu-f r) (mu-z r) 0) (:runs w)) true))
  (exact (tbl-all-mono2 RunRow (l2-measure-row 0 0 0 2) (same-id-then run-id (:id r) (mu-bound (mu-f r) (mu-z r))) (l2-measure-row (:id r) (mu-f r) (mu-z r) 0)
           step (:runs w) so u))
  (exact (l2-measure-intro (:id r) (mu-f r) (mu-z r) 0 w hs (l2-measure-rest-mk (:id r) (mu-f r) (mu-z r) 0 w (run-below w r hs hm) rows))))

;; Theorem (L2 b): no step increases the measure of a run that is done (cancelled or completed,
;; not retired): afterwards every row with its id is done, with mu-f and mu-z at most as before
(a/theorem step-mu-le [w :- World, it :- Item, r :- RunRow, r2 :- RunRow]
  (=> (= (chain-start w) true) (= (slice-holder-ok w) true) (List.Mem r (:runs w)) (= (run-done r) true)
      (List.Mem r2 (:runs (:world (world-step w it)))) (= (:id r2) (:id r))
      (And (= (run-done r2) true) (And (<= (mu-f r2) (mu-f r)) (<= (mu-z r2) (mu-z r)))))
  (intros h hs hm hd hm2 he)
  (have b := (step-l2-measure-total (:id r) (mu-f r) (mu-z r) 0 w it h (l2-measure-of-done w r hs hm hd)))
  (exact (l2-measure-row-track (:id r) (mu-f r) (mu-z r) r2 (l2-measure-row-mem (:id r) (mu-f r) (mu-z r) 0 _ r2 b hm2) he)))

;; ---- (a) and (c): the progress events

;; a row within the bound
(a/theorem row-bound [x :- Nat, mf :- Nat, mz :- Nat, q :- RunRow]
  (=> (= (slice-ok q) true) (= (run-done q) true) (<= (mu-f q) mf) (<= (mu-z q) mz) (= (l2-measure-row x mf mz 0 q) true))
  (intros hs hd hf hz)
  (have b1 (= (Nat.ble (mu-f q) mf) true)) (simp only [Nat.ble_eq]) (exact hf)
  (have b2 (= (Nat.ble (mu-z q) mz) true)) (simp only [Nat.ble_eq]) (exact hz)
  (simp only [l2-measure-row mu-at hs hd b1 b2 Nat.beq_refl Bool.and_self Bool.or_true]))

;; a run edit of the rows with id x (all of which satisfy Q) that leaves them within mf/mz
(a/theorem l2-measure-upd-tight [x :- Nat, mf :- Nat, mz :- Nat, w :- World, g :- (=> RunRow RunRow),
                         hg :- (forall [q :- RunRow] (= (run-id (g q)) (run-id q))),
                         Q :- (=> RunRow Bool),
                         hk :- (forall [q :- RunRow] (=> (= (Q q) true) (= (slice-ok q) true) (= (l2-measure-row x mf mz 0 (g q)) true)))]
  (=> (= (slice-holder-ok w) true) (< x (:next-id w)) (= (tbl-all (same-id-then run-id x Q) (:runs w)) true)
      (= (l2-measure x mf mz 0 (run-upd w x g)) true))
  (intros h hx hq)
  (have hs := (l2-measure-well-formed 0 0 0 2 w h))
  (have so (= (tbl-all (l2-measure-row 0 0 0 2) (:runs w)) true)) (exact (And.right (l2-measure-rest-parts 0 0 0 2 w (l2-measure-rest-of 0 0 0 2 w h))))
  (have hin (forall [q :- RunRow] (=> (= (l2-measure-row 0 0 0 2 q) true) (= (same-id-then run-id x Q q) true) (= (Nat.beq (run-id q) x) true)
                                      (= (l2-measure-row x mf mz 0 (g q)) true))))
  (intros q a1 a2 a3) (simp only [same-id-then a3 Bool.not_true Bool.false_or] at a2) (exact (hk q a2 (l2-measure-row-slice-holder-ok 0 0 0 2 q a1)))
  (have hout (forall [q :- RunRow] (=> (= (l2-measure-row 0 0 0 2 q) true) (= (same-id-then run-id x Q q) true) (= (Nat.beq (run-id q) x) false)
                                       (= (l2-measure-row x mf mz 0 q) true))))
  (intros q a1 a2 a3) (simp only [l2-measure-row (l2-measure-row-slice-holder-ok 0 0 0 2 q a1) (mu-at-ne x mf mz 0 q a3) Bool.and_self])
  (have rows := (all-upd2 RunRow run-id x g (l2-measure-row 0 0 0 2) (same-id-then run-id x Q) (l2-measure-row x mf mz 0) hin hout (:runs w) so hq))
  (exact (l2-measure-intro x mf mz 0 _ (well-formed-run-upd w x g hg hs) (l2-measure-rest-mk x mf mz 0 (run-upd w x g) hx rows))))

(a/theorem sub-one-lt [n :- Nat, a :- Nat] (=> (= (+ a 1) n) (< (- n 1) n)) (intro h) (omega))

;; finalizer exit: the head region becomes a running clause while the cleanup slice is held
(a/theorem mfv-exit-held [ei :- Nat, fs :- (List Finalizer)]
  (=> (= (finally-exit-refused fs) false) (= (+ (mfv (fins-exit (active-region ei (empty-finalizer-body ei)) fs) true) 1) (mfv fs true)))
  (intro he) (cases fs)
  (case [nil] (simp [finally-exit-refused] at he))
  (case [cons fh ft]
    (have g (= (fin-region fh) true)) (simp only [finally-exit-refused fin-running] at he) (simp only [fin-region]) (exact (bnot-false _ he))
    (have m1 (= (fin-w (active-region ei (empty-finalizer-body ei))) 1)) (rfl)
    (have m2 (= (fin-w fh) 2)) (simp only [fin-w g])
    (simp only [mfv fins-exit fins-len fe-cons m1 m2 Bool.not_false Bool.or_true Bool.true_or])))
(a/theorem exit-held [q :- RunRow]
  (=> (= (:slice q) true) (= (finally-exit-refused (:finalizers q)) false) (= (+ (mu-f (run-fin-exit q)) 1) (mu-f q)))
  (intros hs he)
  (have e1 (= (mu-f (run-fin-exit q)) (mfv (fins-exit (active-region (:effect-index q) (empty-finalizer-body (:effect-index q))) (:finalizers q)) (:slice q)))) (rfl)
  (have e2 (= (mu-f q) (mfv (:finalizers q) (:slice q)))) (rfl)
  (rw [e1 e2 hs]) (exact (mfv-exit-held (:effect-index q) (:finalizers q) he)))
;; clause end: the head running clause pops while the slice is held
(a/theorem mfv-leave-held [fs :- (List Finalizer)]
  (=> (= (finally-leave-refused fs) false) (= (+ (mfv (fins-tail fs) true) 1) (mfv fs true)))
  (intro he) (cases fs)
  (case [nil] (simp [finally-leave-refused] at he))
  (case [cons fh ft]
    (have m2 (= (fin-w fh) 1)) (simp only [finally-leave-refused] at he) (simp only [fin-w he])
    (simp only [mfv fins-tail fins-len fe-cons m2 Bool.not_false Bool.or_true Bool.true_or])))
(a/theorem leave-held [q :- RunRow]
  (=> (= (:slice q) true) (= (finally-leave-refused (:finalizers q)) false) (= (+ (mu-f (run-fin-pop q)) 1) (mu-f q)))
  (intros hs he)
  (have e1 (= (mu-f (run-fin-pop q)) (mfv (fins-tail (:finalizers q)) (:slice q)))) (rfl)
  (have e2 (= (mu-f q) (mfv (:finalizers q) (:slice q)))) (rfl)
  (rw [e1 e2 hs]) (exact (mfv-leave-held (:finalizers q) he)))

(a/defn q-fx [mf :- Nat, mz :- Nat, q :- RunRow] Bool
  (Bool.and (run-done q) (Bool.and (:slice q) (Bool.and (Bool.not (finally-exit-refused (:finalizers q)))
   (Bool.and (Nat.beq (mu-f q) mf) (Nat.beq (mu-z q) mz))))))
(a/defn q-fl [mf :- Nat, mz :- Nat, q :- RunRow] Bool
  (Bool.and (run-done q) (Bool.and (:slice q) (Bool.and (Bool.not (finally-leave-refused (:finalizers q)))
   (Bool.and (Nat.beq (mu-f q) mf) (Nat.beq (mu-z q) mz))))))

(a/theorem fx-row [x :- Nat, mf :- Nat, mz :- Nat]
  (forall [q :- RunRow] (=> (= (q-fx mf mz q) true) (= (slice-ok q) true) (= (l2-measure-row x (- mf 1) mz 0 (run-fin-exit q)) true)))
  (intros q hq hs)
  (simp only [q-fx Bool.and_eq_true] at hq)
  (have p := (exit-held q (And.left (And.right hq)) (bnot-true _ (And.left (And.right (And.right hq))))))
  (have e1 := (Nat.eq_of_beq_eq_true (And.left (And.right (And.right (And.right hq))))))
  (have e2 := (Nat.eq_of_beq_eq_true (And.right (And.right (And.right (And.right hq))))))
  (have l1 (<= (mu-f (run-fin-exit q)) (- mf 1))) (omega)
  (have l2 (<= (mu-z (run-fin-exit q)) mz)) (exact (Nat.le_of_eq e2))
  (exact (row-bound x (- mf 1) mz (run-fin-exit q) hs (And.left hq) l1 l2)))
(a/theorem fl-row [x :- Nat, mf :- Nat, mz :- Nat]
  (forall [q :- RunRow] (=> (= (q-fl mf mz q) true) (= (slice-ok q) true) (= (l2-measure-row x (- mf 1) mz 0 (run-fin-pop q)) true)))
  (intros q hq hs)
  (simp only [q-fl Bool.and_eq_true] at hq)
  (have p := (leave-held q (And.left (And.right hq)) (bnot-true _ (And.left (And.right (And.right hq))))))
  (have e1 := (Nat.eq_of_beq_eq_true (And.left (And.right (And.right (And.right hq))))))
  (have e2 := (Nat.eq_of_beq_eq_true (And.right (And.right (And.right (And.right hq))))))
  (have l1 (<= (mu-f (run-fin-pop q)) (- mf 1))) (omega)
  (have l2 (<= (mu-z (run-fin-pop q)) mz)) (exact (Nat.le_of_eq e2))
  (exact (row-bound x (- mf 1) mz (run-fin-pop q) hs (And.left hq) l1 l2)))

;; Theorem (L2 a): an accepted `finally-exit` of a done run (its cleanup slice starts the head
;; finalizer's block) drops mu-f by one; mu-z does not grow
(a/theorem finally-exit-dec [w :- World, st :- Nat, r :- RunRow, r2 :- RunRow]
  (=> (= (chain-start w) true) (= (slice-holder-ok w) true) (= (tok-run w st) (Option.some RunRow r)) (= (run-done r) true)
      (= (:accepted (transition w (Item.finally-exit st))) true)
      (List.Mem r2 (:runs (:world (world-step w (Item.finally-exit st))))) (= (:id r2) (:id r))
      (And (< (mu-f r2) (mu-f r)) (<= (mu-z r2) (mu-z r))))
  (intros h hs ht hd ha hm2 he)
  (have tf := (tok-facts w st r ht))
  (have hsam := (l2-measure-well-formed 0 0 0 2 w hs))
  (cases hfe (finally-exit-refused (:finalizers r)))
  (case [true] (simp [transition t-finally-exit ht hfe refuse] at ha))
  (case [false]
    (have e0 (= (:world (transition w (Item.finally-exit st))) (run-upd w (:id r) run-fin-exit)))
    (simp only [transition t-finally-exit ht hfe accept])
    (have hq (= (q-fx (mu-f r) (mu-z r) r) true))
    (simp [q-fx hd (And.right tf) hfe])
    (have u (= (tbl-all (same-id-then run-id (:id r) (q-fx (mu-f r) (mu-z r))) (:runs w)) true))
    (exact (uniq-all RunRow run-id (q-fx (mu-f r) (mu-z r)) r (:runs w) (lit-runs-nodup w hsam) (And.left tf) hq))
    (have b0 := (l2-measure-upd-tight (:id r) (- (mu-f r) 1) (mu-z r) w run-fin-exit run-fin-exit-id (q-fx (mu-f r) (mu-z r))
                  (fx-row (:id r) (mu-f r) (mu-z r)) hs (run-below w r hsam (And.left tf)) u))
    (have b1 (= (l2-measure (:id r) (- (mu-f r) 1) (mu-z r) 0 (:world (transition w (Item.finally-exit st)))) true)) (rw [e0]) (exact b0)
    (have b2 := (l2-measure-step-of-transition (:id r) (- (mu-f r) 1) (mu-z r) 0 w (Item.finally-exit st) (rfl) h ha b1))
    (have t := (l2-measure-row-track (:id r) (- (mu-f r) 1) (mu-z r) r2 (l2-measure-row-mem (:id r) (- (mu-f r) 1) (mu-z r) 0 _ r2 b2 hm2) he))
    (have p := (exit-held r (And.right tf) hfe))
    (exact (And.intro (Nat.lt_of_le_of_lt (And.left (And.right t)) (sub-one-lt (mu-f r) (mu-f (run-fin-exit r)) p))
                      (And.right (And.right t))))))

;; Theorem (L2 a, C1): an accepted `finally-leave` of a done run (its block ended) drops mu-f by
;; one; mu-z does not grow
(a/theorem finally-leave-dec [w :- World, st :- Nat, r :- RunRow, r2 :- RunRow]
  (=> (= (chain-start w) true) (= (slice-holder-ok w) true) (= (tok-run w st) (Option.some RunRow r)) (= (run-done r) true)
      (= (:accepted (transition w (Item.finally-leave st))) true)
      (List.Mem r2 (:runs (:world (world-step w (Item.finally-leave st))))) (= (:id r2) (:id r))
      (And (< (mu-f r2) (mu-f r)) (<= (mu-z r2) (mu-z r))))
  (intros h hs ht hd ha hm2 he)
  (have tf := (tok-facts w st r ht))
  (have hsam := (l2-measure-well-formed 0 0 0 2 w hs))
  (cases hfe (finally-leave-refused (:finalizers r)))
  (case [true] (simp [transition t-finally-leave ht hfe refuse] at ha))
  (case [false]
    (have e0 (= (:world (transition w (Item.finally-leave st))) (run-upd w (:id r) run-fin-pop)))
    (simp only [transition t-finally-leave ht hfe accept])
    (have hq (= (q-fl (mu-f r) (mu-z r) r) true))
    (simp [q-fl hd (And.right tf) hfe])
    (have u (= (tbl-all (same-id-then run-id (:id r) (q-fl (mu-f r) (mu-z r))) (:runs w)) true))
    (exact (uniq-all RunRow run-id (q-fl (mu-f r) (mu-z r)) r (:runs w) (lit-runs-nodup w hsam) (And.left tf) hq))
    (have b0 := (l2-measure-upd-tight (:id r) (- (mu-f r) 1) (mu-z r) w run-fin-pop run-fin-pop-id (q-fl (mu-f r) (mu-z r))
                  (fl-row (:id r) (mu-f r) (mu-z r)) hs (run-below w r hsam (And.left tf)) u))
    (have b1 (= (l2-measure (:id r) (- (mu-f r) 1) (mu-z r) 0 (:world (transition w (Item.finally-leave st)))) true)) (rw [e0]) (exact b0)
    (have b2 := (l2-measure-step-of-transition (:id r) (- (mu-f r) 1) (mu-z r) 0 w (Item.finally-leave st) (rfl) h ha b1))
    (have t := (l2-measure-row-track (:id r) (- (mu-f r) 1) (mu-z r) r2 (l2-measure-row-mem (:id r) (- (mu-f r) 1) (mu-z r) 0 _ r2 b2 hm2) he))
    (have p := (leave-held r (And.right tf) hfe))
    (exact (And.intro (Nat.lt_of_le_of_lt (And.left (And.right t)) (sub-one-lt (mu-f r) (mu-f (run-fin-pop r)) p))
                      (And.right (And.right t))))))

;; ---- T13 on a run whose measure is (0, 0): afterwards no row has its id (bundle mode 1)

(a/theorem retirable-of-mu0 [q :- RunRow]
  (=> (= (run-done q) true) (<= (mu-f q) 0) (<= (mu-z q) 0) (= (retirable q) true))
  (intros hd hf hz)
  (have e (= (mu-f q) (mfv (:finalizers q) (:slice q)))) (rfl)
  (have a (= (:act q) act-done)) (exact (Nat.eq_of_beq_eq_true hd))
  (cases hl (:finalizers q))
  (case [cons fh ft] (have b2 := (fin-w-pos fh)) (rw [e hl] at hf) (simp only [mfv fins-len] at hf) (omega))
  (case [nil]
    (cases hs (:slice q))
    (case [true] (rw [e hl hs] at hf) (simp only [mfv fins-len fe-nil Bool.not_true Bool.false_or] at hf) (simp at hf))
    (case [false]
      (cases hr (:resources q))
      (case [cons zh zt] (simp only [mu-z hr nat-len] at hz) (omega))
      (case [nil] (simp only [retirable a hs hl hr fins-empty nats-empty act-done Nat.beq_refl Bool.not_false Bool.and_self])))))

(a/defn run-not-id [x :- Nat, r :- RunRow] Bool (Bool.not (Nat.beq (:id r) x)))
(a/theorem rows-none [x :- Nat, rs :- (List RunRow)]
  (=> (= (tbl-find run-id x rs) (Option.none RunRow)) (= (tbl-all (run-not-id x) rs) true))
  (induction rs)
  (case [nil] (intro h) (simp [tbl-all]))
  (case [cons q t ih]
    (intro h)
    (cases hb (Nat.beq (run-id q) x))
    (case [true] (simp [tbl-find hb] at h))
    (case [false]
      (simp only [tbl-find hb] at h)
      (have hb2 (= (Nat.beq (:id q) x) false)) (exact hb)
      (simp only [tbl-all run-not-id hb2 Bool.not_false (ih h) Bool.and_self]))))

(a/theorem row-un-gone [x :- Nat, q :- RunRow]
  (=> (= (slice-ok q) true) (= (Nat.beq (:id q) x) false) (= (l2-measure-row x 0 0 1 q) true))
  (intros hs hn) (simp only [l2-measure-row hs (mu-at-ne x 0 0 1 q hn) Bool.and_self]))

;; from mode 0 with bound (0, 0) to mode 1 (gone) when no row has the id
(a/theorem l2-measure-gone-of [x :- Nat, w :- World]
  (=> (= (l2-measure x 0 0 0 w) true) (= (tbl-all (run-not-id x) (:runs w)) true) (= (l2-measure x 0 0 1 w) true))
  (intros h hn)
  (have p := (l2-measure-rest-parts x 0 0 0 w (l2-measure-rest-of x 0 0 0 w h)))
  (have rows (= (tbl-all (l2-measure-row x 0 0 1) (:runs w)) true))
  (exact (tbl-all-mono2 RunRow (l2-measure-row x 0 0 0) (run-not-id x) (l2-measure-row x 0 0 1)
           (fn [q :- RunRow, a1 :- (= (l2-measure-row x 0 0 0 q) true), a2 :- (= (run-not-id x q) true)]
             (row-un-gone x q (l2-measure-row-slice-holder-ok x 0 0 0 q a1) (bnot-true _ a2)))
           (:runs w) (And.right p) hn))
  (exact (l2-measure-intro x 0 0 1 w (l2-measure-well-formed x 0 0 0 w h) (l2-measure-rest-mk x 0 0 1 w (And.left p) rows))))

(a/theorem l2-measure-del-gone [x :- Nat, w :- World]
  (=> (= (l2-measure x 0 0 0 w) true) (= (l2-measure x 0 0 1 (run-del w x)) true))
  (intro h)
  (have p := (l2-measure-rest-parts x 0 0 0 w (l2-measure-rest-of x 0 0 0 w h)))
  (have rows (= (tbl-all (l2-measure-row x 0 0 1) (tbl-del run-id x (:runs w))) true))
  (exact (tbl-all-del RunRow run-id x (l2-measure-row x 0 0 0) (l2-measure-row x 0 0 1)
           (fn [q :- RunRow, a1 :- (= (l2-measure-row x 0 0 0 q) true), a2 :- (= (Nat.beq (run-id q) x) false)]
             (row-un-gone x q (l2-measure-row-slice-holder-ok x 0 0 0 q a1) a2))
           (:runs w) (And.right p)))
  (exact (l2-measure-intro x 0 0 1 _ (well-formed-run-del w x (l2-measure-well-formed x 0 0 0 w h)) (l2-measure-rest-mk x 0 0 1 (run-del w x) (And.left p) rows))))

(a/theorem l2-measure-retire-run-gone [x :- Nat, w :- World, r :- RunRow]
  (=> (= (l2-measure x 0 0 0 w) true) (= (run-id r) x) (= (l2-measure x 0 0 1 (retire-run w r)) true))
  (intros h e)
  (rw [← e] at h) (rw [← e])
  (simp only [retire-run t13-retire-with-subtree])
  (exact (l2-measure-remove-if-empty (run-id r) 0 0 1 _ (scope-subtree w (:scope r))
           (l2-measure-cleanup-del (run-id r) 0 0 1 _ (:id r)
             (l2-measure-del-gone (run-id r) _
               (l2-measure-close-local (run-id r) 0 0 0 _ (scope-subtree w (:scope r)) (l2-measure-clear-comp-run (run-id r) 0 0 0 w r h)))))))

(a/theorem l2-measure-job-retire-gone [x :- Nat, w :- World]
  (=> (= (l2-measure x 0 0 0 w) true) (= (l2-measure x 0 0 1 (job-apply w (Job.jretire x))) true))
  (intro h)
  (cases hf (run-find w x)) (case' [some r]) (case' [none])
  (simp only [job-apply hf]) (exact (l2-measure-gone-of x w h (rows-none x (:runs w) hf)))
  (have e := (tbl-find-id RunRow run-id x r (:runs w) hf))
  (have hm := (tbl-find-mem RunRow run-id x r (:runs w) hf))
  (have t := (l2-measure-row-track x 0 0 r (l2-measure-row-mem x 0 0 0 w r h hm) e))
  (have ret := (retirable-of-mu0 r (And.left t) (And.left (And.right t)) (And.right (And.right t))))
  (simp only [job-apply hf ret])
  (exact (l2-measure-retire-run-gone x w r h e)))

;; T13 on x as a one-job cascade (t13-retire) when x's rows have measure (0, 0)
(a/theorem l2-measure-retire-gone [x :- Nat, w :- World]
  (=> (= (l2-measure x 0 0 0 w) true) (= (l2-measure x 0 0 1 (run-cascade w (List.cons Job (Job.jretire x) (List.nil Job)))) true))
  (intro h)
  (have e (= (run-cascade w (List.cons Job (Job.jretire x) (List.nil Job)))
             (:world (cascade (List.append Nat (rep-list (job-zeros (List.cons Job (Job.jretire x) (List.nil Job))) (List.cons Nat 0 (tbl-ids run-id (:runs w))))
                                (rep-list (tbl-ids run-id (:runs w))
                                  (List.cons Nat 0 (List.cons Nat 0 (List.append Nat (tbl-ids run-id (:runs w)) (tbl-ids run-id (:runs w)))))))
                              (job-apply w (Job.jretire x))
                              (List.append Job (List.nil Job) (job-next w (Job.jretire x)))))))
  (rfl)
  (rw [e])
  (exact (l2-measure-cascade x 0 0 1 _ (job-apply w (Job.jretire x)) _ (l2-measure-job-retire-gone x w h))))

(a/theorem retirement-job-append [x :- Nat, js :- (List Job), more :- (List Job)]
  (=> (List.Mem (Job.jretire x) js) (List.Mem (Job.jretire x) (List.append Job js more)))
  (intro h)
  (induction h)
  (case [head tail] (simp only [List.append]) (exact (List.Mem.head _)))
  (case [tail j tail hm ih] (simp only [List.append]) (exact (List.Mem.tail j ih))))

;; Earlier jobs can retire the run themselves. Otherwise the selected job still
;; finds a done run with no finalizers, slice or acknowledgements to wait for.
(a/theorem l2-measure-cascade-retirement [x :- Nat, fuel :- (List Nat)]
  (forall [w :- World, js :- (List Job)]
    (=> (= (l2-measure x 0 0 0 w) true) (List.Mem (Job.jretire x) js)
        (= (jobs-empty (:rest (cascade fuel w js))) true)
        (= (l2-measure x 0 0 1 (:world (cascade fuel w js))) true)))
  (induction fuel)
  (case [nil]
    (intros w js bound queued drained)
    (cases js)
    (case [nil] (cases queued))
    (case [cons j js] (change (= false true) at drained) (cases drained)))
  (case [cons f fuel ih]
    (intros w js bound queued drained)
    (cases queued)
    (case [head rest]
      (simp only [cascade])
      (exact (l2-measure-cascade x 0 0 1 fuel (job-apply w (Job.jretire x)) _
               (l2-measure-job-retire-gone x w bound))))
    (case [tail j rest member]
      (simp only [cascade] at drained)
      (simp only [cascade])
      (exact (ih (job-apply w j) (List.append Job rest (job-next w j))
               (l2-measure-job-apply x 0 0 0 w j bound)
               (retirement-job-append x rest (job-next w j) member) drained)))))

(a/theorem l2-measure-run-cascade-retirement [x :- Nat, w :- World, js :- (List Job)]
  (=> (= (l2-measure x 0 0 0 w) true) (= (acts-alive w) true) (List.Mem (Job.jretire x) js)
      (= (l2-measure x 0 0 1 (run-cascade w js)) true))
  (intros bound alive queued)
  (exact (l2-measure-cascade-retirement x (cascade-fuel w js) w js bound queued
           (cascade-done-ok w js (l2-measure-well-formed x 0 0 0 w bound) alive))))

(a/theorem retire-fold-keeps-absence [x :- Nat, v :- Nat, w :- World, order :- (List Nat)]
  (=> (= (l2-measure x 0 0 1 w) true)
      (= (l2-measure x 0 0 1 (nat-fold (retire-one v) w order)) true))
  (intro h)
  (exact (l2-measure-nat-fold x 0 0 1 (retire-one v)
           (fn [q :- World, r :- Nat, hq :- (= (l2-measure x 0 0 1 q) true)]
             (l2-measure-retire-one x 0 0 1 v q r hq)) order w h)))

;; ---- slice-exit (Z#35/Z#49): the cleanup slice returns, with no region left

(a/theorem fe-true-nil [fs :- (List Finalizer)] (=> (= (fins-empty fs) true) (= fs (List.nil Finalizer)))
  (intro h) (cases fs) (case [nil] (rfl)) (case [cons fh ft] (simp [fins-empty] at h)))
(a/theorem mu-f-pos-slice [q :- RunRow] (=> (= (:slice q) true) (< 0 (mu-f q)))
  (intro hs)
  (have e (= (mu-f q) (mfv (:finalizers q) (:slice q)))) (rfl)
  (rw [e hs]) (simp only [mfv Bool.or_true]) (omega))

(a/defn q-sx [mz :- Nat, q :- RunRow] Bool (Bool.and (exit-ready q) (Nat.beq (mu-z q) mz)))
(a/theorem sx-row [x :- Nat, mz :- Nat]
  (forall [q :- RunRow] (=> (= (q-sx mz q) true) (= (slice-ok q) true) (= (l2-measure-row x 0 mz 0 (run-fin-pop-end q)) true)))
  (intros q hq hs)
  (simp only [q-sx exit-ready Bool.and_eq_true] at hq)
  (have hn := (fe-true-nil (:finalizers q) (And.right (And.right (And.left hq)))))
  (have so (= (slice-ok (run-fin-pop-end q)) true)) (simp only [slice-ok run-fin-pop-end Bool.not_false Bool.true_or])
  (have hd (= (run-done (run-fin-pop-end q)) true)) (exact (And.left (And.left hq)))
  (have l1 (<= (mu-f (run-fin-pop-end q)) 0))
  (have e1 (= (mu-f (run-fin-pop-end q)) (mfv (fins-tail (:finalizers q)) false))) (rfl)
  (rw [e1 hn]) (simp only [mfv fins-tail fins-len fe-nil Bool.not_true Bool.false_or]) (exact (Nat.le_refl 0))
  (have l2 (<= (mu-z (run-fin-pop-end q)) mz)) (exact (Nat.le_of_eq (Nat.eq_of_beq_eq_true (And.right hq))))
  (exact (row-bound x 0 mz (run-fin-pop-end q) so hd l1 l2)))

;; Theorem (L2 a): an accepted `slice-exit` (a done run's cleanup slice returns with no region
;; open) drops mu-f to 0 (from 1); mu-z does not grow
(a/theorem slice-exit-dec [w :- World, rid :- Nat, r :- RunRow, r2 :- RunRow]
  (=> (= (chain-start w) true) (= (slice-holder-ok w) true) (= (run-find w rid) (Option.some RunRow r))
      (= (:accepted (transition w (Item.slice-exit rid))) true)
      (List.Mem r2 (:runs (:world (world-step w (Item.slice-exit rid))))) (= (:id r2) rid)
      (And (< (mu-f r2) (mu-f r)) (<= (mu-z r2) (mu-z r))))
  (intros h hs hf ha hm2 he)
  (have hsam := (l2-measure-well-formed 0 0 0 2 w hs))
  (have hm := (tbl-find-mem RunRow run-id rid r (:runs w) hf))
  (have ei := (tbl-find-id RunRow run-id rid r (:runs w) hf))
  (cases hg (exit-ready r))
  (case [false] (simp [transition t-slice-exit hf hg refuse] at ha))
  (case [true]
    (have e0 (= (:world (transition w (Item.slice-exit rid)))
                (run-cascade (run-upd w rid run-fin-pop-end) (List.cons Job (Job.jretire rid) (List.nil Job)))))
    (simp only [transition t-slice-exit hf hg accept t13-retire])
    (have hq (= (q-sx (mu-z r) r) true)) (simp only [q-sx hg Nat.beq_refl Bool.and_self])
    (have u := (uniq-all RunRow run-id (q-sx (mu-z r)) r (:runs w) (lit-runs-nodup w hsam) hm hq))
    (rw [ei] at u)
    (have lt (< rid (:next-id w))) (rw [← ei]) (exact (run-below w r hsam hm))
    (have b0 := (l2-measure-upd-tight rid 0 (mu-z r) w run-fin-pop-end run-fin-pop-end-id (q-sx (mu-z r)) (sx-row rid (mu-z r)) hs lt u))
    (have b1 (= (l2-measure rid 0 (mu-z r) 0 (:world (transition w (Item.slice-exit rid)))) true))
    (rw [e0]) (exact (l2-measure-run-cascade rid 0 (mu-z r) 0 _ _ b0))
    (have b2 := (l2-measure-step-of-transition rid 0 (mu-z r) 0 w (Item.slice-exit rid) (rfl) h ha b1))
    (have t := (l2-measure-row-track rid 0 (mu-z r) r2 (l2-measure-row-mem rid 0 (mu-z r) 0 _ r2 b2 hm2) he))
    (simp only [exit-ready Bool.and_eq_true] at hg)
    (have p := (mu-f-pos-slice r (And.left (And.right hg))))
    (exact (And.intro (Nat.lt_of_le_of_lt (And.left (And.right t)) p) (And.right (And.right t))))))

;; Theorem (L2 c): when the slice-exit leaves the run with no resource (measure (0, 0)), the
;; run is retired in the same step (T13): no row with its id remains
(a/theorem slice-exit-retires [w :- World, rid :- Nat, r :- RunRow, r2 :- RunRow]
  (=> (= (chain-start w) true) (= (slice-holder-ok w) true) (= (run-find w rid) (Option.some RunRow r)) (= (mu-z r) 0)
      (= (:accepted (transition w (Item.slice-exit rid))) true)
      (List.Mem r2 (:runs (:world (world-step w (Item.slice-exit rid))))) (= (:id r2) rid) False)
  (intros h hs hf hz ha hm2 he)
  (have hsam := (l2-measure-well-formed 0 0 0 2 w hs))
  (have hm := (tbl-find-mem RunRow run-id rid r (:runs w) hf))
  (have ei := (tbl-find-id RunRow run-id rid r (:runs w) hf))
  (cases hg (exit-ready r))
  (case [false] (simp [transition t-slice-exit hf hg refuse] at ha))
  (case [true]
    (have e0 (= (:world (transition w (Item.slice-exit rid)))
                (run-cascade (run-upd w rid run-fin-pop-end) (List.cons Job (Job.jretire rid) (List.nil Job)))))
    (simp only [transition t-slice-exit hf hg accept t13-retire])
    (have hq (= (q-sx 0 r) true)) (simp only [q-sx hg hz Nat.beq_refl Bool.and_self])
    (have u := (uniq-all RunRow run-id (q-sx 0) r (:runs w) (lit-runs-nodup w hsam) hm hq))
    (rw [ei] at u)
    (have lt (< rid (:next-id w))) (rw [← ei]) (exact (run-below w r hsam hm))
    (have b0 := (l2-measure-upd-tight rid 0 0 w run-fin-pop-end run-fin-pop-end-id (q-sx 0) (sx-row rid 0) hs lt u))
    (have b1 (= (l2-measure rid 0 0 1 (:world (transition w (Item.slice-exit rid)))) true))
    (rw [e0]) (exact (l2-measure-retire-gone rid _ b0))
    (have b2 := (l2-measure-step-of-transition rid 0 0 1 w (Item.slice-exit rid) (rfl) h ha b1))
    (exact (l2-measure-row-gone rid 0 0 r2 (l2-measure-row-mem rid 0 0 1 _ r2 b2 hm2) he))))

(a/theorem by-sub-lt [a :- Nat, n :- Nat] (=> (<= a (- n 1)) (< 0 n) (< a n)) (intros h1 h2) (omega))

;; ---- resource acknowledgement (T15): the resource leaves its run's `resources`

(a/theorem nat-del-lt [z :- Nat, xs :- (List Nat)]
  (=> (= (nat-mem z xs) true) (< (nat-len (nat-del z xs)) (nat-len xs)))
  (induction xs)
  (case [nil] (intro h) (simp [nat-mem] at h))
  (case [cons x t ih]
    (intro h)
    (cases hb (Nat.beq x z))
    (case [true] (have l := (nat-del-len z t)) (simp only [nat-del nat-len hb]) (omega))
    (case [false] (simp only [nat-mem hb] at h) (have l := (ih h)) (simp only [nat-del nat-len hb]) (omega))))

(a/defn q-ack [z :- Nat, mf :- Nat, mz :- Nat, q :- RunRow] Bool
  (Bool.and (run-done q) (Bool.and (Nat.beq (mu-f q) mf) (Bool.and (Nat.beq (mu-z q) mz) (nat-mem z (:resources q))))))
(a/theorem ack-row [x :- Nat, z :- Nat, mf :- Nat, mz :- Nat]
  (forall [q :- RunRow] (=> (= (q-ack z mf mz q) true) (= (slice-ok q) true) (= (l2-measure-row x mf (- mz 1) 0 (run-unres z q)) true)))
  (intros q hq hs)
  (simp only [q-ack Bool.and_eq_true] at hq)
  (have e1 := (Nat.eq_of_beq_eq_true (And.left (And.right hq))))
  (have e2 := (Nat.eq_of_beq_eq_true (And.left (And.right (And.right hq)))))
  (have lt := (nat-del-lt z (:resources q) (And.right (And.right (And.right hq)))))
  (have l1 (<= (mu-f (run-unres z q)) mf)) (exact (Nat.le_of_eq e1))
  (have l2 (<= (mu-z (run-unres z q)) (- mz 1)))
  (have e3 (= (mu-z (run-unres z q)) (nat-len (nat-del z (:resources q))))) (rfl)
  (have e4 (= (mu-z q) (nat-len (:resources q)))) (rfl)
  (rw [e3]) (rw [e4] at e2) (omega)
  (exact (row-bound x mf (- mz 1) (run-unres z q) hs (And.left hq) l1 l2)))

;; the acknowledged resource is listed in its owner's resources (i9-res, part of chain-start)
(a/theorem ack-listed [w :- World, z :- Nat, zr :- ResRow, r :- RunRow]
  (=> (= (chain-start w) true) (= (resource-find w z) (Option.some ResRow zr)) (List.Mem r (:runs w)) (= (:id r) (:owner zr))
      (= (nat-mem z (:resources r)) true))
  (intros h hf hm he)
  (have g := (i9-res-rest-of w (And.left (And.right (And.right (And.right (chain-start-parts w h)))))))
  (simp only [i9-res-rest Bool.and_eq_true] at g)
  (have zm := (tbl-find-mem ResRow resource-id z zr (:res w) hf))
  (have zi := (tbl-find-id ResRow resource-id z zr (:res w) hf))
  (have l1 := (tbl-all-mem ResRow (res-listed (:runs w)) zr (:res w) (And.left (And.right g)) zm))
  (simp only [res-listed] at l1)
  (have l2 := (tbl-all-mem RunRow (listed-in zr) r (:runs w) l1 hm))
  (have hb (= (Nat.beq (:id r) (:owner zr)) true)) (rw [he]) (exact (Nat.beq_refl _))
  (simp only [listed-in hb Bool.not_true Bool.false_or] at l2)
  (have zi2 (= (:id zr) z)) (exact zi)
  (rw [zi2] at l2) (exact l2))

;; the world after T15's raw part, as the cascade of its t13-retire
(a/theorem ack-world [w :- World, z :- Nat, zr :- ResRow]
  (=> (= (ack-tok-ok w z) true) (= (resource-find w z) (Option.some ResRow zr))
      (= (:world (transition w (Item.resource-ack z)))
         (run-cascade (ack-raw w z (:owner zr)) (List.cons Job (Job.jretire (:owner zr)) (List.nil Job)))))
  (intros hk hf) (simp only [transition t15-resource-ack hk hf accept t13-retire]))

;; the bound after ack-raw, from the owner's rows
(a/theorem ack-raw-bound [w :- World, z :- Nat, zr :- ResRow, r :- RunRow, mf :- Nat, mz :- Nat]
  (=> (= (chain-start w) true) (= (slice-holder-ok w) true) (= (ack-tok-ok w z) true) (= (resource-find w z) (Option.some ResRow zr))
      (List.Mem r (:runs w)) (= (:id r) (:owner zr)) (= (q-ack z mf mz r) true)
      (= (l2-measure (:owner zr) mf (- mz 1) 0 (ack-raw w z (:owner zr))) true))
  (intros h hs hk hf hm he hq)
  (have hsam := (l2-measure-well-formed 0 0 0 2 w hs))
  (have hu (= (tbl-all (no-debtor z) (:edges w)) true)) (simp only [ack-tok-ok Bool.and_eq_true] at hk) (exact (And.right hk))
  (have s2 := (l2-measure-resource-del 0 0 0 2 w z hu hs))
  (have u := (uniq-all RunRow run-id (q-ack z mf mz) r (:runs w) (lit-runs-nodup w hsam) hm hq))
  (have he2 (= (run-id r) (:owner zr))) (exact he)
  (rw [he2] at u)
  (have lt (< (:owner zr) (:next-id w))) (rw [← he]) (exact (run-below w r hsam hm))
  (have b0 := (l2-measure-upd-tight (:owner zr) mf (- mz 1) (resource-del w z) (run-unres z) (run-unres-run-id z) (q-ack z mf mz)
                (ack-row (:owner zr) z mf mz) s2 lt u))
  (simp only [ack-raw])
  (exact (l2-measure-cleanup-upd (:owner zr) mf (- mz 1) 0 _ (:owner zr) (cleanup-drop z) b0)))

;; Theorem (L2 a): an accepted resource acknowledgement (T15) drops its owner's mu-z (the
;; resource leaves the run's outstanding resources); mu-f does not grow
(a/theorem ack-dec [w :- World, z :- Nat, zr :- ResRow, r :- RunRow, r2 :- RunRow]
  (=> (= (chain-start w) true) (= (slice-holder-ok w) true) (= (resource-find w z) (Option.some ResRow zr))
      (List.Mem r (:runs w)) (= (:id r) (:owner zr)) (= (run-done r) true)
      (= (:accepted (transition w (Item.resource-ack z))) true)
      (List.Mem r2 (:runs (:world (world-step w (Item.resource-ack z))))) (= (:id r2) (:id r))
      (And (< (mu-z r2) (mu-z r)) (<= (mu-f r2) (mu-f r))))
  (intros h hs hf hm he hd ha hm2 he2)
  (cases hk (ack-tok-ok w z))
  (case [false] (simp [transition t15-resource-ack hk refuse] at ha))
  (case [true]
    (have lm := (ack-listed w z zr r h hf hm he))
    (have hq (= (q-ack z (mu-f r) (mu-z r) r) true)) (simp only [q-ack hd lm Nat.beq_refl Bool.and_self])
    (have b0 := (ack-raw-bound w z zr r (mu-f r) (mu-z r) h hs hk hf hm he hq))
    (have b1 (= (l2-measure (:owner zr) (mu-f r) (- (mu-z r) 1) 0 (:world (transition w (Item.resource-ack z)))) true))
    (rw [(ack-world w z zr hk hf)]) (exact (l2-measure-run-cascade (:owner zr) (mu-f r) (- (mu-z r) 1) 0 _ _ b0))
    (have b2 := (l2-measure-step-of-transition (:owner zr) (mu-f r) (- (mu-z r) 1) 0 w (Item.resource-ack z) (rfl) h ha b1))
    (have he3 (= (:id r2) (:owner zr))) (exact (Eq.trans he2 he))
    (have t := (l2-measure-row-track (:owner zr) (mu-f r) (- (mu-z r) 1) r2 (l2-measure-row-mem (:owner zr) (mu-f r) (- (mu-z r) 1) 0 _ r2 b2 hm2) he3))
    (have pos (< 0 (mu-z r)))
    (have e4 (= (mu-z r) (nat-len (:resources r)))) (rfl)
    (have l := (nat-del-lt z (:resources r) lm)) (rw [e4]) (omega)
    (have l3 := (And.right (And.right t)))
    (exact (And.intro (by-sub-lt (mu-z r2) (mu-z r) l3 pos) (And.left (And.right t))))))

;; Theorem (L2 c): when the acknowledgement leaves the run with no finalizer, no slice and no
;; resource (it was the last outstanding one), the run is retired in the same step (T13)
(a/theorem ack-retires [w :- World, z :- Nat, zr :- ResRow, r :- RunRow, r2 :- RunRow]
  (=> (= (chain-start w) true) (= (slice-holder-ok w) true) (= (resource-find w z) (Option.some ResRow zr))
      (List.Mem r (:runs w)) (= (:id r) (:owner zr)) (= (run-done r) true) (= (mu-f r) 0) (= (mu-z r) 1)
      (= (:accepted (transition w (Item.resource-ack z))) true)
      (List.Mem r2 (:runs (:world (world-step w (Item.resource-ack z))))) (= (:id r2) (:id r)) False)
  (intros h hs hf hm he hd h0 h1 ha hm2 he2)
  (cases hk (ack-tok-ok w z))
  (case [false] (simp [transition t15-resource-ack hk refuse] at ha))
  (case [true]
    (have lm := (ack-listed w z zr r h hf hm he))
    (have hq (= (q-ack z 0 1 r) true)) (simp only [q-ack hd lm h0 h1 Nat.beq_refl Bool.and_self])
    (have b0 := (ack-raw-bound w z zr r 0 1 h hs hk hf hm he hq))
    (have b1 (= (l2-measure (:owner zr) 0 0 1 (:world (transition w (Item.resource-ack z)))) true))
    (rw [(ack-world w z zr hk hf)]) (exact (l2-measure-retire-gone (:owner zr) _ b0))
    (have b2 := (l2-measure-step-of-transition (:owner zr) 0 0 1 w (Item.resource-ack z) (rfl) h ha b1))
    (have he3 (= (:id r2) (:owner zr))) (exact (Eq.trans he2 he))
    (exact (l2-measure-row-gone (:owner zr) 0 0 r2 (l2-measure-row-mem (:owner zr) 0 0 1 _ r2 b2 hm2) he3))))

;; An execution makes cleanup progress if from every observation of a done run
;; a later observation has either retired it or has a done row of smaller measure.
;; Connecting this assumption to dispatch and acknowledgement fairness is a
;; separate obligation. The decrease lemmas above identify progress events.
(a/defn l2-fair-cleanup [worlds :- (=> Nat World), rid :- Nat] Prop
  (forall [n :- Nat, r :- RunRow]
    (=> (= (run-find (worlds n) rid) (Option.some RunRow r)) (= (run-done r) true)
        (Exists (fn [m :- Nat]
          (And (< n m)
               (forall [q :- RunRow]
                 (=> (= (run-find (worlds m) rid) (Option.some RunRow q))
                     (And (= (run-done q) true) (< (+ (mu-f q) (mu-z q)) (+ (mu-f r) (mu-z r))))))))))))

(a/theorem l2-eventually-retires-within-measure [worlds :- (=> Nat World), rid :- Nat, budget :- Nat]
  (=> (l2-fair-cleanup worlds rid)
      (forall [n :- Nat, r :- RunRow]
        (=> (= (run-find (worlds n) rid) (Option.some RunRow r)) (= (run-done r) true)
            (<= (+ (mu-f r) (mu-z r)) budget)
            (Exists (fn [m :- Nat]
              (And (< n m) (= (run-find (worlds m) rid) (Option.none RunRow))))))))
  (intro fair)
  (induction budget)
  (case [zero]
    (intros n r hr hd bound)
    (have progress := (fair n r hr hd))
    (cases progress)
    (case [intro m hm]
      (cases hf (run-find (worlds m) rid))
      (case [none] (apply (Exists.intro m)) (exact (And.intro (And.left hm) hf)))
      (case [some q]
        (have lower := (And.right ((And.right hm) q hf)))
        (omega))))
  (case [succ k ih]
    (intros n r hr hd bound)
    (have progress := (fair n r hr hd))
    (cases progress)
    (case [intro m hm]
      (cases hf (run-find (worlds m) rid))
      (case [none] (apply (Exists.intro m)) (exact (And.intro (And.left hm) hf)))
      (case [some q]
        (have smaller := ((And.right hm) q hf))
        (have lower := (And.right smaller))
        (have next-bound (<= (+ (mu-f q) (mu-z q)) k)) (omega)
        (have done := (ih m q hf (And.left smaller) next-bound))
        (cases done)
        (case [intro p hp]
          (apply (Exists.intro p))
          (exact (And.intro (Nat.lt_trans (And.left hm) (And.left hp)) (And.right hp))))))))

(a/theorem l2-eventually-retires [worlds :- (=> Nat World), rid :- Nat, n :- Nat, r :- RunRow]
  (=> (l2-fair-cleanup worlds rid)
      (= (run-find (worlds n) rid) (Option.some RunRow r)) (= (run-done r) true)
      (Exists (fn [m :- Nat]
        (And (< n m) (= (run-find (worlds m) rid) (Option.none RunRow))))))
  (intros fair hr hd)
  (exact (l2-eventually-retires-within-measure worlds rid (+ (mu-f r) (mu-z r)) fair n r hr hd (Nat.le_refl _))))

;; Cleanup fairness at the level of selected items. Each constructor identifies
;; an accepted step that decreases one measure component if the run survives.
(a/inductive CleanupAdvance [w World r RunRow] :in Prop :indices [it Item]
  (exit [st Nat] [ht (= (tok-run w st) (Option.some RunRow r))]
    :where [(Item.finally-exit st)])
  (leave [st Nat] [ht (= (tok-run w st) (Option.some RunRow r))]
    :where [(Item.finally-leave st)])
  (slice :where [(Item.slice-exit (:id r))])
  (ack [z Nat] [resource ResRow] [hf (= (resource-find w z) (Option.some ResRow resource))]
       [he (= (:id r) (:owner resource))]
    :where [(Item.resource-ack z)]))

(a/theorem l2-selected-action-decreases [w :- World, r :- RunRow, it :- Item, q :- RunRow]
  (=> (= (chain-start w) true) (= (slice-holder-ok w) true)
      (= (run-find w (:id r)) (Option.some RunRow r)) (= (run-done r) true)
      (CleanupAdvance w r it) (= (:accepted (transition w it)) true)
      (List.Mem q (:runs (:world (world-step w it)))) (= (:id q) (:id r))
      (< (+ (mu-f q) (mu-z q)) (+ (mu-f r) (mu-z r))))
  (intros chain holder found done progress accepted member same)
  (cases progress)
  (case [exit st token]
    (have dec := (finally-exit-dec w st r q chain holder token done accepted member same))
    (have f := (And.left dec)) (have z := (And.right dec)) (omega))
  (case [leave st token]
    (have dec := (finally-leave-dec w st r q chain holder token done accepted member same))
    (have f := (And.left dec)) (have z := (And.right dec)) (omega))
  (case [slice]
    (have dec := (slice-exit-dec w (:id r) r q chain holder found accepted member same))
    (have f := (And.left dec)) (have z := (And.right dec)) (omega))
  (case [ack z resource hf he]
    (have hr := (tbl-find-mem RunRow run-id (:id r) r (:runs w) found))
    (have dec := (ack-dec w z resource r q chain holder hf hr he done accepted member same))
    (have f := (And.right dec)) (have z1 := (And.left dec)) (omega)))

(a/defn step-trace [worlds :- (=> Nat World), items :- (=> Nat Item)] Prop
  (forall [n :- Nat] (= (worlds (+ n 1)) (:world (world-step (worlds n) (items n))))))

(a/theorem l2-trace-measure-mode [worlds :- (=> Nat World), items :- (=> Nat Item),
                                 rid :- Nat, f :- Nat, z :- Nat, mode :- Nat, n :- Nat, d :- Nat]
  (=> (step-trace worlds items) (forall [j :- Nat] (= (chain-start (worlds j)) true))
      (= (l2-measure rid f z mode (worlds n)) true)
      (= (l2-measure rid f z mode (worlds (+ n d))) true))
  (intros step chain initial)
  (induction d)
  (case [zero] (simp only [Nat.add_zero]) (exact initial))
  (case [succ d ih]
    (have after := (step-l2-measure-total rid f z mode (worlds (+ n d)) (items (+ n d)) (chain (+ n d)) ih))
    (rw [← (step (+ n d))] at after)
    (exact after)))

(a/theorem l2-trace-measure [worlds :- (=> Nat World), items :- (=> Nat Item),
                            rid :- Nat, f :- Nat, z :- Nat, n :- Nat, d :- Nat]
  (=> (step-trace worlds items) (forall [j :- Nat] (= (chain-start (worlds j)) true))
      (= (l2-measure rid f z 0 (worlds n)) true)
      (= (l2-measure rid f z 0 (worlds (+ n d))) true))
  (exact (l2-trace-measure-mode worlds items rid f z 0 n d)))

(a/defn l2-fair-selection [worlds :- (=> Nat World), items :- (=> Nat Item), rid :- Nat] Prop
  (forall [n :- Nat, r :- RunRow]
    (=> (= (run-find (worlds n) rid) (Option.some RunRow r)) (= (run-done r) true)
        (Exists (fn [m :- Nat]
          (Or (And (< n m) (= (run-find (worlds m) rid) (Option.none RunRow)))
              (And (<= n m)
                (Exists (fn [q :- RunRow]
                  (And (= (run-find (worlds m) rid) (Option.some RunRow q))
                       (And (CleanupAdvance (worlds m) q (items m))
                            (= (:accepted (transition (worlds m) (items m))) true))))))))))))

(a/theorem l2-fair-cleanup-of-selection [worlds :- (=> Nat World), items :- (=> Nat Item), rid :- Nat]
  (=> (step-trace worlds items) (forall [j :- Nat] (= (chain-start (worlds j)) true))
      (forall [j :- Nat] (= (slice-holder-ok (worlds j)) true))
      (l2-fair-selection worlds items rid) (l2-fair-cleanup worlds rid))
  (intros step chain holder fair n r hr hd)
  (have chosen := (fair n r hr hd))
  (cases chosen)
  (case [intro m hm]
    (cases hm)
    (case [inl absent]
      (apply (Exists.intro m))
      (apply (And.intro (And.left absent)))
      (intros q hq) (rw [(And.right absent)] at hq) (cases hq))
    (case [inr selected]
      (have event := (And.right selected))
      (have ge := (And.left selected))
      (cases event)
      (case [intro q hq]
        (have hrm := (tbl-find-mem RunRow run-id rid r (:runs (worlds n)) hr))
        (have hri (= (:id r) rid))
        (exact (tbl-find-id RunRow run-id rid r (:runs (worlds n)) hr))
        (have initial := (l2-measure-of-done (worlds n) r (holder n) hrm hd))
        (rw [hri] at initial)
        (have bound := (l2-trace-measure worlds items rid (mu-f r) (mu-z r) n (- m n) step chain initial))
        (have index (= (+ n (- m n)) m)) (omega)
        (rw [index] at bound)
        (have hqf := (And.left hq))
        (have hqm := (tbl-find-mem RunRow run-id rid q (:runs (worlds m)) hqf))
        (have hqi (= (:id q) rid))
        (exact (tbl-find-id RunRow run-id rid q (:runs (worlds m)) hqf))
        (have bq := (l2-measure-row-track rid (mu-f r) (mu-z r) q
                     (l2-measure-row-mem rid (mu-f r) (mu-z r) 0 (worlds m) q bound hqm) hqi))
        (have own (= (run-find (worlds m) (:id q)) (Option.some RunRow q))) (rw [hqi]) (exact hqf)
        (apply (Exists.intro (+ m 1)))
        (have later (< n (+ m 1))) (omega)
        (apply (And.intro later))
        (intros next found)
        (have hnm := (tbl-find-mem RunRow run-id rid next (:runs (worlds (+ m 1))) found))
        (have hni := (tbl-find-id RunRow run-id rid next (:runs (worlds (+ m 1))) found))
        (have same (= (:id next) (:id q))) (exact (Eq.trans hni (Eq.symm hqi)))
        (rw [(step m)] at hnm)
        (have decrease := (l2-selected-action-decreases (worlds m) q (items m) next (chain m) (holder m)
                            own (And.left bq) (And.left (And.right hq)) (And.right (And.right hq)) hnm same))
        (have remains := (step-mu-le (worlds m) (items m) q next (chain m) (holder m) hqm (And.left bq) hnm same))
        (have f := (And.left (And.right bq))) (have z := (And.right (And.right bq)))
        (apply (And.intro (And.left remains)))
        (omega)))))

(a/theorem l2-eventually-retires-under-selection [worlds :- (=> Nat World), items :- (=> Nat Item),
                                                 rid :- Nat, n :- Nat, r :- RunRow]
  (=> (step-trace worlds items) (forall [j :- Nat] (= (chain-start (worlds j)) true))
      (forall [j :- Nat] (= (slice-holder-ok (worlds j)) true))
      (l2-fair-selection worlds items rid)
      (= (run-find (worlds n) rid) (Option.some RunRow r)) (= (run-done r) true)
      (Exists (fn [m :- Nat] (And (< n m) (= (run-find (worlds m) rid) (Option.none RunRow))))))
  (intros step chain holder fair found done)
  (exact (l2-eventually-retires worlds rid n r (l2-fair-cleanup-of-selection worlds items rid step chain holder fair) found done)))

(a/theorem l2-measure-absent [w :- World, rid :- Nat]
  (=> (= (slice-holder-ok w) true) (< rid (:next-id w)) (= (run-find w rid) (Option.none RunRow))
      (= (l2-measure rid 0 0 1 w) true))
  (intros holder old absent)
  (apply (l2-measure-intro rid 0 0 1 w (l2-measure-well-formed 0 0 0 2 w holder)))
  (apply (l2-measure-rest-mk rid 0 0 1 w old))
  (apply (all-of-mem RunRow (l2-measure-row rid 0 0 1) (:runs w)))
  (intros r member)
  (have different := (tbl-all-mem RunRow (run-not-id rid) r (:runs w) (rows-none rid (:runs w) absent) member))
  (exact (row-un-gone rid r (slice-holder-ok-row w r holder member) (bnot-true _ different))))

(a/defn retired-after [worlds :- (=> Nat World), rid :- Nat, start :- Nat] Prop
  (forall [n :- Nat, r :- RunRow] (=> (<= start n) (List.Mem r (:runs (worlds n))) (= (:id r) rid) False)))

(a/theorem l2-retirement-persists [worlds :- (=> Nat World), items :- (=> Nat Item), rid :- Nat, start :- Nat]
  (=> (step-trace worlds items) (forall [j :- Nat] (= (chain-start (worlds j)) true))
      (= (l2-measure rid 0 0 1 (worlds start)) true)
      (retired-after worlds rid start))
  (intros step chain gone n r later member id)
  (have h := (l2-trace-measure-mode worlds items rid 0 0 1 start (- n start) step chain gone))
  (have index (= (+ start (- n start)) n)) (omega)
  (rw [index] at h)
  (exact (l2-measure-row-gone rid 0 0 r (l2-measure-row-mem rid 0 0 1 _ r h member) id)))

(a/theorem l2-retirement-census [worlds :- (=> Nat World), ids :- (List Nat)]
  (=> (forall [rid :- Nat] (=> (List.Mem rid ids) (Exists (fn [n :- Nat] (retired-after worlds rid n)))))
      (Exists (fn [n :- Nat] (forall [rid :- Nat] (=> (List.Mem rid ids) (retired-after worlds rid n))))))
  (induction ids)
  (case [nil]
    (intro all)
    (apply (Exists.intro 0))
    (intros rid member)
    (cases member))
  (case [cons head tail ih]
    (intro all)
    (have h := (all head (List.Mem.head tail)))
    (have t := (ih (fn [rid :- Nat, member :- (List.Mem rid tail)] (all rid (List.Mem.tail head member)))))
    (cases h)
    (case [intro nh hh]
      (cases t)
      (case [intro nt ht]
        (apply (Exists.intro (+ nh nt)))
        (intros rid member n r later row id)
        (have after-head (<= nh n)) (omega)
        (have after-tail (<= nt n)) (omega)
        (cases member)
        (case [head] (exact (hh n r after-head row id)))
        (case [tail member] (exact (ht rid member n r after-tail row id)))))))

;; The census must cover every later run, including any admitted cleanup work.
;; Ordinary progress supplies each run's entry into cleanup or its disappearance.
(a/theorem l2-world-quiet-under-census [worlds :- (=> Nat World), items :- (=> Nat Item),
                                       released-at :- Nat, ids :- (List Nat)]
  (=> (step-trace worlds items) (forall [j :- Nat] (= (chain-start (worlds j)) true))
      (forall [j :- Nat] (= (slice-holder-ok (worlds j)) true))
      (forall [j :- Nat] (=> (<= released-at j) (= (:released (worlds j)) true)))
      (Exists (fn [m :- Nat] (forall [j :- Nat] (=> (<= m j) (= (forks-nil (:forks (worlds j))) true)))))
      (forall [j :- Nat, r :- RunRow] (=> (<= released-at j) (List.Mem r (:runs (worlds j))) (List.Mem (:id r) ids)))
      (forall [rid :- Nat] (=> (List.Mem rid ids) (l2-fair-selection worlds items rid)))
      (forall [rid :- Nat] (=> (List.Mem rid ids)
        (Exists (fn [j :- Nat]
          (Or (And (< rid (:next-id (worlds j))) (= (run-find (worlds j) rid) (Option.none RunRow)))
              (Exists (fn [r :- RunRow]
                (And (= (run-find (worlds j) rid) (Option.some RunRow r)) (= (run-done r) true)))))))))
      (Exists (fn [n :- Nat] (And (<= released-at n) (= (world-quiet (worlds n)) true)))))
  (intros step chain holder released markers census fair ordinary)
  (have each (forall [rid :- Nat] (=> (List.Mem rid ids) (Exists (fn [j :- Nat] (retired-after worlds rid j))))))
  (intros rid member)
  (have run := (ordinary rid member))
  (cases run)
  (case [intro j status]
    (cases status)
    (case [inl absent]
      (apply (Exists.intro j))
      (exact (l2-retirement-persists worlds items rid j step chain
               (l2-measure-absent (worlds j) rid (holder j) (And.left absent) (And.right absent)))))
    (case [inr done]
      (cases done)
      (case [intro r hr]
        (have end := (l2-eventually-retires-under-selection worlds items rid j r step chain holder
                     (fair rid member) (And.left hr) (And.right hr)))
        (cases end)
        (case [intro m hm]
          (have rm := (tbl-find-mem RunRow run-id rid r (:runs (worlds j)) (And.left hr)))
          (have id (= (:id r) rid))
          (exact (tbl-find-id RunRow run-id rid r (:runs (worlds j)) (And.left hr)))
          (have initial := (l2-measure-of-done (worlds j) r (holder j) rm (And.right hr)))
          (rw [id] at initial)
          (have tracked := (l2-trace-measure worlds items rid (mu-f r) (mu-z r) j (- m j) step chain initial))
          (have index (= (+ j (- m j)) m)) (have later := (And.left hm)) (omega)
          (rw [index] at tracked)
          (have age := (And.left (l2-measure-rest-parts rid (mu-f r) (mu-z r) 0 (worlds m)
                       (l2-measure-rest-of rid (mu-f r) (mu-z r) 0 (worlds m) tracked))))
          (apply (Exists.intro m))
          (exact (l2-retirement-persists worlds items rid m step chain
                   (l2-measure-absent (worlds m) rid (holder m) age (And.right hm))))))))
  (have all := (l2-retirement-census worlds ids each))
  (cases all)
  (case [intro end retired]
    (cases markers)
    (case [intro m marker]
      (have horizon (Exists (fn [n :- Nat] (And (<= released-at n) (And (<= end n) (<= m n))))))
      (apply (Exists.intro (+ released-at (+ end m))))
      (apply And.intro) (omega) (apply And.intro) (omega) (omega)
      (cases horizon)
      (case [intro n later]
        (have after-release := (And.left later))
        (have after-runs := (And.left (And.right later)))
        (have after-markers := (And.right (And.right later)))
        (have empty (= (:runs (worlds n)) (List.nil RunRow)))
        (cases rows (:runs (worlds n)))
        (case [nil] (rfl))
        (case [cons r rest]
          (have member (List.Mem r (:runs (worlds n)))) (rw [rows]) (exact (List.Mem.head rest))
          (exact (False.elim (retired (:id r) (census n r after-release member) n r after-runs member (rfl)))))
        (apply (Exists.intro n))
        (apply (And.intro after-release))
        (simp only [world-quiet world-runs empty List.length Nat.beq_refl
                    (released n after-release) (marker n after-markers) Bool.and_self])))))

;; ===========================================================================
;; Part F. L5, the safety half
;; ===========================================================================

;; a computation that is demanded (not idle) and whose result is unavailable (not live): dirty or
;; fresh-and-not-live; `comp-dirty` implies it
(a/defn comp-waiting [c :- CompRow] Bool (Bool.and (Bool.not (:idle c)) (Bool.not (comp-live c))))
(a/defn waiting-at [w :- World, y :- Nat] Bool (match (comp-find w y) none false (some d) (comp-waiting d)))
;; no slice is runnable: every run is parked or done, and none holds the slice
(a/defn run-quiet [r :- RunRow] Bool
  (Bool.and (Bool.not (:slice r)) (Bool.or (Nat.beq (:act r) act-parked) (Nat.beq (:act r) act-done))))
(a/defn quiescent [w :- World] Bool (tbl-all run-quiet (:runs w)))
;; the cone: debtors through dep edges and through the unfilled members of the current run
(a/defn csucc [w :- World, x :- Nat] (List Nat) (List.append Nat (dep-debtors (:edges w) x) (blocked-deps w x)))

(a/theorem derive-unmet-member [leaf :- (=> Nat Bool), derived :- (List Nat), ys :- (List Nat)]
  (=> (= (derive-deps-ok leaf derived ys) false)
      (Exists (fn [y :- Nat]
        (And (List.Mem y ys) (And (= (leaf y) false) (= (reach-mem y derived) false))))))
  (induction ys)
  (case [nil] (intro h) (change (= true false) at h) (cases h))
  (case [cons y ys ih]
    (intro h)
    (cases hy (leaf y))
    (case [true]
      (simp only [derive-deps-ok hy Bool.true_or Bool.true_and] at h)
      (have tail := (ih h))
      (cases tail)
      (case [intro z hz]
        (apply (Exists.intro z))
        (exact (And.intro (List.Mem.tail y (And.left hz)) (And.right hz)))))
    (case [false]
      (cases hd (reach-mem y derived))
      (case [false]
        (apply (Exists.intro y))
        (exact (And.intro (List.Mem.head ys) (And.intro hy hd))))
      (case [true]
        (simp only [derive-deps-ok hy hd Bool.false_or Bool.true_and] at h)
        (have tail := (ih h))
        (cases tail)
        (case [intro z hz]
          (apply (Exists.intro z))
          (exact (And.intro (List.Mem.tail y (And.left hz)) (And.right hz))))))))

(a/theorem blocked-converged-all [w :- World] (= (blocked-converged w) true)
  (simp only [blocked-converged blocked-res])
  (apply (derive-run-l-converges (List.cons Nat 0 (blocked-nodes w))
            (blocked-base w) (blocked-deps w) (blocked-leaf w) (blocked-nodes w)))
  (simp only [List.length])
  (omega))

;; A parked vertex outside the blocked fixed point has a non-leaf member
;; outside that fixed point. The member graph must still identify its entity.
(a/theorem l5-unblocked-member [w :- World, x :- Nat]
  (=> (= (reach-mem x (blocked-nodes w)) true)
      (= (blocked-base w x) true)
      (Not (Derive (blocked-base w) (blocked-deps w) (blocked-leaf w) x))
      (Exists (fn [y :- Nat]
        (And (List.Mem y (blocked-deps w x))
          (And (= (blocked-leaf w y) false) (= (reach-mem y (blocked-set w)) false))))))
  (intros node parked not-blocked)
  (cases ready (derive-deps-ok (blocked-leaf w) (blocked-set w) (blocked-deps w x)))
  (case [false] (exact (derive-unmet-member (blocked-leaf w) (blocked-set w) (blocked-deps w x) ready)))
  (case [true]
    (have conv := (blocked-converged-all w))
    (have fixed (= (derive-fresh (blocked-base w) (blocked-deps w) (blocked-leaf w)
                     (blocked-set w) (blocked-nodes w)) (List.nil Nat)))
    (simp only [blocked-converged blocked-res derive-run-l-eq] at conv)
    (simp only [blocked-set blocked-res derive-run-l-eq])
    (exact (derive-loop-fix (blocked-base w) (blocked-deps w) (blocked-leaf w) (blocked-nodes w)
             (List.length (List.cons Nat 0 (blocked-nodes w))) (List.nil Nat) conv))
    (have enabled (= (derive-ok (blocked-base w) (blocked-deps w) (blocked-leaf w) (blocked-set w) x) true))
    (simp only [derive-ok parked ready Bool.and_self])
    (have hit := (derive-fresh-nil (blocked-base w) (blocked-deps w) (blocked-leaf w)
                  (blocked-set w) (blocked-nodes w) fixed x node enabled))
    (exact (False.elim (not-blocked (blocked-sound w x hit))))))

;; Three state facts the proof uses, also run as tripwires (progress_test). h-cur and h-mark are proved
;; through the step (spindel.progress.l5, spindel.inv.marks-step); h-mem is not a step invariant, its replacement
;; h-mem2 is (spindel.inv.members.step) and gives h-mem at a quiescent point (`h-mem-of2`).
;; h-cur: a computation's current run that is done has set its result (done-epoch = epoch);
;; h-mark: a marked edge is a dep edge whose debtor is a waiting computation (marks come from a
;;   computation being marked, settle unmarks);
;; h-mem: an unfilled member of a computation's parked current run is a source or resource, a task
;;   whose current run is parked (the member fires at its completion), or a waiting computation
;;   the creditor has a dep edge on (fast path / settle deliver to a live one).
(a/defn cur-ok [w :- World, c :- CompRow] Bool
  (match (run-find w (:run c)) none true
    (some r) (Bool.or (Bool.not (Nat.beq (:epoch r) (:epoch c)))
               (Bool.or (Bool.not (Nat.beq (:act r) act-done)) (Nat.beq (:done-epoch c) (:epoch c))))))
(a/defn h-cur [w :- World] Bool (tbl-all (cur-ok w) (:comps w)))
(a/defn mark-ok [w :- World, e :- EdgeRow] Bool
  (Bool.or (Bool.not (:marked e)) (Bool.and (Nat.beq (:kind e) ek-dep) (waiting-at w (:debtor e)))))
(a/defn h-mark [w :- World] Bool (tbl-all (mark-ok w) (:edges w)))
(a/defn mem-y-ok [w :- World, x :- Nat, y :- Nat] Bool
  (Bool.or (blocked-leaf w y)
   (Bool.or (Bool.and (task-has w y) (blocked-base w y))
            (Bool.and (waiting-at w y) (reach-mem y (dep-debtors (:edges w) x))))))
(a/defn mem-ok [w :- World, c :- CompRow] Bool
  (Bool.or (Bool.not (blocked-base w (:id c))) (tbl-all (mem-y-ok w (:id c)) (blocked-deps w (:id c)))))
(a/defn h-mem [w :- World] Bool (tbl-all (mem-ok w) (:comps w)))

;; ---- lemmas

(a/theorem dd-mem [es :- (List EdgeRow), x :- Nat, e :- EdgeRow]
  (=> (List.Mem e es) (= (Nat.beq (:creditor e) x) true) (= (Nat.beq (:kind e) ek-dep) true)
      (= (reach-mem (:debtor e) (dep-debtors es x)) true))
  (induction es)
  (case [nil] (intros hm hc hk) (cases hm))
  (case [cons q t ih]
    (intros hm hc hk)
    (cases hm)
    (case [head] (simp only [dep-debtors hc hk Bool.and_self reach-mem Nat.beq_refl]))
    (case [tail hm2]
      (have r := (ih hm2 hc hk))
      (cases hq (Bool.and (Nat.beq (:creditor q) x) (Nat.beq (:kind q) ek-dep)))
      (all_goals (simp [dep-debtors hq reach-mem r])))))

;; a dep debtor of x has a smaller rank (I12, `ranks-ok`)
(a/theorem dd-rank [w :- World, x :- Nat, y :- Nat, es :- (List EdgeRow)]
  (=> (= (tbl-all (rank-edge-ok w) es) true) (= (reach-mem y (dep-debtors es x)) true)
      (= (comp-has w x) true) (= (comp-has w y) true) (< (comp-rank w y) (comp-rank w x)))
  (induction es)
  (case [nil] (intros h1 h2 h3 h4) (simp [dep-debtors reach-mem] at h2))
  (case [cons q t ih]
    (intros h1 h2 h3 h4)
    (simp only [tbl-all Bool.and_eq_true] at h1)
    (cases hq (Bool.and (Nat.beq (:creditor q) x) (Nat.beq (:kind q) ek-dep)))
    (case [false] (simp only [dep-debtors hq] at h2) (exact (ih (And.right h1) h2 h3 h4)))
    (case [true]
      (simp only [dep-debtors hq reach-mem] at h2)
      (cases hb (Nat.beq y (:debtor q)))
      (case [false] (simp only [hb] at h2) (exact (ih (And.right h1) h2 h3 h4)))
      (case [true]
        (simp only [Bool.and_eq_true] at hq)
        (have ec := (Nat.eq_of_beq_eq_true (And.left hq)))
        (have ed := (Nat.eq_of_beq_eq_true hb))
        (have r := (And.left h1))
        (rw [← ec] at h3) (rw [ed] at h4)
        (simp only [rank-edge-ok (And.right hq) h3 h4 Bool.not_true Bool.false_or Nat.blt_eq] at r)
        (rw [ed ← ec]) (exact r)))))

(a/theorem by-rank-eq [w :- World, x :- Nat, m :- CompRow]
  (=> (= (comp-find w x) (Option.some CompRow m)) (= (comp-rank w x) (:rank m)))
  (intro hf) (simp only [comp-rank hf]))
(a/theorem rank-of-find [w :- World, x :- Nat, m :- CompRow]
  (=> (= (comp-find w x) (Option.some CompRow m)) (And (= (comp-has w x) true) (= (comp-rank w x) (:rank m))))
  (intro hf)
  (exact (And.intro (tbl-find-has CompRow comp-id x m (:comps w) hf) (by-rank-eq w x m hf))))

(a/theorem reach-dep [w :- World, c0 :- Nat, x :- Nat, y :- Nat]
  (=> (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) x) (= (reach-mem y (dep-debtors (:edges w) x)) true)
      (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) y))
  (intros hx hy)
  (have m (= (reach-mem y (csucc w x)) true)) (simp only [csucc reach-mem-append hy Bool.true_or])
  (exact (Reach.step (csucc w) (List.cons Nat c0 (List.nil Nat)) x y hx (Iff.mp (reach-mem-iff y (csucc w x)) m))))
(a/theorem reach-blocked [w :- World, c0 :- Nat, x :- Nat, y :- Nat]
  (=> (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) x) (List.Mem y (blocked-deps w x))
      (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) y))
  (intros hx hy)
  (have b := (Iff.mpr (reach-mem-iff y (blocked-deps w x)) hy))
  (have m (= (reach-mem y (csucc w x)) true)) (simp only [csucc reach-mem-append b Bool.or_true])
  (exact (Reach.step (csucc w) (List.cons Nat c0 (List.nil Nat)) x y hx (Iff.mp (reach-mem-iff y (csucc w x)) m))))

(a/theorem count-zero [A :- Type, p :- (=> A Bool), xs :- (List A)]
  (=> (forall [a :- A] (=> (List.Mem a xs) (= (p a) false))) (= (tbl-count p xs) 0))
  (induction xs)
  (case [nil] (intro h) (simp only [tbl-count]))
  (case [cons q t ih]
    (intro h)
    (have h1 := (h q (List.Mem.head t)))
    (have h2 := (ih (fn [a :- A, ha :- (List.Mem a t)] (h a (List.Mem.tail q ha)))))
    (simp only [tbl-count h1 h2])))

(a/theorem dirty-waiting [d :- CompRow] (=> (= (comp-dirty d) true) (= (comp-waiting d) true))
  (intro h) (simp only [comp-dirty Bool.and_eq_true] at h) (simp only [comp-waiting (And.left h) (And.left (And.right h)) Bool.and_self]))

;; the hypotheses of L5 that negate its three conclusions, over the cone of c0
(a/defn none-blocked [w :- World, c0 :- Nat] Prop
  (forall [y :- Nat] (=> (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) y) (Not (Derive (blocked-base w) (blocked-deps w) (blocked-leaf w) y)))))
(a/defn none-eligible [w :- World, c0 :- Nat] Prop
  (forall [y :- Nat, d :- CompRow] (=> (= (comp-find w y) (Option.some CompRow d)) (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) y)
                                       (= (:idle d) false) (= (needs-run w d) true) (= (eligible w d) false))))
(a/defn tasks-blocked [w :- World, c0 :- Nat] Prop
  (forall [y :- Nat] (=> (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) y) (= (task-has w y) true) (= (blocked-base w y) true)
                         (Derive (blocked-base w) (blocked-deps w) (blocked-leaf w) y))))

;; one computation of the cone: if every waiting computation of smaller rank in the cone is
;; excluded, so is this one
(a/theorem l5-step [w :- World, c0 :- Nat, x :- Nat, m :- CompRow]
  (=> (= (chain-start w) true) (= (quiescent w) true) (= (h-cur w) true) (= (h-mark w) true) (= (h-mem w) true)
      (none-blocked w c0) (none-eligible w c0) (tasks-blocked w c0)
      (= (comp-find w x) (Option.some CompRow m)) (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) x)
      (forall [y :- Nat, d :- CompRow] (=> (= (comp-find w y) (Option.some CompRow d)) (< (:rank d) (:rank m))
                                           (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) y) (= (comp-waiting d) false)))
      (= (comp-waiting m) false))
  (intros h hq hc hk hme n1 n2 n3 hf hr ih)
  (simp only [none-blocked] at n1)
  (simp only [none-eligible] at n2)
  (simp only [tasks-blocked] at n3)
  (simp only [quiescent] at hq)
  (simp only [h-cur] at hc)
  (simp only [h-mark] at hk)
  (simp only [h-mem] at hme)
  (have hs := (acts-parked-well-formed w (And.left (chain-start-parts w h))))
  (have pex := (And.left (well-formed-parts w hs)))
  (simp only [pending-exact pending-exact-in] at pex)
  (have hrk := (i12-ranks-ranks w (And.left (And.right (chain-start-parts w h)))))
  (have hm := (tbl-find-mem CompRow comp-id x m (:comps w) hf))
  (have hid := (tbl-find-id CompRow comp-id x m (:comps w) hf))
  (have hid2 (= (:id m) x)) (exact hid)
  (have hfr := (rank-of-find w x m hf))
  ;; a waiting dep debtor of x has a smaller rank and is in the cone: excluded by the IH
  (have small (forall [y :- Nat, d :- CompRow] (=> (= (comp-find w y) (Option.some CompRow d)) (= (reach-mem y (dep-debtors (:edges w) x)) true)
                                                   (= (comp-waiting d) false))))
  (intros y d hd hy)
  (have r2 := (rank-of-find w y d hd))
  (have lt := (dd-rank w x y (:edges w) hrk hy (And.left hfr) (And.left r2)))
  (rw [(And.right hfr) (And.right r2)] at lt)
  (exact (ih y d hd lt (reach-dep w c0 x y hr hy)))
  (cases hw (comp-waiting m))
  (case [false] (rfl))
  (case [true]
    (have wt := hw)
    (simp only [comp-waiting Bool.and_eq_true] at wt)
    (have hidle := (bnot-true _ (And.left wt)))
    (have hlive := (bnot-true _ (And.right wt)))
    (cases hn (needs-run w m))
    ;; needs-run: every dirty dep debtor is excluded, so m is eligible
    (case [true]
      (have pe (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (= (dep-ok-for w (blocked-set w) (:id m) e) true))))
      (intros e he)
      (cases hdo (dep-of (:id m) e))
      (case [false] (simp only [dep-ok-for hdo Bool.not_false Bool.true_or]))
      (case [true]
        (cases hd (comp-find w (:debtor e)))
        (case [none] (simp only [dep-ok-for debtor-settled hd Bool.or_true]))
        (case [some d]
          (have hdo2 := hdo)
          (simp only [dep-of Bool.and_eq_true] at hdo2)
          (have hcx (= (Nat.beq (:creditor e) x) true)) (rw [← hid2]) (exact (And.right hdo2))
          (have dd := (dd-mem (:edges w) x e he hcx (And.left hdo2)))
          (have wd := (small (:debtor e) d hd dd))
          (have nd (= (comp-dirty d) false))
          (cases hdd (comp-dirty d)) (case [false] (rfl)) (case [true] (have c := (dirty-waiting d hdd)) (rw [wd] at c) (simp at c))
          (simp only [dep-ok-for debtor-settled hdo hd nd Bool.not_false Bool.true_or Bool.or_true])))
      (have el (= (eligible w m) true)) (simp only [eligible]) (exact (all-of-mem EdgeRow _ (:edges w) pe))
      (have ne := (n2 x m hf hr hidle hn))
      (rw [el] at ne) (simp at ne))
    (case [false]
      (cases hde (Nat.beq (:done-epoch m) (:epoch m)))
      ;; done-epoch = epoch: every marked in-edge has a waiting debtor of smaller rank, so pending = 0
      (case [true]
        (have mk (forall [e :- EdgeRow] (=> (List.Mem e (:edges w)) (= (marks (:id m) e) false))))
        (intros e he)
        (cases hmk (marks (:id m) e))
        (case [false] (rfl))
        (case [true]
          (simp only [marks Bool.and_eq_true] at hmk)
          (have mo := (tbl-all-mem EdgeRow (mark-ok w) e (:edges w) hk he))
          (simp only [mark-ok (And.right hmk) Bool.not_true Bool.false_or Bool.and_eq_true] at mo)
          (have hcx (= (Nat.beq (:creditor e) x) true)) (rw [← hid2]) (exact (And.left hmk))
          (have dd := (dd-mem (:edges w) x e he hcx (And.left mo)))
          (have wa := (And.right mo))
          (cases hd (comp-find w (:debtor e)))
          (case [none] (simp [waiting-at hd] at wa))
          (case [some d]
            (simp only [waiting-at hd] at wa)
            (have wd := (small (:debtor e) d hd dd))
            (rw [wd] at wa) (simp at wa)))
        (have c0e := (count-zero EdgeRow (marks (:id m)) (:edges w) mk))
        (have pe := (tbl-all-mem CompRow (comp-exact (:edges w)) m (:comps w) pex hm))
        (simp only [comp-exact marked-in c0e] at pe)
        (have lv (= (comp-live m) true)) (simp only [comp-live hidle hde pe Bool.not_false Bool.and_self])
        (rw [lv] at hlive) (simp at hlive))
      ;; otherwise C.run is current: parked (quiescent), so m is Blocked unless a member is not
      (case [false]
        (have rc (= (run-current-of-comp w m) true))
        (cases hb (run-current-of-comp w m)) (case [true] (rfl)) (case [false] (simp [needs-run hde hb] at hn))
        (cases hrf (run-find w (:run m)))
        (case [none] (simp [run-current-of-comp hrf] at rc))
        (case [some r]
          (simp only [run-current-of-comp hrf] at rc)
          (have rm := (tbl-find-mem RunRow run-id (:run m) r (:runs w) hrf))
          (have qr := (tbl-all-mem RunRow run-quiet r (:runs w) hq rm))
          (simp only [run-quiet Bool.and_eq_true Bool.or_eq_true] at qr)
          (have qo := (And.right qr))
          (cases qo)
          (case [inl hp]
            (have hb (= (blocked-base w x) true)) (simp only [blocked-base hf run-parked-of hrf hp rc Bool.and_self])
            (have mo := (tbl-all-mem CompRow (mem-ok w) m (:comps w) hme hm))
            (simp only [mem-ok hid2] at mo)
            (simp only [hb Bool.not_true Bool.false_or] at mo)
            (have hd (forall [y :- Nat] (=> (List.Mem y (blocked-deps w x)) (= (blocked-leaf w y) false) (Derive (blocked-base w) (blocked-deps w) (blocked-leaf w) y))))
            (intros y hy hl)
            (have my := (tbl-all-mem Nat (mem-y-ok w x) y (blocked-deps w x) mo hy))
            (simp only [mem-y-ok hl Bool.false_or Bool.or_eq_true Bool.and_eq_true] at my)
            (cases my)
            (case [inl tk] (exact (n3 y (reach-blocked w c0 x y hr hy) (And.left tk) (And.right tk))))
            (case [inr cp]
              (cases hd2 (comp-find w y))
              (case [none] (have c := (And.left cp)) (simp [waiting-at hd2] at c))
              (case [some d]
                (have c := (And.left cp)) (simp only [waiting-at hd2] at c)
                (have wd := (small y d hd2 (And.right cp)))
                (rw [wd] at c) (simp at c)))
            (exact (False.elim (n1 x hr (Derive.mk (blocked-base w) (blocked-deps w) (blocked-leaf w) x hb hd)))))
          (case [inr hdn]
            (have co := (tbl-all-mem CompRow (cur-ok w) m (:comps w) hc hm))
            (simp only [cur-ok hrf rc hdn Bool.not_true Bool.false_or] at co)
            (rw [co] at hde) (simp at hde)))))))

(a/theorem lt-of-lt-succ [a :- Nat, b :- Nat, k :- Nat] (=> (< a b) (< b (+ k 1)) (< a k)) (intros h1 h2) (omega))

;; well-founded by rank (I12): induction on a bound of the computation's rank
(a/theorem l5-core [w :- World, c0 :- Nat, h :- (= (chain-start w) true), hq :- (= (quiescent w) true), hc :- (= (h-cur w) true),
                    hk :- (= (h-mark w) true), hme :- (= (h-mem w) true),
                    n1 :- (none-blocked w c0), n2 :- (none-eligible w c0), n3 :- (tasks-blocked w c0), n :- Nat]
  (forall [x :- Nat, m :- CompRow] (=> (= (comp-find w x) (Option.some CompRow m)) (< (:rank m) n)
                                       (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) x) (= (comp-waiting m) false)))
  (induction n)
  (case [zero] (intros x m hf hlt hr) (exact (absurd hlt (Nat.not_lt_zero _))))
  (case [succ k ih]
    (intros x m hf hlt hr)
    (exact (l5-step w c0 x m h hq hc hk hme n1 n2 n3 hf hr
             (fn [y :- Nat, d :- CompRow, hd :- (= (comp-find w y) (Option.some CompRow d)), hl :- (< (:rank d) (:rank m)),
                  hy :- (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) y)]
               (ih y d hd (lt-of-lt-succ (:rank d) (:rank m) k hl hlt) hy))))))

;; Theorem (L5, safety half): in a quiescent world (no runnable slice), a demanded computation c0
;; whose result is unavailable (not idle, not live; in particular a dirty one) has in its cone
;; (dep debtors and unfilled members, transitively) an entity that is Blocked (§4.5.6, the least
;; fixpoint `Derive`, i.e. blocked on non-computation debtors), or an eligible needs-run
;; computation (T11 can run it), or a task whose current run is parked and that is not Blocked.
;; Stated contrapositively: the three negations are absurd. The task alternative alone does
;; not imply a cyclic wait. Given the state facts
;; h-cur, h-mark, h-mem as premises; `l5-safety-total` (spindel.inv.members.step) discharges them on chain worlds.
(a/theorem l5-safety [w :- World, c0 :- Nat, c :- CompRow]
  (=> (= (chain-start w) true) (= (quiescent w) true) (= (h-cur w) true) (= (h-mark w) true) (= (h-mem w) true)
      (= (comp-find w c0) (Option.some CompRow c)) (= (comp-waiting c) true)
      (none-blocked w c0) (none-eligible w c0) (tasks-blocked w c0) False)
  (intros h hq hc hk hme hf hw n1 n2 n3)
  (have r0 (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) c0))
  (exact (Reach.root (csucc w) (List.cons Nat c0 (List.nil Nat)) c0 (List.Mem.head (List.nil Nat))))
  (have z := (l5-core w c0 h hq hc hk hme n1 n2 n3 (+ (:rank c) 1) c0 c hf (Nat.lt_succ_self (:rank c)) r0))
  (rw [z] at hw) (simp at hw))

(a/theorem l5-dirty [w :- World, c0 :- Nat, c :- CompRow]
  (=> (= (chain-start w) true) (= (quiescent w) true) (= (h-cur w) true) (= (h-mark w) true) (= (h-mem w) true)
      (= (comp-find w c0) (Option.some CompRow c)) (= (comp-dirty c) true)
      (none-blocked w c0) (none-eligible w c0) (tasks-blocked w c0) False)
  (intros h hq hc hk hme hf hd n1 n2 n3)
  (exact (l5-safety w c0 c h hq hc hk hme hf (dirty-waiting c hd) n1 n2 n3)))

(a/theorem last-cleanup-slice-retirable [r :- RunRow, head :- Finalizer]
  (=> (= (:act r) act-done) (= (:finalizers r) (List.cons Finalizer head (List.nil Finalizer)))
      (= (:resources r) (List.nil Nat)) (= (retirable (run-fin-pop-end r)) true))
  (intros hd hf hz)
  (simp only [retirable run-fin-pop-end hd hf hz fins-tail fins-empty nats-empty
              Nat.beq_refl Bool.not_false Bool.and_self]))

(a/defn l5-dispatchable [w :- World, cid :- Nat] Bool
  (match (comp-find w cid)
    none false
    (some c) (dispatchable w c (:next-id w))))

(a/theorem l5-dispatch-accepted [w :- World, cid :- Nat]
  (=> (= (l5-dispatchable w cid) true)
      (= (:accepted (world-step w (Item.dispatch-comp cid (:next-id w)))) true))
  (intro h)
  (cases hc (comp-find w cid))
  (case [none] (simp [l5-dispatchable hc] at h))
  (case [some c]
    (simp only [l5-dispatchable hc] at h)
    (have hr (= (:accepted (transition w (Item.dispatch-comp cid (:next-id w)))) true))
    (simp only [transition t11-dispatch hc h accept])
    (have hh (= (host-item (Item.dispatch-comp cid (:next-id w))) false)) (rfl)
    (simp only [world-step then-rule-r raw (host-guarded-transition-non-host w _ hh) then-cancel-losers hr accept])))

;; Weak fairness of T11 selection for one computation: continuous eligibility
;; from a suffix implies that the scheduler selects its correctly addressed item.
(a/defn l5-fair-selection [worlds :- (=> Nat World), items :- (=> Nat Item), cid :- Nat] Prop
  (forall [n :- Nat]
    (=> (forall [m :- Nat] (=> (<= n m) (= (l5-dispatchable (worlds m) cid) true)))
        (Exists (fn [m :- Nat]
          (And (<= n m) (= (items m) (Item.dispatch-comp cid (:next-id (worlds m))))))))))

(a/theorem l5-eventually-dispatches [worlds :- (=> Nat World), items :- (=> Nat Item), cid :- Nat, n :- Nat]
  (=> (l5-fair-selection worlds items cid)
      (forall [m :- Nat] (=> (<= n m) (= (l5-dispatchable (worlds m) cid) true)))
      (Exists (fn [m :- Nat]
        (And (<= n m)
             (And (= (items m) (Item.dispatch-comp cid (:next-id (worlds m))))
                  (= (:accepted (world-step (worlds m) (items m))) true))))))
  (intros fair enabled)
  (have chosen := (fair n enabled))
  (cases chosen)
  (case [intro m hm]
    (apply (Exists.intro m))
    (have ha (= (:accepted (world-step (worlds m) (items m))) true))
    (rw [(And.right hm)])
    (exact (l5-dispatch-accepted (worlds m) cid (enabled m (And.left hm))))
    (exact (And.intro (And.left hm) (And.intro (And.right hm) ha)))))
