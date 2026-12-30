(ns ^:ansatz/lean spindel.proof.progress.dispatch
  "Selection of one queued executor submission, starting at its admission.
   Each n indexes a selection, ignoring intervening arrivals. Selected
   means the submission has been selected by n. Older counts
   its account's FIFO predecessors, ahead counts accounts before its own.
   Serving a predecessor may reset ahead to any finite number.

   The premise requires continued selections while waiting and a queue
   implementation that respects the two ranks. Even a selected drainer
   can lose its gate. L2 and L5 concern accepted world transitions and
   still require their own fairness assumptions."
  (:require [ansatz.core :as a]))

(a/load-init!)

(a/theorem dispatch-by-rank
  [older :- (=> Nat Nat), ahead :- (=> Nat Nat), selected :- (=> Nat Prop), bound :- Nat]
  (=> (forall [n :- Nat]
        (Or (selected n)
            (Or (< (older (+ n 1)) (older n))
                (And (= (older (+ n 1)) (older n)) (< (ahead (+ n 1)) (ahead n))))))
      (forall [n :- Nat] (=> (< (older n) bound) (Exists selected))))
  (intro step)
  (induction bound)
  (case [zero] (intros n h) (omega))
  (case [succ k outer]
    (have visit (forall [limit :- Nat, n :- Nat]
                  (=> (< (older n) (Nat.succ k)) (< (ahead n) limit) (Exists selected))))
    (intro limit)
    (induction limit)
    (case [zero] (intros n h impossible) (omega))
    (case [succ j inner]
      (intros n h distance)
      (have next := (step n))
      (cases next)
      (case [inl hit] (exact (Exists.intro n hit)))
      (case [inr miss]
        (cases miss)
        (case [inl own] (apply (outer (+ n 1))) (omega))
        (case [inr other]
          (have same := (And.left other))
          (have closer := (And.right other))
          (apply (inner (+ n 1))) (omega) (omega))))
    (intros n h)
    (exact (visit (Nat.succ (ahead n)) n h (Nat.lt_succ_self (ahead n))))))

(a/theorem dispatch-eventually-selected
  [older :- (=> Nat Nat), ahead :- (=> Nat Nat), selected :- (=> Nat Prop)]
  (=> (forall [n :- Nat]
        (Or (selected n)
            (Or (< (older (+ n 1)) (older n))
                (And (= (older (+ n 1)) (older n)) (< (ahead (+ n 1)) (ahead n))))))
      (Exists selected))
  (intro step)
  (exact (dispatch-by-rank older ahead selected (Nat.succ (older 0)) step 0 (Nat.lt_succ_self (older 0)))))
