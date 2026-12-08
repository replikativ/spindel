(ns ^:ansatz/lean spindel.proof.cleanup
  "The theorems about spindel.cleanup, whose definitions stay in spindel.cleanup
  (which loads no proof)."
  (:require [ansatz.core :as a]
            [spindel.cleanup :refer :all]))

(a/theorem waiting-cannot-exit [b :- FinalizerBody, q :- CleanupWait]
  (= (exit-boundary (LexicalBoundary.waiting b q)) (LexicalBoundary.waiting b q))
  (rfl))

(a/theorem waiting-cannot-reenter [b :- FinalizerBody, next :- FinalizerBody, q :- CleanupWait]
  (= (enter-boundary (LexicalBoundary.waiting b q) next) (LexicalBoundary.waiting b q))
  (rfl))

(a/theorem waiting-cannot-reregister [b :- FinalizerBody, q :- CleanupWait, next :- CleanupWait]
  (= (wait-boundary (LexicalBoundary.waiting b q) next) (LexicalBoundary.waiting b q))
  (rfl))

(a/theorem stale-completion-inert [b :- FinalizerBody, q :- CleanupWait, world :- Nat, t :- CleanupToken, e :- Bool]
  (=> (= (same-token (:token q) t) false)
      (= (complete-boundary (LexicalBoundary.waiting b q) world t e)
         (CleanupDispatch.mk (LexicalBoundary.waiting b q) (Option.none Nat))))
  (intro h) (simp only [complete-boundary h]))

(a/theorem consumed-completion-inert [b :- FinalizerBody, q :- CleanupWait, world :- Nat, t :- CleanupToken,
                                     later :- CleanupToken, e :- Bool, later-error :- Bool]
  (=> (= (same-token (:token q) t) true)
      (= (:resume (complete-boundary (:boundary (complete-boundary (LexicalBoundary.waiting b q) world t e))
                                     world later later-error))
         (Option.none Nat)))
  (intro h) (simp only [complete-boundary h]))

(a/theorem inherited-completion-uses-error [b :- FinalizerBody, q :- CleanupWait, world :- Nat, t :- CleanupToken, e :- Bool]
  (=> (= (same-token (:token q) t) true) (= (Nat.beq world (:origin t)) false)
      (= (:resume (complete-boundary (LexicalBoundary.waiting b q) world t e))
         (Option.some Nat (:failure q))))
  (intros h ho) (simp only [complete-boundary h ho Bool.false_and]))

;; I6 at the opaque boundary: ingress can select a continuation only from
;; the waiter that the live boundary already holds. The notification carries
;; a token and an outcome tag, never a continuation.
(a/theorem sealed-continuation-placement [old :- LexicalBoundary, world :- Nat,
                                         token :- CleanupToken, failed :- Bool, k :- Nat]
  (=> (= (:resume (complete-boundary old world token failed)) (Option.some Nat k))
      (match old
        (inactive) False
        (executing body) False
        (waiting body q) (Or (= (:success q) k) (= (:failure q) k))))
  (cases old)
  (case [inactive] (simp [complete-boundary]))
  (case [executing b] (simp [complete-boundary]))
  (case [waiting b q]
    (intro hh)
    (cases h (same-token (:token q) token))
    (case [false] (simp [complete-boundary h] at hh))
    (case [true]
      (cases hl (Bool.and (Nat.beq world (:origin token)) (Bool.not failed)))
      (case [false]
        (apply Or.inr)
        (simp only [complete-boundary h hl Option.some.injEq] at hh) (exact hh))
      (case [true]
        (apply Or.inl)
        (simp only [complete-boundary h hl Option.some.injEq] at hh) (exact hh)))))

(a/theorem failed-finalizer-keeps-body-cause [b :- FinalizerBody, prior :- (List Nat), error :- Nat]
  (=> (= (:tag b) 2)
      (= (select-exit b prior true error false)
         (ExitControl.unwind (LexicalResult.mk 2 (:value b)
                              (List.append Nat prior (List.cons Nat error (List.nil Nat)))) (:failure b))))
  (intro h) (simp only [select-exit h Nat.beq_refl]))

(a/theorem finalizer-recovery-cannot-undo-cancellation [b :- FinalizerBody, prior :- (List Nat), v :- Nat]
  (= (select-exit b prior false v true) (ExitControl.cancelled prior (:failure b)))
  (rfl))

(a/theorem registering-shares-adapter [qs :- (List Nat), claim :- (Option Nat), observer :- Nat]
  (= (:register (adapter-observe (AdapterState.registering qs claim) observer)) false) (rfl))

(a/theorem registering-preserves-first-claim [qs :- (List Nat), first :- Nat, later :- Nat]
  (= (adapter-claim (AdapterState.registering qs (Option.some Nat first)) later)
     (adapter-idle (AdapterState.registering qs (Option.some Nat first)))) (rfl))

(a/theorem late-return-delivers-and-withdraws [qs :- (List Nat), first :- Nat]
  (= (adapter-return (AdapterState.registering qs (Option.some Nat first)) true)
     (AdapterStep.mk (AdapterState.settled first) false true first qs)) (rfl))

(a/theorem repeated-return-inert [v :- Nat, detachable :- Bool]
  (= (adapter-return (AdapterState.settled v) detachable) (adapter-idle (AdapterState.settled v))) (rfl))
