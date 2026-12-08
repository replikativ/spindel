(ns ^:ansatz/lean spindel.proof.util
  "The theorems about spindel.util, whose definitions stay in spindel.util
  (which loads no proof)."
  (:require [ansatz.core :as a]
            [spindel.util :refer :all]))

(a/theorem nbeq-ne [a :- Nat, b :- Nat] (=> (Not (= a b)) (= (Nat.beq a b) false))
  (intro hne)
  (cases hab (Nat.beq a b))
  (rfl)
  (exact (absurd (Nat.eq_of_beq_eq_true hab) hne)))

(a/theorem fupd-same [A :- Type :implicit, f :- (=> Nat A), k :- Nat, v :- A]
  (= (fupd f k v k) v)
  (simp only [fupd Nat.beq_refl]))

(a/theorem fupd-other [A :- Type :implicit, f :- (=> Nat A), k :- Nat, v :- A, x :- Nat]
  (=> (Not (= x k)) (= (fupd f k v x) (f x)))
  (intro h) (simp only [fupd (nbeq-ne x k h)]))
