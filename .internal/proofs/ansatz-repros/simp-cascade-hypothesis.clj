(ns ^:ansatz/lean simp-cascade-hypothesis
  (:require [ansatz.core :as a]))

(a/load-init!)
(a/structure Pending [] (value Nat) (jobs (List Nat)))

(a/defn pending-step [fuel :- (List Nat), w :- Nat, js :- (List Nat)] Pending
  (match fuel
    nil (Pending.mk w js)
    (cons h t) (pending-step t (+ w 1) js)))

(a/defn jobs-gone [js :- (List Nat)] Bool
  (match js nil true (cons h t) false))

(a/theorem false-jobs [w :- Nat, j :- Nat, js :- (List Nat)]
  (=> (= (jobs-gone (:jobs (pending-step (List.nil Nat) w (List.cons Nat j js)))) true) False)
  (intro h)
  (simp [pending-step jobs-gone] at h))
