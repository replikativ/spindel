(ns ^:ansatz/lean spindel.v2.world-close
  "Owner ingress refines the C1 completion test. Token identities name
   reservations (including an unpublished holder or a transfer reservation).
   Releasing a holder does not consume its token."
  (:require [ansatz.core :as a]
            [spindel.v2.state :refer :all]))

(a/structure CloseLedger [] (requested Bool) (tokens (List Nat)) (debt Nat))

(a/defn close-request [c :- CloseLedger] CloseLedger
  (CloseLedger.mk true (:tokens c) (:debt c)))

(a/defn close-reserve [c :- CloseLedger, token :- Nat, admitted :- Bool] CloseLedger
  (if (Bool.or (Bool.not admitted) (nat-mem token (:tokens c))) c
    (CloseLedger.mk (:requested c) (List.cons Nat token (:tokens c)) (Nat.succ (:debt c)))))

(a/defn remove-ack [token :- Nat, xs :- (List Nat)] (List Nat)
  (match xs nil (List.nil Nat)
    (cons h t) (if (Nat.beq h token) t (List.cons Nat h (remove-ack token t)))))

(a/defn close-ack [c :- CloseLedger, token :- Nat] CloseLedger
  (if (nat-mem token (:tokens c))
    (CloseLedger.mk (:requested c) (remove-ack token (:tokens c)) (- (:debt c) 1)) c))

(a/defn debt-balanced [c :- CloseLedger] Prop
  (= (:debt c) (List.length Nat (:tokens c))))

(a/theorem ack-length [token :- Nat, xs :- (List Nat)]
  (=> (= (nat-mem token xs) true)
      (= (Nat.succ (List.length Nat (remove-ack token xs))) (List.length Nat xs)))
  (induction xs)
  (case [nil] (simp [nat-mem]))
  (case [cons h t ih]
    (cases hb (Nat.beq h token))
    (case [true] (simp [nat-mem remove-ack hb List.length]))
    (case [false] (intro hm) (simp only [nat-mem hb] at hm)
      (have e := (ih hm)) (simp only [remove-ack hb List.length]) (omega))))

(a/theorem empty-debt-balanced []
  (debt-balanced (CloseLedger.mk false (List.nil Nat) 0)) (rfl))

(a/theorem request-balanced [c :- CloseLedger]
  (=> (debt-balanced c) (debt-balanced (close-request c))) (intro h) (exact h))

(a/theorem reserve-balanced [c :- CloseLedger, token :- Nat, admitted :- Bool]
  (=> (debt-balanced c) (debt-balanced (close-reserve c token admitted)))
  (intro h)
  (cases hb (Bool.or (Bool.not admitted) (nat-mem token (:tokens c))))
  (case [true] (simp only [close-reserve hb]) (exact h))
  (case [false] (simp only [debt-balanced close-reserve hb List.length])
    (simp only [debt-balanced] at h) (omega)))

(a/theorem ack-balanced [c :- CloseLedger, token :- Nat]
  (=> (debt-balanced c) (debt-balanced (close-ack c token)))
  (intro h) (cases hb (nat-mem token (:tokens c)))
  (case [false] (simp only [close-ack hb]) (exact h))
  (case [true] (have e := (ack-length token (:tokens c) hb))
    (simp only [debt-balanced] at h)
    (simp only [close-ack hb debt-balanced]) (omega)))

(a/defn terminal-close [c :- CloseLedger, local-ready :- Bool] Bool
  (Bool.and (:requested c) (Bool.and local-ready (Nat.beq (:debt c) 0))))

(a/theorem terminal-close-sound [c :- CloseLedger, local-ready :- Bool]
  (=> (debt-balanced c) (= (terminal-close c local-ready) true)
      (And (= local-ready true) (= (:tokens c) (List.nil Nat))))
  (intros h ready)
  (simp only [terminal-close Bool.and_eq_true Nat.beq_eq] at ready)
  (constructor)
  (exact (And.left (And.right ready)))
  (have hz := (And.right (And.right ready)))
  (simp only [debt-balanced] at h)
  (cases xs (:tokens c))
  (case [nil] (rfl))
  (case [cons a t] (rw [xs] at h) (simp only [List.length] at h) (omega)))

;; Holder publication and disposal are independent of owner ingress. A
;; strong holder can represent a child scheduled for close; weak live
;; markers and queued publications need no additional strong holder.
(a/defn holds-reachable [c :- CloseLedger, held :- (=> Nat Bool)] Prop
  (forall [i :- Nat] (=> (= (held i) true) (= (nat-mem i (:tokens c)) true))))

(a/defn hold-for-close [c :- CloseLedger, held :- (=> Nat Bool), token :- Nat, i :- Nat] Bool
  (if (Nat.beq token i) (nat-mem i (:tokens c)) (held i)))

(a/defn drop-close-holder [held :- (=> Nat Bool), token :- Nat, i :- Nat] Bool
  (if (Nat.beq token i) false (held i)))

(a/theorem hold-reachable [c :- CloseLedger, held :- (=> Nat Bool), token :- Nat]
  (=> (holds-reachable c held) (holds-reachable c (hold-for-close c held token)))
  (intros h i)
  (cases hb (Nat.beq token i))
  (case [true] (simp only [hold-for-close hb]) (intro hm) (exact hm))
  (case [false] (simp only [hold-for-close hb]) (exact (h i))))

(a/theorem remove-ack-other [token :- Nat, i :- Nat, xs :- (List Nat)]
  (=> (= (Nat.beq token i) false)
      (= (nat-mem i (remove-ack token xs)) (nat-mem i xs)))
  (intro h)
  (induction xs)
  (case [nil] (rfl))
  (case [cons a t ih]
    (cases hb (Nat.beq a token))
    (case [true] (have e := (Nat.eq_of_beq_eq_true hb)) (subst a)
      (simp only [remove-ack Nat.beq_refl nat-mem h]))
    (case [false] (simp only [remove-ack hb nat-mem ih]))))

(a/theorem ack-holders-reachable [c :- CloseLedger, held :- (=> Nat Bool), token :- Nat]
  (=> (holds-reachable c held)
      (holds-reachable (close-ack c token) (drop-close-holder held token)))
  (intros h i)
  (cases hb (Nat.beq token i))
  (case [true] (simp [drop-close-holder hb]))
  (case [false]
    (simp only [drop-close-holder hb])
    (cases hm (nat-mem token (:tokens c)))
    (case [false] (simp only [close-ack hm]) (exact (h i)))
    (case [true] (simp only [close-ack hm (remove-ack-other token i (:tokens c) hb)]) (exact (h i)))))

(a/theorem reserve-holders-reachable [c :- CloseLedger, held :- (=> Nat Bool), token :- Nat, admitted :- Bool]
  (=> (holds-reachable c held) (holds-reachable (close-reserve c token admitted) held))
  (intros h i hi)
  (cases hb (Bool.or (Bool.not admitted) (nat-mem token (:tokens c))))
  (case [true] (simp only [close-reserve hb]) (exact (h i hi)))
  (case [false] (cases he (Nat.beq token i))
    (all_goals (simp only [close-reserve hb nat-mem he (h i hi)]))))

(a/theorem terminal-holds-no-child [c :- CloseLedger, ready :- Bool, held :- (=> Nat Bool), i :- Nat]
  (=> (debt-balanced c) (= (terminal-close c ready) true) (holds-reachable c held)
      (= (held i) false))
  (intros debt terminal hh)
  (have empty := (And.right (terminal-close-sound c ready debt terminal)))
  (cases hi (held i))
  (case [false] (rfl))
  (case [true] (have hm := (hh i hi)) (simp [empty nat-mem] at hm)))

(a/theorem terminal-was-requested [c :- CloseLedger, ready :- Bool]
  (=> (= (terminal-close c ready) true) (= (:requested c) true))
  (intro h) (simp only [terminal-close Bool.and_eq_true] at h)
  (exact (And.left h)))
