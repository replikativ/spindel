(ns ^:ansatz/lean spindel.world-close
  "Owner ingress refines the C1 completion test. Token identities name
   reservations (including an unpublished holder or a transfer reservation).
   Releasing a holder does not consume its token."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]))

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

(a/defn terminal-close [c :- CloseLedger, local-ready :- Bool] Bool
  (Bool.and (:requested c) (Bool.and local-ready (Nat.beq (:debt c) 0))))

;; Holder publication and disposal are independent of owner ingress. A
;; strong holder can represent a child scheduled for close; weak live
;; markers and queued publications need no additional strong holder.
(a/defn holds-reachable [c :- CloseLedger, held :- (=> Nat Bool)] Prop
  (forall [i :- Nat] (=> (= (held i) true) (= (nat-mem i (:tokens c)) true))))

(a/defn hold-for-close [c :- CloseLedger, held :- (=> Nat Bool), token :- Nat, i :- Nat] Bool
  (if (Nat.beq token i) (nat-mem i (:tokens c)) (held i)))

(a/defn drop-close-holder [held :- (=> Nat Bool), token :- Nat, i :- Nat] Bool
  (if (Nat.beq token i) false (held i)))
