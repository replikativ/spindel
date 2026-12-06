(ns ^:ansatz/lean spindel.cleanup
  "Lexical finalizer control. A descriptor is copyable. The ingress token
   identifies one observation and carries no continuation or physical control."
  (:require [ansatz.core :as a]))

(a/load-init!)

(a/structure CleanupToken [] (origin Nat) (run Nat) (region Nat) (sequence Nat))
(a/structure CleanupWait [] (token CleanupToken) (operation Nat) (owner-world Nat) (resource Nat) (joining Bool) (success Nat) (failure Nat))
(a/structure FinalizerBody [] (region Nat) (tag Nat) (value Nat) (success Nat) (failure Nat) (prior (List Nat)))
(a/inductive LexicalBoundary []
  (inactive)
  (executing [body FinalizerBody])
  (waiting [body FinalizerBody] [wait CleanupWait]))

(a/defn same-token [a :- CleanupToken, b :- CleanupToken] Bool
  (Bool.and (Nat.beq (:origin a) (:origin b))
            (Bool.and (Nat.beq (:run a) (:run b))
                      (Bool.and (Nat.beq (:region a) (:region b))
                                (Nat.beq (:sequence a) (:sequence b))))))

(a/defn enter-boundary [old :- LexicalBoundary, body :- FinalizerBody] LexicalBoundary
  (match old (inactive) (LexicalBoundary.executing body)
         (executing b) old (waiting b q) old))

(a/defn wait-boundary [old :- LexicalBoundary, q :- CleanupWait] LexicalBoundary
  (match old (inactive) old
         (executing b) (if (Nat.beq (:region b) (:region (:token q)))
                         (LexicalBoundary.waiting b q) old)
         (waiting b prior) old))

;; Validating the origin of an existing observation in a fork selects its
;; error continuation even if a matching success was already queued.
(a/structure CleanupDispatch [] (boundary LexicalBoundary) (resume (Option Nat)))
(a/defn complete-boundary [old :- LexicalBoundary, world :- Nat, token :- CleanupToken, failed :- Bool] CleanupDispatch
  (match old
    (inactive) (CleanupDispatch.mk old (Option.none Nat))
    (executing b) (CleanupDispatch.mk old (Option.none Nat))
    (waiting b q)
    (if (same-token (:token q) token)
      (CleanupDispatch.mk (LexicalBoundary.executing b)
                          (Option.some Nat (if (Bool.and (Nat.beq world (:origin token)) (Bool.not failed))
                                             (:success q) (:failure q))))
      (CleanupDispatch.mk old (Option.none Nat)))))

(a/defn exit-boundary [old :- LexicalBoundary] LexicalBoundary
  (match old (inactive) old (executing b) LexicalBoundary.inactive (waiting b q) old))

;; Outcomes remain opaque. The primary error and lexical failures are
;; separate so an outer cleanup cannot replace the protected body cause.
(a/structure LexicalResult [] (tag Nat) (value Nat) (failures (List Nat)))
(a/inductive ExitControl []
  (returned [result LexicalResult] [continuation Nat])
  (unwind [result LexicalResult] [continuation Nat])
  (cancelled [failures (List Nat)] [continuation Nat]))

(a/defn select-exit [body :- FinalizerBody, prior :- (List Nat), cleanup-error :- Bool,
                     error :- Nat, cancelled :- Bool] ExitControl
  (let [failures (if cleanup-error (List.append Nat prior (List.cons Nat error (List.nil Nat))) prior)]
    (if cancelled (ExitControl.cancelled failures (:failure body))
      (if (Nat.beq (:tag body) 2)
        (ExitControl.unwind (LexicalResult.mk 2 (:value body) failures) (:failure body))
        (if cleanup-error (ExitControl.unwind (LexicalResult.mk 2 error (List.nil Nat)) (:failure body))
          (ExitControl.returned (LexicalResult.mk 1 (:value body) prior) (:success body)))))))

(a/structure CloseFailure [] (run Nat) (region Nat) (release Nat) (error Nat))

;; One run executes serially, including its nested finalizers. Place a new
;; failure after that run's previous exits and before every later run.
(a/defn report-failure [f :- CloseFailure, report :- (List CloseFailure)] (List CloseFailure)
  (match report nil (List.cons CloseFailure f (List.nil CloseFailure))
    (cons h t) (if (Nat.blt (:run f) (:run h)) (List.cons CloseFailure f report)
                 (List.cons CloseFailure h (report-failure f t)))))

;; Per-operation arbitration, shared by all T24 observers at its origin.
;; Observer ids stand for sealed waiter tokens; values are opaque outcome ids.
(a/inductive AdapterState []
  (cold)
  (registering [observers (List Nat)] [claim (Option Nat)])
  (armed [observers (List Nat)] [detachable Bool])
  (settled [value Nat]))

(a/structure CleanupDeclaration [] (identity Nat) (origin Nat) (owner Nat) (resource Nat) (lineage (List Nat)))

(a/defn adapter-settled [s :- AdapterState] Bool
  (match s (cold) false (registering qs v) false (armed qs d) false (settled v) true))

(a/structure AdapterStep [] (state AdapterState) (register Bool) (withdraw Bool)
             (value Nat) (observers (List Nat)))

(a/defn adapter-idle [s :- AdapterState] AdapterStep
  (AdapterStep.mk s false false 0 (List.nil Nat)))

(a/defn adapter-observe [s :- AdapterState, observer :- Nat] AdapterStep
  (let [one (List.cons Nat observer (List.nil Nat))]
    (match s
      (cold) (AdapterStep.mk (AdapterState.registering one (Option.none Nat)) true false 0 (List.nil Nat))
      (registering qs claim) (adapter-idle (AdapterState.registering (List.append Nat qs one) claim))
      (armed qs detachable) (adapter-idle (AdapterState.armed (List.append Nat qs one) detachable))
      (settled v) (AdapterStep.mk s false false v one))))

(a/defn adapter-dispatch [qs :- (List Nat), value :- Nat, detachable :- Bool] AdapterStep
  (AdapterStep.mk (AdapterState.settled value) false detachable value qs))

(a/defn adapter-claim [s :- AdapterState, value :- Nat] AdapterStep
  (match s
    (cold) (adapter-idle s)
    (registering qs prior)
    (match prior none (adapter-idle (AdapterState.registering qs (Option.some Nat value)))
           (some earlier) (adapter-idle s))
    (armed qs detachable) (adapter-dispatch qs value detachable)
    (settled v) (adapter-idle s)))

(a/defn adapter-return [s :- AdapterState, detachable :- Bool] AdapterStep
  (match s
    (cold) (adapter-idle s)
    (registering qs prior)
    (match prior none (adapter-idle (AdapterState.armed qs detachable))
           (some v) (adapter-dispatch qs v detachable))
    (armed qs d) (adapter-idle s)
    (settled v) (adapter-idle s)))
