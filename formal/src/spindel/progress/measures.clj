(ns ^:ansatz/lean spindel.progress.measures
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.progress.measures."
  (:require [ansatz.core :as a]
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
            [spindel.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.inv.base :refer :all]))

;; ===========================================================================
;; Part A. The measure and the bundle
;; ===========================================================================

;; C1: a region weighs 2 (its `finally-exit`, then its clause's `finally-leave`), a running clause 1
(a/defn fin-w [fz :- Finalizer] Nat (if (fin-region fz) 2 1))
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

;; x is untracked: the mode is off, or x is not the tracked id
(a/defn untracked [mux :- Nat, mg :- Nat, x :- Nat] Bool (Bool.or (Nat.blt 1 mg) (Bool.not (Nat.beq x mux))))

;; mu-f on the raw fields
(a/defn mfv [fs :- (List Finalizer), s :- Bool] Nat (+ (fins-len fs) (if (Bool.or (Bool.not (fins-empty fs)) s) 1 0)))

;; the scheduling choice gives the slice to an alive run, `finalize` to a cleanup-ready one
(a/defn q-alive [r :- RunRow] Bool (Bool.not (run-done r)))
(a/defn q-cleanup [r :- RunRow] Bool (Bool.and (run-unwinding r) (Bool.not (fins-empty (:finalizers r)))))

;; ===========================================================================
;; Part E. L2: the measure lemmas
;; ===========================================================================

(a/defn mu-bound [mf :- Nat, mz :- Nat, r :- RunRow] Bool
  (Bool.and (run-done r) (Bool.and (Nat.ble (mu-f r) mf) (Nat.ble (mu-z r) mz))))

(a/defn q-fx [mf :- Nat, mz :- Nat, q :- RunRow] Bool
  (Bool.and (run-done q) (Bool.and (:slice q) (Bool.and (Bool.not (finally-exit-refused (:finalizers q)))
   (Bool.and (Nat.beq (mu-f q) mf) (Nat.beq (mu-z q) mz))))))
(a/defn q-fl [mf :- Nat, mz :- Nat, q :- RunRow] Bool
  (Bool.and (run-done q) (Bool.and (:slice q) (Bool.and (Bool.not (finally-leave-refused (:finalizers q)))
   (Bool.and (Nat.beq (mu-f q) mf) (Nat.beq (mu-z q) mz))))))

(a/defn run-not-id [x :- Nat, r :- RunRow] Bool (Bool.not (Nat.beq (:id r) x)))

(a/defn q-sx [mz :- Nat, q :- RunRow] Bool (Bool.and (exit-ready q) (Nat.beq (mu-z q) mz)))

(a/defn q-ack [z :- Nat, mf :- Nat, mz :- Nat, q :- RunRow] Bool
  (Bool.and (run-done q) (Bool.and (Nat.beq (mu-f q) mf) (Bool.and (Nat.beq (mu-z q) mz) (nat-mem z (:resources q))))))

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

(a/defn step-trace [worlds :- (=> Nat World), items :- (=> Nat Item)] Prop
  (forall [n :- Nat] (= (worlds (+ n 1)) (:world (world-step (worlds n) (items n))))))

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

(a/defn retired-after [worlds :- (=> Nat World), rid :- Nat, start :- Nat] Prop
  (forall [n :- Nat, r :- RunRow] (=> (<= start n) (List.Mem r (:runs (worlds n))) (= (:id r) rid) False)))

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

;; the hypotheses of L5 that negate its three conclusions, over the cone of c0
(a/defn none-blocked [w :- World, c0 :- Nat] Prop
  (forall [y :- Nat] (=> (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) y) (Not (Derive (blocked-base w) (blocked-deps w) (blocked-leaf w) y)))))
(a/defn none-eligible [w :- World, c0 :- Nat] Prop
  (forall [y :- Nat, d :- CompRow] (=> (= (comp-find w y) (Option.some CompRow d)) (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) y)
                                       (= (:idle d) false) (= (needs-run w d) true) (= (eligible w d) false))))
(a/defn tasks-blocked [w :- World, c0 :- Nat] Prop
  (forall [y :- Nat] (=> (Reach (csucc w) (List.cons Nat c0 (List.nil Nat)) y) (= (task-has w y) true) (= (blocked-base w y) true)
                         (Derive (blocked-base w) (blocked-deps w) (blocked-leaf w) y))))

(a/defn l5-dispatchable [w :- World, cid :- Nat] Bool
  (match (comp-find w cid)
    none false
    (some c) (dispatchable w c (:next-id w))))

;; Weak fairness of T11 selection for one computation: continuous eligibility
;; from a suffix implies that the scheduler selects its correctly addressed item.
(a/defn l5-fair-selection [worlds :- (=> Nat World), items :- (=> Nat Item), cid :- Nat] Prop
  (forall [n :- Nat]
    (=> (forall [m :- Nat] (=> (<= n m) (= (l5-dispatchable (worlds m) cid) true)))
        (Exists (fn [m :- Nat]
          (And (<= n m) (= (items m) (Item.dispatch-comp cid (:next-id (worlds m))))))))))
