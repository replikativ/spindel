(ns ^:ansatz/lean spindel.inv.i8
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.i8."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
            [clojure.walk :as walk]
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
            [spindel.inv.base :refer :all]
            [spindel.inv.i10 :refer :all]
            [spindel.inv.i11 :refer :all]
            [spindel.inv.i1-scopes :refer :all]
            [spindel.inv.i5 :refer :all]
            [spindel.inv.i1-owners :refer :all]
            [spindel.inv.i1-runs :refer :all]))

;; ===========================================================================
;; Part A. Keys and the bundle
;; ===========================================================================

(a/structure I8ClosedTaskKey [] (id Nat) (owner Nat))
(a/defn i8-closed-task-key [t :- TaskRow] I8ClosedTaskKey (I8ClosedTaskKey.mk (:id t) (:owner t)))
(a/defn i8-closed-task-key-id [k :- I8ClosedTaskKey] Nat (:id k))
(a/defn i8-closed-task-keys [ts :- (List TaskRow)] (List I8ClosedTaskKey)
  (match ts nil (List.nil I8ClosedTaskKey) (cons h t) (List.cons I8ClosedTaskKey (i8-closed-task-key h) (i8-closed-task-keys t))))
(a/structure I8ClosedScopeKey [] (id Nat) (open Bool))
(a/defn i8-closed-scope-key [s :- ScopeRow] I8ClosedScopeKey (I8ClosedScopeKey.mk (:id s) (:open s)))
(a/defn i8-closed-scope-key-id [k :- I8ClosedScopeKey] Nat (:id k))
(a/defn i8-closed-scope-keys [ss :- (List ScopeRow)] (List I8ClosedScopeKey)
  (match ss nil (List.nil I8ClosedScopeKey) (cons h t) (List.cons I8ClosedScopeKey (i8-closed-scope-key h) (i8-closed-scope-keys t))))
(a/structure I8ClosedSourceKey [] (id Nat) (owner Nat) (open Bool))
(a/defn i8-closed-source-key [s :- SourceRow] I8ClosedSourceKey (I8ClosedSourceKey.mk (:id s) (:owner s) (:open s)))
(a/defn i8-closed-source-key-id [k :- I8ClosedSourceKey] Nat (:id k))
(a/defn i8-closed-source-keys [ss :- (List SourceRow)] (List I8ClosedSourceKey)
  (match ss nil (List.nil I8ClosedSourceKey) (cons h t) (List.cons I8ClosedSourceKey (i8-closed-source-key h) (i8-closed-source-keys t))))
(a/structure I8ClosedView [] (rks (List RunKey)) (tks (List I8ClosedTaskKey)) (sks (List I8ClosedScopeKey)) (xks (List I8ClosedSourceKey)))
(a/defn i8-closed-view [w :- World] I8ClosedView (I8ClosedView.mk (run-keys (:runs w)) (i8-closed-task-keys (:tasks w)) (i8-closed-scope-keys (:scopes w)) (i8-closed-source-keys (:sources w))))

;; closedness: some scope row with id x is closed; some task row with id t has a closed owner
(a/defn sclosed-k [x :- Nat, k :- I8ClosedScopeKey] Bool (Bool.and (Nat.beq (:id k) x) (Bool.not (:open k))))
(a/defn sclosed [sks :- (List I8ClosedScopeKey), x :- Nat] Bool (tbl-any (sclosed-k x) sks))
(a/defn tclosed-k [sks :- (List I8ClosedScopeKey), t :- Nat, k :- I8ClosedTaskKey] Bool (Bool.and (Nat.beq (:id k) t) (sclosed sks (:owner k))))
(a/defn tclosed [tks :- (List I8ClosedTaskKey), sks :- (List I8ClosedScopeKey), t :- Nat] Bool (tbl-any (tclosed-k sks t) tks))
(a/defn i8-closed-run-ok [xs :- (List Nat), tks :- (List I8ClosedTaskKey), sks :- (List I8ClosedScopeKey), k :- RunKey] Bool
  (Bool.or (Bool.not (:alive k)) (Bool.or (reach-mem (:id k) xs) (Bool.not (tclosed tks sks (:of k))))))
(a/defn i8-closed-source-ok [sks :- (List I8ClosedScopeKey), k :- I8ClosedSourceKey] Bool (Bool.or (Bool.not (:open k)) (Bool.not (sclosed sks (:owner k)))))
(a/defn i8-closed-keys-ok [xs :- (List Nat), rks :- (List RunKey), tks :- (List I8ClosedTaskKey), sks :- (List I8ClosedScopeKey), xks :- (List I8ClosedSourceKey)] Bool
  (Bool.and (tbl-all (i8-closed-run-ok xs tks sks) rks) (tbl-all (i8-closed-source-ok sks) xks)))
(a/defn i8-closed-rest [x8s :- (List Nat), w :- World] Bool
  (i8-closed-keys-ok x8s (run-keys (:runs w)) (i8-closed-task-keys (:tasks w)) (i8-closed-scope-keys (:scopes w)) (i8-closed-source-keys (:sources w))))
(a/defn i8-closed [x8s :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (i8-closed-rest x8s w)))

;; tripwire for the transition guard `cur-closed` (engine.clj): an alive normal task run's current scope is open
;; (obligation P10; checked on the random drivers and the oracle samples, i8_test)
(a/defn run-cur-ok [w :- World, r :- RunRow] Bool
  (Bool.or (Bool.not (Bool.and (run-alive r) (Nat.beq (:mode r) mode-normal))) (Bool.not (run-cur-closed w r))))
(a/defn cur-open-ok [w :- World] Bool (tbl-all (run-cur-ok w) (:runs w)))
(a/defn xk-shut [k :- I8ClosedSourceKey] I8ClosedSourceKey (I8ClosedSourceKey.mk (:id k) (:owner k) false))
(a/defn xk-orphan [k :- I8ClosedSourceKey] I8ClosedSourceKey (I8ClosedSourceKey.mk (:id k) 0 false))


;; ---- closing a source and a scope, on the keys
(a/defn sk-shut [k :- I8ClosedScopeKey] I8ClosedScopeKey (I8ClosedScopeKey.mk (:id k) false))

(a/defn xk-fold [ks :- (List I8ClosedSourceKey), xs :- (List Nat)] (List I8ClosedSourceKey)
  (match xs nil ks (cons x t) (xk-fold (tbl-upd i8-closed-source-key-id x xk-shut ks) t)))
(a/defn sk-fold [ks :- (List I8ClosedScopeKey), xs :- (List Nat)] (List I8ClosedScopeKey)
  (match xs nil ks (cons x t) (sk-fold (tbl-upd i8-closed-scope-key-id x sk-shut ks) t)))
(a/defn i8-closed-view-xs [k :- I8ClosedView, xs :- (List Nat)] I8ClosedView (I8ClosedView.mk (:rks k) (:tks k) (:sks k) (xk-fold (:xks k) xs)))
(a/defn i8-closed-view-ss [k :- I8ClosedView, xs :- (List Nat)] I8ClosedView (I8ClosedView.mk (:rks k) (:tks k) (sk-fold (:sks k) xs) (:xks k)))

;; a run of a task owned in the subtree is covered by ys; a source owned in it is closed by the fold
(a/defn towned-k [sub :- (List Nat), t :- Nat, k :- I8ClosedTaskKey] Bool (Bool.and (Nat.beq (:id k) t) (reach-mem (:owner k) sub)))
(a/defn cov8 [ys :- (List Nat), sub :- (List Nat), tks :- (List I8ClosedTaskKey), k :- RunKey] Bool
  (Bool.or (Bool.not (:alive k)) (Bool.or (reach-mem (:id k) ys) (Bool.not (tbl-any (towned-k sub (:of k)) tks)))))
(a/defn lcov8 [L :- (List Nat), sub :- (List Nat), k :- I8ClosedSourceKey] Bool
  (Bool.or (Bool.not (reach-mem (:owner k) sub)) (reach-mem (:id k) L)))

(a/defn j8 [L :- (List Nat), sub :- (List Nat), sks :- (List I8ClosedScopeKey), k :- I8ClosedSourceKey] Bool
  (Bool.or (Bool.not (:open k))
   (Bool.or (reach-mem (:id k) L) (Bool.and (Bool.not (reach-mem (:owner k) sub)) (i8-closed-source-ok sks k)))))

;; ---- coverage in a world: the owned runs, the owned sources
(a/defn on-xok [P :- (=> I8ClosedSourceKey Bool), s :- SourceRow] Bool (P (i8-closed-source-key s)))

;; ---- the escape list
(a/defn job-cid [j :- Job] (List Nat)
  (match j (jcancel r rep) (List.cons Nat r (List.nil Nat)) (jretire r) (List.nil Nat) (jclose s) (List.nil Nat)))
(a/defn cj [js :- (List Job)] (List Nat) (match js nil (List.nil Nat) (cons j t) (List.append Nat (job-cid j) (cj t))))

;; discharge: a run id whose rows are all dead (or absent) leaves the escape list
(a/defn dead-k [x :- Nat, k :- RunKey] Bool (Bool.or (Bool.not (Nat.beq (:id k) x)) (Bool.not (:alive k))))
;; the escape after a job: the pending cancels of the tail and of the job's follow-up jobs
(a/defn esc8 [base :- (List Nat), w :- World, j :- Job, t :- (List Job)] (List Nat)
  (List.append Nat base (cj (List.append Job t (job-next w j)))))

;; ---- task owners that change: detach (an open scope, Q10) and Rule R's detach (0)
(a/defn tk-own [o :- Nat, k :- I8ClosedTaskKey] I8ClosedTaskKey (I8ClosedTaskKey.mk (:id k) o))

;; ---- KA k: every run row with id k is alive (the awaiting run, through the await's wiring and fills)
(a/defn awaiting-run-alive-rest [k8a :- Nat, w :- World] Bool (tbl-all (run-ok-for k8a) (:runs w)))
(a/defn awaiting-run-alive [k8a :- Nat, w :- World] Bool (Bool.and (well-formed w) (awaiting-run-alive-rest k8a w)))

;; ---- the combined bundle
(a/defn chain-to-i8-closed [w :- World] Bool (Bool.and (chain-to-i1-runs w) (i8-closed (List.nil Nat) w)))
