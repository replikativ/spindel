(ns ^:ansatz/lean spindel.inv.idle
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.idle."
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
            [spindel.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.inv.copier :refer :all]))

;; ===========================================================================
;; Part A. The bundle
;; ===========================================================================

;; no computation row with id x is idle
(a/defn awake [cs :- (List CompRow), x :- Nat] Bool (tbl-all (not-idle-if-id x) cs))
(a/defn a7-one [cs :- (List CompRow), r :- RunRow] Bool (Bool.or (Bool.not (run-alive r)) (awake cs (:of r))))
(a/defn dm-one [cs :- (List CompRow), e :- EdgeRow] Bool
  (Bool.or (Bool.not (Bool.or (Nat.beq (:kind e) ek-dep) (:marked e))) (awake cs (:creditor e))))
(a/defn idle-clean [c :- CompRow] Bool
  (Bool.and (Nat.beq (:run c) 0)
    (Bool.and (created-empty (:adopt-basis c))
      (Bool.and (bases-empty (:adopt-baselines c)) (created-empty (:basis c))))))
(a/defn clean-one [c :- CompRow] Bool (Bool.or (Bool.not (:idle c)) (idle-clean c)))
(a/defn sn-one [r :- RunRow] Bool
  (Bool.or (Bool.not (Bool.and (:slice r) (Nat.beq (:mode r) mode-normal))) (run-alive r)))
;; an observe edge's creditor is the host (0)
(a/defn obs-one [e :- EdgeRow] Bool (Bool.or (Bool.not (Nat.beq (:kind e) ek-observe)) (Nat.beq (:creditor e) 0)))

(a/defn i7-idle-keys-ok [cs :- (List CompRow), rs :- (List RunRow), es :- (List EdgeRow)] Bool
  (Bool.and (tbl-all (a7-one cs) rs)
  (Bool.and (tbl-all (dm-one cs) es)
  (Bool.and (tbl-all clean-one cs) (Bool.and (tbl-all sn-one rs) (tbl-all obs-one es))))))
(a/defn i7-idle-rest [w :- World] Bool (i7-idle-keys-ok (:comps w) (:runs w) (:edges w)))
(a/defn i7-idle [w :- World] Bool (Bool.and (well-formed w) (i7-idle-rest w)))
;; the last three parts
(a/defn p345 [cs :- (List CompRow), rs :- (List RunRow), es :- (List EdgeRow)] Prop
  (And (= (tbl-all clean-one cs) true) (And (= (tbl-all sn-one rs) true) (= (tbl-all obs-one es) true))))

;; ---- awake under computation edits

;; a computation edit that never makes a row idle that was not (pointwise)
(a/defn no-sleep [f :- (=> CompRow CompRow), c :- CompRow] Bool (Bool.or (Bool.not (:idle (f c))) (:idle c)))

;; ---- the parts under a computation edit that never makes a row idle and keeps the
;; idle rows clean

(a/defn keeps-clean [f :- (=> CompRow CompRow), c :- CompRow] Bool (Bool.or (Bool.not (clean-one c)) (clean-one (f c))))

;; ---- the parts under run, edge and row-set edits

;; a run edit that never revives a run nor changes the entity of an alive one (pointwise)
(a/defn run-down [f :- (=> RunRow RunRow), r :- RunRow] Bool
  (Bool.or (Bool.not (run-alive (f r))) (Bool.and (run-alive r) (Nat.beq (:of (f r)) (:of r)))))
(a/defn sn-keep [f :- (=> RunRow RunRow), r :- RunRow] Bool (Bool.or (Bool.not (sn-one r)) (sn-one (f r))))

;; ---- key forms (frames provable by rfl)

(a/structure I7IdleCompKey [] (id Nat) (idle Bool) (clean Bool))
(a/defn i7-idle-comp-key [c :- CompRow] I7IdleCompKey (I7IdleCompKey.mk (:id c) (:idle c) (idle-clean c)))
(a/structure I7IdleRunKey [] (id Nat) (of Nat) (alive Bool) (slice Bool) (mode Nat))
(a/defn i7-idle-run-key [r :- RunRow] I7IdleRunKey (I7IdleRunKey.mk (:id r) (:of r) (run-alive r) (:slice r) (:mode r)))

(a/defn cred-awake [cs :- (List CompRow), e :- EdgeRow] Bool (awake cs (:creditor e)))

;; ---- insertions: a new edge (a dep edge needs an awake creditor, an observe edge the host
;; as creditor), a new computation (not idle)

(a/defn edge-new-ok [cs :- (List CompRow), e :- EdgeRow] Bool
  (Bool.and (Bool.or (Bool.not (Nat.beq (:kind e) ek-dep)) (awake cs (:creditor e))) (obs-one e)))


;; ---- a run edit on the rows with one id, all satisfying the conditions (unique ids)

(a/defn rq [f :- (=> RunRow RunRow), r :- RunRow] Bool (Bool.and (run-down f r) (sn-keep f r)))

;; ===========================================================================
;; Part D. The companion bundle comp-awake-owns-run awc awr: computation awc is awake and every run row with id
;; awr belongs to awc (carried through the T6 await, T11 dispatch and reactivation chains)
;; ===========================================================================

(a/defn run-of-at [awr :- Nat, awc :- Nat, q :- RunRow] Bool (Bool.or (Bool.not (Nat.beq (:id q) awr)) (Nat.beq (:of q) awc)))
(a/defn comp-awake-owns-run-rest [awc :- Nat, awr :- Nat, w :- World] Bool
  (Bool.and (awake (:comps w) awc) (tbl-all (run-of-at awr awc) (:runs w))))
(a/defn comp-awake-owns-run [awc :- Nat, awr :- Nat, w :- World] Bool (Bool.and (well-formed w) (comp-awake-owns-run-rest awc awr w)))


;; ---- T6 await: the awaiting run's computation is awake, and the parked rows belong to it

(a/defn rq2 [cs :- (List CompRow), f :- (=> RunRow RunRow), q :- RunRow] Bool (Bool.and (a7-one cs (f q)) (sn-one (f q))))


;; ===========================================================================
;; Part G. Cascade completeness for one computation (demote): after run-cascade with the cancel
;; jobs of every alive run of C, and an empty worklist, no run of C is alive. Bundle alive-runs-listed edge-kind-kept kl kd:
;; an alive run of edge-kind-kept is listed in kl, and every run listed in kd is done (no revival, no new run)
;; ===========================================================================

(a/defn kd-one [kc0 :- Nat, kl0 :- (List Nat), kd0 :- (List Nat), q :- RunRow] Bool
  (Bool.and (Bool.or (Bool.not (run-alive q)) (Bool.or (Bool.not (Nat.beq (:of q) kc0)) (reach-mem (:id q) kl0)))
            (Bool.or (Bool.not (reach-mem (:id q) kd0)) (Bool.not (run-alive q)))))
(a/defn alive-runs-listed-rest [kc0 :- Nat, kl0 :- (List Nat), kd0 :- (List Nat), w :- World] Bool (tbl-all (kd-one kc0 kl0 kd0) (:runs w)))
(a/defn alive-runs-listed [kc0 :- Nat, kl0 :- (List Nat), kd0 :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (alive-runs-listed-rest kc0 kl0 kd0 w)))

(a/defn job-cancels [x :- Nat, j :- Job] Bool
  (match j (jcancel y rep) (Nat.beq y x) (jretire y) false (jclose s) false))
(a/defn cov-one [kd0 :- (List Nat), js :- (List Job), x :- Nat] Bool (Bool.or (reach-mem x kd0) (tbl-any (job-cancels x) js)))
(a/defn not-alive-of [c :- Nat, q :- RunRow] Bool (Bool.or (Bool.not (run-alive q)) (Bool.not (Nat.beq (:of q) c))))
(a/defn no-cred [x :- Nat, e :- EdgeRow] Bool
  (Bool.or (Bool.not (Bool.or (Nat.beq (:kind e) ek-dep) (:marked e))) (Bool.not (Nat.beq (:creditor e) x))))

(a/defn no-dep-edges-of-rest [kc0 :- Nat, w :- World] Bool (tbl-all (not-dep-of kc0) (:edges w)))
(a/defn no-dep-edges-of [kc0 :- Nat, w :- World] Bool (Bool.and (well-formed w) (no-dep-edges-of-rest kc0 w)))
