(ns ^:ansatz/lean spindel.inv.copier
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.copier."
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
            [spindel.inv :refer :all]))

;; ===========================================================================
;; Part A. Keys and the invariant
;; ===========================================================================

(a/structure RunKey [] (id Nat) (of Nat) (alive Bool))
(a/defn run-key [r :- RunRow] RunKey (RunKey.mk (:id r) (:of r) (run-alive r)))
(a/defn run-key-id [k :- RunKey] Nat (:id k))
(a/defn task-done [t :- TaskRow] Bool (Bool.not (Nat.beq (:tag (:result t)) res-none)))
(a/structure TaskKey [] (id Nat) (run Nat) (done Bool))
(a/defn task-key [t :- TaskRow] TaskKey (TaskKey.mk (:id t) (:run t) (task-done t)))
(a/defn task-key-id [k :- TaskKey] Nat (:id k))
(a/defn run-keys [rs :- (List RunRow)] (List RunKey)
  (match rs nil (List.nil RunKey) (cons h t) (List.cons RunKey (run-key h) (run-keys t))))
(a/defn task-keys [ts :- (List TaskRow)] (List TaskKey)
  (match ts nil (List.nil TaskKey) (cons h t) (List.cons TaskKey (task-key h) (task-keys t))))

(a/defn of-below-k [n :- Nat, r :- RunKey] Bool (Nat.blt (:of r) n))
;; every task with id r.of has run r.id
(a/defn trun-one [r :- RunKey, t :- TaskKey] Bool (Bool.or (Bool.not (Nat.beq (:id t) (:of r))) (Nat.beq (:run t) (:id r))))
(a/defn trun-ok [tks :- (List TaskKey), r :- RunKey] Bool (tbl-all (trun-one r) tks))
;; a run with id t.run, of t.id, not done
(a/defn run-for [t :- TaskKey, r :- RunKey] Bool
  (Bool.and (Nat.beq (:id r) (:run t)) (Bool.and (Nat.beq (:of r) (:id t)) (:alive r))))
(a/defn thas-ok [rks :- (List RunKey), t :- TaskKey] Bool (Bool.or (:done t) (tbl-any (run-for t) rks)))
(a/defn i10-task-keys-ok [rks :- (List RunKey), tks :- (List TaskKey), n :- Nat] Bool
  (Bool.and (tbl-all (of-below-k n) rks) (Bool.and (tbl-all (trun-ok tks) rks) (tbl-all (thas-ok rks) tks))))
(a/defn i10-task-rest [w :- World] Bool (i10-task-keys-ok (run-keys (:runs w)) (task-keys (:tasks w)) (:next-id w)))
(a/defn i10-task [w :- World] Bool (Bool.and (well-formed w) (i10-task-rest w)))

;; ---- the rest under key edits

;; a task without result does not have run x
(a/defn off-run [x :- Nat, t :- TaskKey] Bool (Bool.or (:done t) (Bool.not (Nat.beq (:run t) x))))

;; ---- unique ids

(a/defn same-id-then [A :- Type :implicit, idf :- (=> A Nat), x :- Nat, Q :- (=> A Bool), b :- A] Bool
  (Bool.or (Bool.not (Nat.beq (idf b) x)) (Q b)))

;; ---- key lists of the rows

(a/defn on-rkey [P :- (=> RunKey Bool), r :- RunRow] Bool (P (run-key r)))
(a/defn on-tkey [P :- (=> TaskKey Bool), t :- TaskRow] Bool (P (task-key t)))

(a/defn not-id [x :- Nat, t :- TaskKey] Bool (Bool.not (Nat.beq (:id t) x)))

(a/defn of-is [k :- Nat, b :- RunRow] Bool (Nat.beq (:of b) k))
(a/defn of-at [x :- Nat, k :- Nat, r :- RunKey] Bool (Bool.or (Bool.not (Nat.beq (:id r) x)) (Nat.beq (:of r) k)))
(a/defn not-alive [b :- RunRow] Bool (Bool.not (run-alive b)))
(a/defn dead-at [x :- Nat, r :- RunKey] Bool (Bool.or (Bool.not (Nat.beq (:id r) x)) (Bool.not (:alive r))))

(a/defn both [A :- Type :implicit, p :- (=> A Bool), q :- (=> A Bool), a :- A] Bool (Bool.and (p a) (q a)))

;; ---- the exempt rest: task k may be without result and run

(a/defn thas-x [k :- Nat, rks :- (List RunKey), t :- TaskKey] Bool (Bool.or (Nat.beq (:id t) k) (thas-ok rks t)))
(a/defn i10-task-exempt-keys-ok [k :- Nat, rks :- (List RunKey), tks :- (List TaskKey), n :- Nat] Bool
  (Bool.and (tbl-all (of-below-k n) rks) (Bool.and (tbl-all (trun-ok tks) rks) (tbl-all (thas-x k rks) tks))))

(a/defn const-b [b :- Bool, kk :- RunKey] Bool b)

(a/defn clr [t :- TaskKey] TaskKey (TaskKey.mk (:id t) 0 (:done t)))
(a/defn run-is-if [k :- Nat, x :- Nat, t :- TaskKey] Bool (Bool.or (Bool.not (Nat.beq (:id t) k)) (Nat.beq (:run t) x)))
(a/defn done-if-id [k :- Nat, t :- TaskKey] Bool (Bool.or (Bool.not (Nat.beq (:id t) k)) (:done t)))

;; ---- frames: edits that keep the run and task keys and the allocator

(a/structure I10TaskView [] (rks (List RunKey)) (tks (List TaskKey)) (n Nat))
(a/defn i10-task-view [w :- World] I10TaskView (I10TaskView.mk (run-keys (:runs w)) (task-keys (:tasks w)) (:next-id w)))

;; ---- key lists under row functions

(a/defn run-key-up [k :- RunKey] RunKey (RunKey.mk (:id k) (:of k) true))
(a/defn run-key-down [k :- RunKey] RunKey (RunKey.mk (:id k) (:of k) false))
(a/defn task-key-done [t :- TaskKey] TaskKey (TaskKey.mk (:id t) (:run t) true))
;; ---- the exempt world predicate

(a/defn i10-task-exempt [k :- Nat, w :- World] Bool (i10-task-exempt-keys-ok k (run-keys (:runs w)) (task-keys (:tasks w)) (:next-id w)))                     ; edits that keep the key lists keep i10-task-exempt

;; ---- T14's local part (cancel): the run is done, its task gets err ::cancelled

(a/defn cancel-mid [w :- World, r :- RunRow] World
  (cleanup-set (cancel-res (cancel-acts (run-upd w (:id r) run-cancel-row) (:id r)) r) (:id r) (cleanup-rows-of w r)))

(a/defn run-of-is [x :- Nat, t :- TaskRow] Bool (Nat.beq (:run t) x))

;; ---- T11 keeps C: bundle `comp-exists cx` = well-formed and computation cx exists, through the
;; predecessor's cancel and the cut (no computation is removed there)

(a/defn comp-exists-rest [cx :- Nat, w :- World] Bool (comp-has w cx))
(a/defn comp-exists [cx :- Nat, w :- World] Bool (Bool.and (well-formed w) (comp-exists-rest cx w)))   ; comp-exists on the generic tree: no own proof
;; ---- Rule R: the filter keeps every run that is not done (normalized: they are live)

(a/defn alive-kept [K :- (=> Nat Bool), k :- RunKey] Bool (Bool.or (Bool.not (:alive k)) (K (:id k))))

;; ===========================================================================
;; Part D. I9, resources: an unwinding run's resources are cancelling or fired
;;
;; Bundle `i9-res` = well-formed, every resource's owner is below the allocator, every run row with a
;; resource's owner id lists it in `resources` (so T14's cancel-res reaches every resource the
;; run owns), and `lit-i9-res`.
;; ===========================================================================

(a/defn res-below-z [n :- Nat, z :- ResRow] Bool (Nat.blt (:owner z) n))
(a/defn phase-ok [z :- ResRow] Bool
  (Bool.or (Nat.beq (:phase z) rp-armed) (Bool.or (Nat.beq (:phase z) rp-fired) (Nat.beq (:phase z) rp-cancelling))))
(a/defn res-good [n :- Nat, z :- ResRow] Bool (Bool.and (res-below-z n z) (phase-ok z)))
(a/defn listed-in [z :- ResRow, r :- RunRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id r) (:owner z))) (nat-mem (:id z) (:resources r))))
(a/defn res-listed [rs :- (List RunRow), z :- ResRow] Bool (tbl-all (listed-in z) rs))
(a/defn i9-res-rest [w :- World] Bool
  (Bool.and (tbl-all (res-good (:next-id w)) (:res w))
            (Bool.and (tbl-all (res-listed (:runs w)) (:res w)) (lit-i9-res w))))
(a/defn i9-res [w :- World] Bool (Bool.and (well-formed w) (i9-res-rest w)))

(a/structure I9ResRunKey [] (id Nat) (mode Nat) (resources (List Nat)))
(a/defn i9-res-run-key [r :- RunRow] I9ResRunKey (I9ResRunKey.mk (:id r) (:mode r) (:resources r)))

(a/defn rcl [L :- (List Nat), rs :- (List ResRow)] (List ResRow)
  (match L nil rs (cons x t) (rcl t (tbl-upd resource-id x res-cancel-row rs))))

(a/defn quiet-in [L :- (List Nat), z :- ResRow] Bool (Bool.or (Bool.not (nat-mem (:id z) L)) (res-quiet z)))

(a/defn listed-by [r :- RunRow, z :- ResRow] Bool (listed-in z r))

;; ---- T17 arm (not in a cleanup slice, Z#40): a new armed resource of a normal run

(a/defn not-unw [b :- RunRow] Bool (Bool.not (run-unwinding b)))
(a/defn tt-run [q :- RunRow] Bool true)

;; ===========================================================================
;; Part E. P3, the core: the Rule R filter is edge-safe in a normalized world with the
;; reference invariants below (no transition reasoning here; their preservation through the step
;; is spindel.inv.base's `round-facts` bundle, `step-rule-r-safe`)
;;
;;   dep-active   the creditor of a dep edge is a computation that is not idle (I7's edge part)
;;   acts-run     every activation's run row exists (with acts-alive: it is not done)
;;   marked-dep   a marked edge is a dep edge
;;   edge-sep     no edge id is a cleanup row or a storage ref (kind separation)
;; ===========================================================================

(a/defn not-idle-if-id [x :- Nat, c :- CompRow] Bool (Bool.or (Bool.not (Nat.beq (:id c) x)) (Bool.not (:idle c))))
(a/defn dep-active [cs :- (List CompRow), e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:kind e) ek-dep)) (tbl-all (not-idle-if-id (:creditor e)) cs)))
(a/defn act-run-has [rs :- (List RunRow), a :- ActRow] Bool (tbl-has run-id (:run a) rs))
;; C1 Q6: a dep edge's creditor is no tombstone (spindel.inv.tomb carries it through the step), so a
;; normalized world has it live
(a/defn nt-if-id [x :- Nat, c :- CompRow] Bool (Bool.or (Bool.not (Nat.beq (:id c) x)) (Bool.not (:tomb c))))
(a/defn untomb [cs :- (List CompRow), x :- Nat] Bool (tbl-all (nt-if-id x) cs))
(a/defn dep-untomb [cs :- (List CompRow), e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:kind e) ek-dep)) (untomb cs (:creditor e))))
(a/defn refs-untomb [w :- World] Bool (tbl-all (dep-untomb (:comps w)) (:edges w)))
(a/defn marked-dep [e :- EdgeRow] Bool (Bool.or (Bool.not (:marked e)) (Nat.beq (:kind e) ek-dep)))
(a/defn edge-sep [w :- World, e :- EdgeRow] Bool
  (Bool.and (Bool.not (reach-mem (:id e) (cleanup-rows w))) (Bool.not (reach-mem (:id e) (storage w)))))
(a/defn p3-refs [w :- World] Bool
  (Bool.and (tbl-all (dep-active (:comps w)) (:edges w))
  (Bool.and (tbl-all (act-run-has (:runs w)) (:acts w))
  (Bool.and (tbl-all marked-dep (:edges w)) (tbl-all (edge-sep w) (:edges w))))))

(a/defn demote-tomb [b :- Nat, c :- CompRow] Bool (Bool.not (demote-idle b c)))
