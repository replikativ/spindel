(ns ^:ansatz/lean spindel.inv
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.cleanup :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]))

;; ===========================================================================
;; Part A. The predicates
;; ===========================================================================

(a/defn in-cleanup-rows [w :- World, x :- Nat] Bool (reach-mem x (cleanup-rows w)))
(a/defn owner-exists [w :- World, o :- Nat] Bool (Bool.or (scope-has w o) (comp-has w o)))

;; ---- I1
(a/defn scope-parent-ok [w :- World, s :- ScopeRow] Bool
  (Bool.or (Nat.beq (:kind s) scope-root)
   (Bool.or (Nat.beq (:parent s) 0) (Bool.or (scope-has w (:parent s)) (in-cleanup-rows w (:id s))))))
(a/defn task-owner-ok [w :- World, t :- TaskRow] Bool
  (Bool.or (Nat.beq (:owner t) 0) (owner-exists w (:owner t))))
(a/defn res-owner-ok [w :- World, z :- ResRow] Bool (run-has w (:owner z)))
;; §4.3: a running router's control and topic streams are owned by no scope (its obligation closes them)
(a/defn router-holds-row [s :- Nat, x :- RouterRow] Bool
  (Bool.and (Nat.beq (:state x) rs-running) (Bool.or (Nat.beq (:ctl x) s) (reach-mem s (:streams x)))))
(a/defn router-holds [w :- World, s :- Nat] Bool (tbl-any (router-holds-row s) (:routers w)))
(a/defn source-owner-ok [w :- World, x :- SourceRow] Bool
  (if (Nat.beq (:owner x) 0) (Bool.or (Bool.not (:open x)) (router-holds w (:id x))) (owner-exists w (:owner x))))
(a/defn comp-owner-ok [w :- World, c :- CompRow] Bool
  (Bool.or (Nat.beq (:owner c) 0) (owner-exists w (:owner c))))
(a/defn run-entity-ok [w :- World, r :- RunRow] Bool
  (Bool.and (Bool.or (comp-has w (:of r)) (task-has w (:of r))) (scope-has w (:scope r))))
(a/defn inv-i1 [w :- World] Bool
  (Bool.and (tbl-all (scope-parent-ok w) (:scopes w))
  (Bool.and (tbl-all (task-owner-ok w) (:tasks w))
  (Bool.and (tbl-all (res-owner-ok w) (:res w))
  (Bool.and (tbl-all (source-owner-ok w) (:sources w))
  (Bool.and (tbl-all (comp-owner-ok w) (:comps w))
            (tbl-all (run-entity-ok w) (:runs w))))))))
;; literal: every non-root scope has an existing parent (0 for a computation run scope, Z#26)
(a/defn lit-scope-parent [w :- World, s :- ScopeRow] Bool
  (Bool.or (Nat.beq (:kind s) scope-root) (Bool.or (Nat.beq (:parent s) 0) (scope-has w (:parent s)))))
(a/defn lit-i1-scope [w :- World] Bool (tbl-all (lit-scope-parent w) (:scopes w)))

;; ---- I5
(a/defn wait-cred-ok [w :- World, e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:kind e) ek-wait)) (Bool.or (Nat.beq (:creditor e) 0) (act-has w (:creditor e)))))
(a/defn seen-ok [w :- World, e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:kind e) ek-observe))
           (Bool.or (Bool.not (:has-seen e)) (Nat.ble (:seen e) (deb-version w (:debtor e))))))
(a/defn inv-i5 [w :- World] Bool
  (Bool.and (tbl-all (wait-cred-ok w) (:edges w)) (tbl-all (seen-ok w) (:edges w))))
(a/defn dep-final-ok [w :- World, e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:kind e) ek-dep))
           (Bool.or (Bool.not (Nat.beq (:phase e) ph-armed)) (Bool.not (deb-final w (:debtor e))))))
(a/defn lit-i5-dep-final [w :- World] Bool (tbl-all (dep-final-ok w) (:edges w)))

;; ---- I7

(a/defn idle-shape [w :- World, c :- CompRow] Bool
  (Bool.or (Bool.not (:idle c))
   (Bool.and (Nat.beq (:run c) 0)
   (Bool.and (created-empty (:adopt-basis c))
   (Bool.and (bases-empty (:adopt-baselines c))
   (Bool.and (Nat.beq (:pending c) 0)
             (Bool.not (tbl-any (dep-of (:id c)) (:edges w)))))))))
(a/defn inv-i7 [w :- World] Bool (tbl-all (idle-shape w) (:comps w)))
(a/defn idle-basis-ok [c :- CompRow] Bool (Bool.or (Bool.not (:idle c)) (created-empty (:basis c))))
(a/defn lit-i7-basis [w :- World] Bool (tbl-all idle-basis-ok (:comps w)))

;; ---- I8 (literal only)
(a/defn run-of-owned-task [w :- World, s :- Nat, r :- RunRow] Bool
  (Bool.and (run-alive r) (opt-test (fn [t :- TaskRow] (Nat.beq (:owner t) s)) (task-find w (:of r)))))
(a/defn open-source-of [s :- Nat, x :- SourceRow] Bool (Bool.and (:open x) (Nat.beq (:owner x) s)))
(a/defn closed-scope-runs-ok [w :- World, s :- ScopeRow] Bool
  (Bool.or (:open s) (Bool.not (tbl-any (run-of-owned-task w (:id s)) (:runs w)))))
(a/defn closed-scope-sources-ok [w :- World, s :- ScopeRow] Bool
  (Bool.or (:open s) (Bool.not (tbl-any (open-source-of (:id s)) (:sources w)))))
(a/defn lit-i8-runs [w :- World] Bool (tbl-all (closed-scope-runs-ok w) (:scopes w)))
(a/defn lit-i8-sources [w :- World] Bool (tbl-all (closed-scope-sources-ok w) (:scopes w)))

;; ---- I9
(a/defn unwinding-acts-ok [as :- (List ActRow), r :- RunRow] Bool
  (Bool.or (Bool.not (Nat.beq (:mode r) mode-unwinding)) (Bool.not (tbl-any (act-of-run (:id r)) as))))
(a/defn inv-i9 [w :- World] Bool (tbl-all (unwinding-acts-ok (:acts w)) (:runs w)))
(a/defn res-quiet [z :- ResRow] Bool (Bool.or (Nat.beq (:phase z) rp-cancelling) (Nat.beq (:phase z) rp-fired)))
(a/defn res-of-quiet [x :- Nat, z :- ResRow] Bool (Bool.or (Bool.not (Nat.beq (:owner z) x)) (res-quiet z)))
(a/defn unwinding-res-ok [w :- World, r :- RunRow] Bool
  (Bool.or (Bool.not (Nat.beq (:mode r) mode-unwinding)) (tbl-all (res-of-quiet (:id r)) (:res w))))
(a/defn lit-i9-res [w :- World] Bool (tbl-all (unwinding-res-ok w) (:runs w)))

;; ---- I10
(a/defn slice-only [x :- Nat, r :- RunRow] Bool (Bool.or (Bool.not (:slice r)) (Nat.beq (:id r) x)))
(a/defn slice-holder [rs :- (List RunRow)] Nat
  (match rs nil 0 (cons h t) (if (:slice h) (:id h) (slice-holder t))))
;; every run holding the slice has id x
(a/defn i10-slice-at [x :- Nat, w :- World] Bool (tbl-all (slice-only x) (:runs w)))
(a/defn inv-i10-slice [w :- World] Bool (i10-slice-at (slice-holder (:runs w)) w))
(a/defn comp-run-is [w :- World, r :- RunRow] Bool
  (Bool.or (Bool.not (run-alive r))
           (match (comp-find w (:of r)) none true (some c) (Nat.beq (:run c) (:id r)))))
(a/defn inv-i10-comp [w :- World] Bool (tbl-all (comp-run-is w) (:runs w)))
(a/defn task-run-is [w :- World, r :- RunRow] Bool
  (match (task-find w (:of r)) none true (some t) (Nat.beq (:run t) (:id r))))
(a/defn task-has-run [w :- World, t :- TaskRow] Bool
  (Bool.or (Bool.not (Nat.beq (:tag (:result t)) res-none))
           (match (run-find w (:run t)) none false
                  (some r) (Bool.and (Nat.beq (:of r) (:id t)) (run-alive r)))))
(a/defn inv-i10-task [w :- World] Bool
  (Bool.and (tbl-all (task-run-is w) (:runs w)) (tbl-all (task-has-run w) (:tasks w))))
(a/defn inv-i10 [w :- World] Bool
  (Bool.and (inv-i10-slice w) (Bool.and (inv-i10-comp w) (inv-i10-task w))))
(a/defn current-of [c :- CompRow, r :- RunRow] Bool
  (Bool.and (Nat.beq (:of r) (:id c)) (Nat.beq (:epoch r) (:epoch c))))
(a/defn one-current [w :- World, c :- CompRow] Bool (Nat.ble (tbl-count (current-of c) (:runs w)) 1))
(a/defn lit-i10-current [w :- World] Bool (tbl-all (one-current w) (:comps w)))

;; ---- I11a: obligations (§6) and their §3.2 closure
(a/defn handled-ids [w :- World] (List Nat)
  (nat-app (tbl-scan comp-id (fn [c :- CompRow] (Nat.blt 0 (:handles c))) (:comps w))
  (nat-app (tbl-scan task-id (fn [t :- TaskRow] (Nat.blt 0 (:handles t))) (:tasks w))
  (nat-app (tbl-scan source-id (fn [x :- SourceRow] (Nat.blt 0 (:handles x))) (:sources w))
           (tbl-scan pub-id (fn [p :- PubRow] (Nat.blt 0 (:handles p))) (:pubs w))))))
(a/defn ordinary-obligations [w :- World] (List Nat)
  (nat-app (tbl-scan scope-id is-open-explicit (:scopes w))
  (nat-app (tbl-scan run-id run-alive (:runs w))
  (nat-app (tbl-ids resource-id (:res w))
  (nat-app (tbl-scan edge-id is-observe (:edges w))
  (nat-app (:pins w)
  (nat-app (handled-ids w)
  (nat-app (nz (:pending-act w))
  (nat-app (router-roots w)
           (cleanup-rows w))))))))))
(a/defn obligations [w :- World] (List Nat)
  (nat-app (tbl-scan run-id run-fins-open (:runs w)) (ordinary-obligations w)))
(a/defn obl-reach [w :- World] ReachResult
  (reach-run-l (List.cons Nat 0 (List.append Nat (obligations w) (succ-all w (all-ids w))))
               (retain-succ w) (obligations w)))
(a/defn obl-ok [w :- World, lv :- (List Nat), y :- Nat] Bool
  (Bool.or (Nat.beq y (root-scope-id)) (Bool.or (Nat.beq y (world-record-id))
  (Bool.or (reach-mem y lv) (Bool.or (admitted w y) (reach-mem y (storage-with w lv)))))))
(a/defn inv-i11a [w :- World] Bool
  (Bool.and (:converged (obl-reach w)) (tbl-all (obl-ok w (:visited (obl-reach w))) (all-ids w))))

;; the tripwire: every predicate above that holds on the model
(a/defn inv-all [w :- World] Bool
  (Bool.and (inv-i1 w) (Bool.and (inv-i5 w) (Bool.and (inv-i7 w) (Bool.and (inv-i9 w)
  (Bool.and (inv-i10 w) (inv-i11a w)))))))

;; run edits: a row function that sets no slice keeps i10-slice-at
(a/defn keeps-slice [x :- Nat, f :- (=> RunRow RunRow)] Prop
  (forall [r :- RunRow] (=> (= (slice-only x r) true) (= (slice-only x (f r)) true))))

;; C1c stage B: the owned-fork items change neither runs nor activations
(a/defn ra-of [w :- World] (Prod (List RunRow) (List ActRow)) (Prod.mk (:runs w) (:acts w)))

(a/defn run-not-of [x :- Nat, r :- RunRow] Bool
  (Bool.or (Bool.not (Nat.beq (:mode r) mode-unwinding)) (Bool.not (Nat.beq (:id r) x))))

;; runs: a row function that keeps mode and id is a frame-like update
(a/defn keeps9 [f :- (=> RunRow RunRow)] Prop
  (forall [r :- RunRow] (And (= (:mode (f r)) (:mode r)) (= (:id (f r)) (:id r)))))

;; T14's local part: cancel-acts removes every activation of the run
(a/defn act-covered [rid :- Nat, ids :- (List Nat), a :- ActRow] Bool
  (Bool.or (Bool.not (act-of-run rid a)) (reach-mem (:id a) ids)))
