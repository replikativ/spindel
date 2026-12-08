(ns ^:ansatz/lean spindel.inv.base
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.base."
  (:require [ansatz.core :as a]
            [spindel.cleanup :refer :all]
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
            [spindel.inv.tomb :refer :all]))

;; ===========================================================================
;; Part A. Marked edges are dep edges
;; ===========================================================================

(a/defn marks-on-dep-rest [w :- World] Bool (tbl-all marked-dep (:edges w)))
(a/defn marks-on-dep [w :- World] Bool (Bool.and (well-formed w) (marks-on-dep-rest w)))
(a/defn dep-in [m :- (List Nat), e :- EdgeRow] Bool
  (Bool.or (Bool.not (reach-mem (:id e) m)) (Nat.beq (:kind e) ek-dep)))
(a/defn mark-targets-dep-rest [mkm :- (List Nat), w :- World] Bool (tbl-all (both marked-dep (dep-in mkm)) (:edges w)))
(a/defn mark-targets-dep [mkm :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (mark-targets-dep-rest mkm w)))

;; ===========================================================================
;; Part B. No edge id is a cleanup row or a storage ref (edge-sep): every reference (cleanup
;; entries' run and rows, a run row's stored refs, a scope's parent) is below the allocator and
;; no edge id; references are only ever taken from existing non-edge rows, edges get fresh ids
;; ===========================================================================

(a/defn ref-ok-k [es :- (List EdgeRow), n :- Nat, y :- Nat] Bool
  (Bool.and (Bool.not (tbl-has edge-id y es)) (Nat.blt y n)))
(a/defn crow-ok [es :- (List EdgeRow), n :- Nat, c :- CleanupRow] Bool
  (Bool.and (ref-ok-k es n (:run c)) (tbl-all (ref-ok-k es n) (:rows c))))
(a/defn rrow-ok [es :- (List EdgeRow), n :- Nat, r :- RunRow] Bool (tbl-all (ref-ok-k es n) (run-stored r)))
(a/defn srow-ok [es :- (List EdgeRow), n :- Nat, s :- ScopeRow] Bool (ref-ok-k es n (:parent s)))
;; C1c stage B: a fork marker's id and owner are references too (they are storage, spindel.retain `fork-keep`)
(a/defn frow-ok [es :- (List EdgeRow), n :- Nat, f :- ForkRow] Bool
  (Bool.and (ref-ok-k es n (:id f)) (ref-ok-k es n (:owner f))))
(a/defn esk [es :- (List EdgeRow), n :- Nat, cl :- (List CleanupRow), rs :- (List RunRow), ss :- (List ScopeRow),
             fs :- (List ForkRow)] Bool
  (Bool.and (tbl-all (crow-ok es n) cl)
            (Bool.and (tbl-all (rrow-ok es n) rs) (Bool.and (tbl-all (srow-ok es n) ss) (tbl-all (frow-ok es n) fs)))))
(a/defn refs-not-edges-rest [w :- World] Bool (esk (:edges w) (:next-id w) (:cleanup w) (:runs w) (:scopes w) (:forks w)))
(a/defn refs-not-edges [w :- World] Bool (Bool.and (well-formed w) (refs-not-edges-rest w)))

;; ---- edges and the allocator: fewer edge ids below n, n grows

(a/defn edges-sub [n :- Nat, es :- (List EdgeRow), es2 :- (List EdgeRow)] Prop
  (forall [y :- Nat] (=> (= (Nat.blt y n) true) (= (tbl-has edge-id y es2) true) (= (tbl-has edge-id y es) true))))

;; ===========================================================================
;; Part C. Every activation's run exists and is alive (acts-alive plus P3's `act-run-has`).
;; Companion no-act-of-run x: no activation names run x (carried to a retire's run-del)
;; ===========================================================================

(a/defn ok-act [rs :- (List RunRow), a :- ActRow] Bool (Bool.and (act-run-ok rs a) (act-run-has rs a)))
(a/defn act-runs-alive-rest [w :- World] Bool (tbl-all (ok-act (:runs w)) (:acts w)))
(a/defn act-runs-alive [w :- World] Bool (Bool.and (well-formed w) (act-runs-alive-rest w)))

(a/defn no-act-of-run-rest [nax :- Nat, w :- World] Bool (Bool.not (tbl-any (act-of-run nax) (:acts w))))
(a/defn no-act-of-run [nax :- Nat, w :- World] Bool (Bool.and (well-formed w) (no-act-of-run-rest nax w)))

;; I2 retention for both creation bases. Idle rows have empty bases by I7.
(a/defn basis-target-present [w :- World, x :- Nat] Bool
  (Bool.or (comp-has w x) (Bool.or (source-has w x) (task-has w x))))

;; ---- the round invariant: every Rule R round is filter-safe

(a/defn round-facts [w :- World] Bool (Bool.and (i7-idle w) (Bool.and (marks-on-dep w) (Bool.and (refs-not-edges w) (Bool.and (act-runs-alive w) (tombs-dormant 0 w))))))

;; ===========================================================================
;; Part E. The combined bundle and the step theorems with no honest hypothesis
;; ===========================================================================

(a/defn chain-start [w :- World] Bool
  (Bool.and (acts-parked w) (Bool.and (i12-ranks w) (Bool.and (i10-task w) (Bool.and (i9-res w) (round-facts w))))))

;; ===========================================================================
;; Part F. I5, observe edges: `seen` never exceeds the debtor's version (versions only grow;
;; an observed debtor is never removed while its observe edge is kept)
;; ===========================================================================

(a/defn fv [A :- Type :implicit, idf :- (=> A Nat), m :- (=> A Nat), d :- Nat, xs :- (List A)] Nat
  (match (tbl-find idf d xs) none 0 (some r) (m r)))
(a/defn sver [s :- SourceRow] Nat (:version s))
(a/defn cver [c :- CompRow] Nat (:version c))
(a/defn dvk [ss :- (List SourceRow), cs :- (List CompRow), d :- Nat] Nat
  (if (tbl-has source-id d ss) (fv source-id sver d ss) (fv comp-id cver d cs)))

;; ---- the bundle i5-seen: every observe edge's seen is at most its debtor's version

(a/defn i5-seen-rest [w :- World] Bool (tbl-all (seen-ok w) (:edges w)))
(a/defn i5-seen [w :- World] Bool (Bool.and (well-formed w) (i5-seen-rest w)))

;; the debtor's version does not drop from w to w2 (for an observe edge that has seen)
(a/defn dv-le [w :- World, w2 :- World, e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:kind e) ek-observe))
           (Bool.or (Bool.not (:has-seen e)) (Nat.ble (deb-version w (:debtor e)) (deb-version w2 (:debtor e))))))

;; ---- edge updates and insertion

(a/structure SK7 [] (hs Bool) (sn Nat))
(a/defn esk7 [e :- EdgeRow] SK7 (SK7.mk (:has-seen e) (:seen e)))

;; ---- companion edge-debtor-kept y d: every edge row with id y has debtor d, and y is below the allocator
;; (an edge keeps its debtor; a fresh edge id is never y)

(a/defn deb-at [kxy :- Nat, kxd :- Nat, e :- EdgeRow] Bool (Bool.or (Bool.not (Nat.beq (:id e) kxy)) (Nat.beq (:debtor e) kxd)))
(a/defn edge-debtor-kept-rest [kxy :- Nat, kxd :- Nat, w :- World] Bool (Bool.and (Nat.blt kxy (:next-id w)) (tbl-all (deb-at kxy kxd) (:edges w))))
(a/defn edge-debtor-kept [kxy :- Nat, kxd :- Nat, w :- World] Bool (Bool.and (well-formed w) (edge-debtor-kept-rest kxy kxd w)))
