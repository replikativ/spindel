(ns ^:ansatz/lean spindel.progress.l5
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.progress.l5."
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
            [spindel.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.inv.i10 :refer :all]
            [spindel.inv.i11 :refer :all]
            [spindel.progress.measures :refer :all]))

;; ---- h-mem as a step invariant: at a non-quiescent point a task member's run may be running,
;; so the fact the step keeps says "alive"; at a quiescent point alive means parked

(a/defn task-alive-at [w :- World, y :- Nat] Bool
  (match (task-find w y) none false (some t) (opt-test run-alive (run-find w (:run t)))))
(a/defn mem-y-ok2 [w :- World, x :- Nat, y :- Nat] Bool
  (Bool.or (blocked-leaf w y)
   (Bool.or (Bool.and (task-has w y) (task-alive-at w y))
            (Bool.and (waiting-at w y) (reach-mem y (dep-debtors (:edges w) x))))))
(a/defn mem-ok2 [w :- World, c :- CompRow] Bool
  (Bool.or (Bool.not (blocked-base w (:id c))) (tbl-all (mem-y-ok2 w (:id c)) (blocked-deps w (:id c)))))
(a/defn h-mem2 [w :- World] Bool (tbl-all (mem-ok2 w) (:comps w)))

;; ===========================================================================
;; Part B. I5's dep-final clause as the model has it (tripwire)
;; ===========================================================================

;; Literal I5 (`lit-i5-dep-final`: no armed dep edge has a final debtor) was false for unfilled
;; activation members before Z#53 (T10 kept them armed); closing a source now fills them first
;; (rule.clj `wake-closed`), inv_test `literal-i5-member-final-resolved`. The weaker reading below
;; (an armed dep edge on a final debtor is an unfilled member) stays as a tripwire.
(a/defn dep-final-mem-ok [w :- World, e :- EdgeRow] Bool
  (Bool.or (dep-final-ok w e) (tbl-any (act-has-member (:id e)) (:acts w))))
(a/defn i5-dep-final-mem [w :- World] Bool (tbl-all (dep-final-mem-ok w) (:edges w)))

;; ===========================================================================
;; Part C. The settle worklist empties within its fuel (`settle-done`)
;; ===========================================================================

;; Potential: |queue| + #marked edges. A pop of d settles d: every marked out-edge of d is
;; unmarked (each id of `tbl-scan edge-id (out-dep d)` is unmarked by its settle-edge, no edit of
;; a settle marks an edge or changes an edge's kind or debtor), and `settle-next` lists at most
;; one creditor per such edge. So |queue| + #marked drops by >= 1 per pop, and it starts below
;; 2 + |edges| (`settle-fuel`).

(a/defn sd-marked [e :- EdgeRow] Bool (:marked e))
(a/defn em-other [d :- Nat, e :- EdgeRow] Bool (Bool.and (:marked e) (Bool.not (out-dep d e))))
(a/defn sd-row [d :- Nat, ys :- (List Nat), e :- EdgeRow] Bool (Bool.or (Bool.not (out-marked d e)) (reach-mem (:id e) ys)))
;; es2 arises from es by edits that mark no edge and keep ids, kinds and debtors
(a/defn es-nm [es :- (List EdgeRow), es2 :- (List EdgeRow)] Prop
  (forall [d :- Nat, ys :- (List Nat)]
    (And (=> (= (tbl-all (sd-row d ys) es) true) (= (tbl-all (sd-row d ys) es2) true))
         (<= (tbl-count (em-other d) es2) (tbl-count (em-other d) es)))))

;; an edge function that keeps id, kind and debtor and marks nothing
(a/defn ekeep [f :- (=> EdgeRow EdgeRow), e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:id (f e)) (:id e))
   (Bool.and (Nat.beq (:kind (f e)) (:kind e))
    (Bool.and (Nat.beq (:debtor (f e)) (:debtor e)) (Bool.or (Bool.not (:marked (f e))) (:marked e))))))

;; the fire part of a settle-edge
(a/defn settle-fire [ver :- Nat, w :- World, e :- EdgeRow] World
  (if (Nat.beq (:phase e) ph-armed) (if (Bool.or (edge-behind ver e) (member-current w e)) (fire-dep w e) w) w))
