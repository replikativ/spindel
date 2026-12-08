(ns ^:ansatz/lean spindel.inv.i5
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.i5."
  (:require [ansatz.core :as a]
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
            [spindel.inv.i1-scopes :refer :all]))

;; ===========================================================================
;; Part A. Finality, the bundle, its primitives
;; ===========================================================================

;; ---- finality of a debtor read from the source and task tables
(a/defn sfin [s :- SourceRow] Bool (Bool.or (Bool.not (:open s)) (source-delivered s)))
(a/defn find-or [A :- Type :implicit, g :- (=> A Bool), k :- Bool, o :- (Option A)] Bool
  (match o none k (some r) (g r)))
(a/defn fin-st [xs :- (List SourceRow), ts :- (List TaskRow), d :- Nat] Bool
  (find-or sfin (find-or task-done false (tbl-find task-id d ts)) (tbl-find source-id d xs)))

;; an armed dep edge has a non-final debtor (F) or an exempt one (xd)
(a/defn dfk [xd :- (List Nat), F :- (=> Nat Bool), e :- EdgeRow] Bool
  (Bool.or (Bool.or (Bool.not (Nat.beq (:kind e) ek-dep))
                    (Bool.or (Bool.not (Nat.beq (:phase e) ph-armed)) (Bool.not (F (:debtor e)))))
           (reach-mem (:debtor e) xd)))
(a/defn i5-dep-final-rest [xd :- (List Nat), w :- World] Bool (tbl-all (dfk xd (fin-st (:sources w) (:tasks w))) (:edges w)))
(a/defn i5-dep-final [xd :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (i5-dep-final-rest xd w)))

;; ---- the rest under edits: finality only lost, edges filtered or keyed edits

(a/structure EK5 [] (kind Nat) (phase Nat) (debtor Nat))
(a/defn ek5 [e :- EdgeRow] EK5 (EK5.mk (:kind e) (:phase e) (:debtor e)))
(a/defn dfk5 [xd :- (List Nat), F :- (=> Nat Bool), k :- EK5] Bool
  (Bool.or (Bool.or (Bool.not (Nat.beq (:kind k) ek-dep))
                    (Bool.or (Bool.not (Nat.beq (:phase k) ph-armed)) (Bool.not (F (:debtor k)))))
           (reach-mem (:debtor k) xd)))

;; ===========================================================================
;; Part B. Fires discharge their edge (the escape predicate)
;; ===========================================================================

;; ===========================================================================
;; Fires discharge their edge: the escape predicate jn (an edge is fine, or escapes by esc over
;; the activations), jm (... or has id y)
;; ===========================================================================

(a/defn mem-in [i :- Nat, as :- (List ActRow)] Bool (tbl-any (act-has-member i) as))
(a/defn jn [xd :- (List Nat), F :- (=> Nat Bool), esc :- (=> (List ActRow) EdgeRow Bool), as :- (List ActRow), e :- EdgeRow] Bool
  (Bool.or (dfk xd F e) (esc as e)))
(a/defn jm [xd :- (List Nat), F :- (=> Nat Bool), esc :- (=> (List ActRow) EdgeRow Bool), as :- (List ActRow), y :- Nat, e :- EdgeRow] Bool
  (Bool.or (jn xd F esc as e) (Nat.beq (:id e) y)))
(a/defn jw [xd :- (List Nat), esc :- (=> (List ActRow) EdgeRow Bool), w :- World] Bool
  (tbl-all (jn xd (fin-st (:sources w) (:tasks w)) esc (:acts w)) (:edges w)))
(a/defn jwy [xd :- (List Nat), esc :- (=> (List ActRow) EdgeRow Bool), y :- Nat, w :- World] Bool
  (tbl-all (jm xd (fin-st (:sources w) (:tasks w)) esc (:acts w) y) (:edges w)))
(a/defn esc-mono [esc :- (=> (List ActRow) EdgeRow Bool)] Prop
  (forall [as :- (List ActRow), bs :- (List ActRow), e :- EdgeRow]
    (=> (forall [i :- Nat] (=> (= (mem-in i bs) true) (= (mem-in i as) true))) (= (esc as e) true) (= (esc bs e) true))))

;; ---- the source and task tables (finality) under the fire
(a/structure ST5 [] (srcs (List SourceRow)) (tsks (List TaskRow)))
(a/defn st5 [w :- World] ST5 (ST5.mk (:sources w) (:tasks w)))

;; ---- the rows with id y (unique ids: they share the found row's kind, phase and debtor)
(a/defn ek-eq [e0 :- EdgeRow, r :- EdgeRow] Bool
  (Bool.and (Nat.beq (:kind r) (:kind e0)) (Bool.and (Nat.beq (:phase r) (:phase e0)) (Nat.beq (:debtor r) (:debtor e0)))))

;; ---- a fold of fires over a list L of edge ids: L's edges escape before, are discharged after
(a/defn esc-l [L :- (List Nat), esc :- (=> (List ActRow) EdgeRow Bool), as :- (List ActRow), e :- EdgeRow] Bool
  (Bool.or (reach-mem (:id e) L) (esc as e)))

;; the closed-source escape: an armed member-free edge on x (T10 removes it)
(a/defn esc-cl [x :- Nat, as :- (List ActRow), e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:debtor e) x) (Bool.not (mem-in (:id e) as))))

(a/defn de-has [d :- Nat, ps :- (List DE)] Bool (tbl-any (fn [p :- DE] (Nat.beq (:deb p) d)) ps))

;; an armed edge on a final debtor that the fast path will fire: its debtor is a member debtor still
;; to be filled (D) and it is the debtor's recorded member edge
(a/defn esc6 [ps :- (List DE), D :- (List Nat), as :- (List ActRow), e :- EdgeRow] Bool
  (Bool.and (de-has (:debtor e) ps) (Bool.and (reach-mem (:debtor e) D) (Nat.beq (:id e) (pair-edge (:debtor e) ps)))))

;; Z#61: once the activation resolved (an `any`'s first fill, a failing `all`), a ready debtor's
;; pair edge is no member: the fast fill leaves it, and it stays exempt (`escn`: a pair edge of D
;; that is no member) until T10 after the fills removes it (or its debtor is not final)
(a/defn escn [ps :- (List DE), D :- (List Nat), as :- (List ActRow), e :- EdgeRow] Bool
  (Bool.and (esc6 ps D as e) (Bool.not (mem-in (:id e) as))))
(a/defn escf [ps :- (List DE), T :- (List Nat), D :- (List Nat), as :- (List ActRow), e :- EdgeRow] Bool
  (Bool.or (esc6 ps T as e) (escn ps D as e)))

;; the combined bundle: chain-to-i5-dep-final = chain-to-i1-scopes && i5-dep-final [] (no honest hypothesis)
(a/defn chain-to-i5-dep-final [w :- World] Bool (Bool.and (chain-to-i1-scopes w) (i5-dep-final (List.nil Nat) w)))
