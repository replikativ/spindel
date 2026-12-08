(ns ^:ansatz/lean spindel.completion.open-scopes
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.completion.open-scopes."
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
            [spindel.inv.base :refer :all]
            [spindel.inv.acyclic :refer [cy-par]]
            [spindel.inv.i1-scopes :refer [not-in]]
            [spindel.inv.i1-runs :refer [i1-runs]]
            [spindel.inv.i1-owners]))

;; ===========================================================================
;; Part A. The invariant
;; ===========================================================================

(a/defn os-need [s :- ScopeRow] Bool (Bool.and (:open s) (Bool.not (Nat.beq (:kind s) scope-root))))
(a/defn run-within [w :- World, y :- Nat, q :- RunRow] Bool (scope-within w y (:scope q)))
(a/defn hw [w :- World, y :- Nat] Bool (tbl-any (run-within w y) (:runs w)))
(a/defn os-ok [w :- World, s :- ScopeRow] Bool (Bool.or (Bool.not (os-need s)) (hw w (:id s))))
(a/defn open-scopes-have-runs-rest [w :- World] Bool (tbl-all (os-ok w) (:scopes w)))
(a/defn open-scopes-have-runs [w :- World] Bool (Bool.and (well-formed w) (open-scopes-have-runs-rest w)))

;; a run of w2 for every run of w, with the same run scope
(a/defn rcov [rs :- (List RunRow), q :- RunRow] Bool (tbl-any (fn [q2 :- RunRow] (Nat.beq (:scope q2) (:scope q))) rs))

;; ===========================================================================
;; Part D. The run-scope subtree converges (Z#18 `scope-subtree`): it holds every scope whose chain reaches it
;; ===========================================================================

(a/defn sc-pars [ss :- (List ScopeRow)] (List Nat)
  (match ss nil (List.nil Nat) (cons h t) (List.cons Nat (:parent h) (sc-pars t))))
(a/defn nd-ins [x :- Nat, acc :- (List Nat)] (List Nat) (if (nat-mem x acc) acc (List.cons Nat x acc)))
(a/defn nd-list [xs :- (List Nat)] (List Nat) (match xs nil (List.nil Nat) (cons h t) (nd-ins h (nd-list t))))

(a/defn pc-sum [ss :- (List ScopeRow), us :- (List Nat)] Nat
  (match us nil 0 (cons u t) (+ (tbl-count (parent-is u) ss) (pc-sum ss t))))
(a/defn par-in [us :- (List Nat), s :- ScopeRow] Bool (nat-mem (:parent s) us))
(a/defn cl-by [D :- (=> Nat Bool), s :- ScopeRow] Bool (Bool.or (Bool.not (D (:id s))) (Bool.not (:open s))))

;; ---- the bundle open-scopes-have-runs-exempt x: every scope row with os-need has a witness run whose id is not x
(a/defn run-within-ne [w :- World, y :- Nat, x :- Nat, q :- RunRow] Bool
  (Bool.and (Bool.not (Nat.beq (:id q) x)) (scope-within w y (:scope q))))
(a/defn hwx [w :- World, y :- Nat, x :- Nat] Bool (tbl-any (run-within-ne w y x) (:runs w)))
(a/defn ox-ok [x :- Nat, w :- World, s :- ScopeRow] Bool (Bool.or (Bool.not (os-need s)) (hwx w (:id s) x)))
(a/defn open-scopes-have-runs-exempt-rest [xr9 :- Nat, w :- World] Bool (tbl-all (ox-ok xr9 w) (:scopes w)))
(a/defn open-scopes-have-runs-exempt [xr9 :- Nat, w :- World] Bool (Bool.and (well-formed w) (open-scopes-have-runs-exempt-rest xr9 w)))
