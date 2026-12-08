(ns ^:ansatz/lean spindel.inv.acyclic
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.acyclic."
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
            [spindel.inv.base :refer :all]))

;; ===========================================================================
;; Part B. The scope tables: parents of edited tables; Bool <-> Prop
;; ===========================================================================

;; the parent list of a found scope row (scope-up, unfolded)
(a/defn cy-par [o :- (Option ScopeRow)] (List Nat) (match o none (List.nil Nat) (some s) (nz (:parent s))))

;; every parent below n: the parent of anything is below n
(a/defn cy-par-below [n :- Nat, s :- ScopeRow] Bool (Nat.blt (:parent s) n))

;; the invariant (executable): no scope is on its own ancestor chain
(a/defn scope-acyc-at [w :- World, s :- ScopeRow] Bool (Bool.not (reach-mem (:id s) (scope-ancestors w (:id s)))))
(a/defn scopes-acyclic [w :- World] Bool (tbl-all (scope-acyc-at w) (:scopes w)))

;; ===========================================================================
;; Part C. The bundle scope-parents-acyclic and its primitives
;; ===========================================================================

(a/defn scope-parents-acyclic-rest [w :- World] Bool
  (Bool.and (tbl-all (cy-par-below (:next-id w)) (:scopes w)) (scopes-acyclic w)))
(a/defn scope-parents-acyclic [w :- World] Bool (Bool.and (well-formed w) (scope-parents-acyclic-rest w)))
