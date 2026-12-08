(ns ^:ansatz/lean spindel.inv.i1-scopes
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.i1-scopes."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.inv.i10 :refer :all]
            [spindel.inv.i11 :refer :all]))

;; ===========================================================================
;; Part D. The bundle i1-scopes = well-formed && lit-i1-scope through the transition and normalization
;; ===========================================================================

(a/defn i1-scopes-rest [w :- World] Bool (lit-i1-scope w))
(a/defn i1-scopes [w :- World] Bool (Bool.and (well-formed w) (i1-scopes-rest w)))

;; ---- remove-if-empty: the subtree goes as a whole (no scope outside it has its parent in it)

(a/defn not-in [sub :- (List Nat), y :- Nat] Bool (Bool.not (reach-mem y sub)))

;; the combined bundle: chain-to-i1-scopes = chain-to-i11a && i1-scopes (no honest hypothesis)
(a/defn chain-to-i1-scopes [w :- World] Bool (Bool.and (chain-to-i11a w) (i1-scopes w)))
