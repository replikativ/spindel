(ns ^:ansatz/lean spindel.inv.alive-runs
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.alive-runs."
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
            [spindel.inv.i1-scopes :refer :all]
            [spindel.inv.i8 :refer :all]
            [spindel.inv.comp-facts :refer :all]))

;; ===========================================================================
;; Part A. The bundle
;; ===========================================================================

(a/defn alive-run-latest-c [r :- RunRow, c :- CompRow] Bool (Bool.or (Bool.not (Nat.beq (:id c) (:of r))) (Nat.beq (:run c) (:id r))))
(a/defn alive-run-latest-one [n :- Nat, cs :- (List CompRow), r :- RunRow] Bool
  (Bool.or (Bool.not (run-alive r)) (Bool.and (Nat.blt (:of r) n) (tbl-all (alive-run-latest-c r) cs))))
(a/defn alive-run-latest-k [n :- Nat, cs :- (List CompRow), rs :- (List RunRow)] Bool (tbl-all (alive-run-latest-one n cs) rs))
(a/defn alive-run-latest-rest [w :- World] Bool (alive-run-latest-k (:next-id w) (:comps w) (:runs w)))
(a/defn alive-run-latest [w :- World] Bool (Bool.and (well-formed w) (alive-run-latest-rest w)))

;; ===========================================================================
;; Part B. Transfer lemmas and primitives
;; ===========================================================================

(a/structure ARK [] (id Nat) (run Nat))
(a/defn ark [c :- CompRow] ARK (ARK.mk (:id c) (:run c)))
;; a run edit that keeps (id, of, alive)
(a/structure ARR [] (id Nat) (of Nat) (alive Bool))
(a/defn arrk [r :- RunRow] ARR (ARR.mk (:id r) (:of r) (run-alive r)))
