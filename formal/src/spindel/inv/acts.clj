(ns ^:ansatz/lean spindel.inv.acts
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.acts."
  (:require [ansatz.core :as a]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.walk :as walk]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.progress.casc :refer :all]))

;; ===========================================================================
;; Part A. The invariant
;; ===========================================================================

;; a run with an activation is parked and holds no slice
(a/defn good-row [r :- RunRow] Bool (Bool.and (Nat.beq (:act r) act-parked) (Bool.not (:slice r))))
(a/defn good-for [x :- Nat, r :- RunRow] Bool (Bool.or (Bool.not (Nat.beq (:id r) x)) (good-row r)))
(a/defn act-rows-good [rs :- (List RunRow), a :- ActRow] Bool (tbl-all (good-for (:run a)) rs))
;; an activation's run id is below the allocator (a run created later is never its run)
(a/defn act-below [n :- Nat, a :- ActRow] Bool (Nat.blt (:run a) n))
;; at most one activation per run
(a/defn same-run-id [a :- ActRow, b :- ActRow] Bool
  (Bool.or (Bool.not (Nat.beq (:run b) (:run a))) (Nat.beq (:id b) (:id a))))
(a/defn act-sole [as :- (List ActRow), a :- ActRow] Bool (tbl-all (same-run-id a) as))

(a/defn acts-ok-with [P :- (=> (List RunRow) ActRow Bool), w :- World] Bool
  (Bool.and (tbl-all (act-below (:next-id w)) (:acts w))
   (Bool.and (tbl-all (P (:runs w)) (:acts w)) (tbl-all (act-sole (:acts w)) (:acts w)))))
(a/defn acts-parked-rest [w :- World] Bool (acts-ok-with act-rows-good w))
(a/defn acts-parked [w :- World] Bool (Bool.and (well-formed w) (acts-parked-rest w)))

;; inside T6: the activations of run x (all with id a) are exempt from good rows
(a/structure Ex [] (x Nat) (a Nat))
(a/defn act-rows-good-x [e :- Ex, rs :- (List RunRow), c :- ActRow] Bool
  (if (Nat.beq (:run c) (:x e)) (Nat.beq (:id c) (:a e)) (act-rows-good rs c)))
(a/defn acts-parked-exempt-rest [e :- Ex, w :- World] Bool (acts-ok-with (act-rows-good-x e) w))
(a/defn acts-parked-exempt [e :- Ex, w :- World] Bool (Bool.and (well-formed w) (acts-parked-exempt-rest e w)))

(a/defn bnot-of [A :- Type :implicit, p :- (=> A Bool), c :- A] Bool (Bool.not (p c)))

;; ---- T14's local part: the run is done and every activation of it is gone

(a/defn arg-or [x :- Nat, rs :- (List RunRow), c :- ActRow] Bool (Bool.or (act-of-run x c) (act-rows-good rs c)))

(a/defn act-id-is [x :- Nat, c :- ActRow] Bool (Nat.beq (act-id c) x))
