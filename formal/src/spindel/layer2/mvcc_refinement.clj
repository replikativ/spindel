(ns ^:ansatz/lean spindel.layer2.mvcc-refinement
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.layer2.mvcc-refinement."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.reach :refer [reach-mem]]
            [spindel.util]
            [spindel.layer2.sys]
            [spindel.layer2.mvcc :refer :all]))

;; The physical table holds row images as opaque Nats and starts with an
;; empty domain. Logical ids reserved for administration do not name images.
(a/defn mv-row-domain [w :- World, i :- Nat] Bool
  (Bool.and (Nat.blt root-scope-id i) (reach-mem i (all-ids w))))

(a/defn mv-world-rep [s :- MSt, u :- Nat, w :- World, encode :- (=> World Nat Nat)] Prop
  (And (= ((:act s) u) true)
    (forall [i :- Nat]
      (And (= (((:dom s) u) i) (mv-row-domain w i))
           (=> (= (mv-row-domain w i) true) (= (((:tab s) u) i) (encode w i)))))))

(a/defn mv-system-rep [s :- MSt, cells :- (=> Nat Cell), pubs :- (=> Nat Pub),
                        cell-slot :- (=> Nat Nat), pub-slot :- (=> Nat Nat), encode :- (=> World Nat Nat)] Prop
  (And (forall [k :- Nat]
        (=> (= (:live (cells k)) true) (= (:complete (cells k)) false)
            (And (= ((:bas s) (cell-slot k)) false)
                 (mv-world-rep s (cell-slot k) (:world (cells k)) encode))))
       (forall [p :- Nat]
        (=> (= (:live (pubs p)) true)
            (And (= ((:bas s) (pub-slot p)) true)
                 (mv-world-rep s (pub-slot p) (:basis (pubs p)) encode))))))

(a/defn mv-cell-slot-unshared [cells :- (=> Nat Cell), pubs :- (=> Nat Pub),
                              cell-slot :- (=> Nat Nat), pub-slot :- (=> Nat Nat), k :- Nat] Prop
  (And (forall [j :- Nat] (=> (= (Nat.beq j k) false) (= (:live (cells j)) true) (= (:complete (cells j)) false)
                               (= (Nat.beq (cell-slot j) (cell-slot k)) false)))
       (forall [p :- Nat] (=> (= (:live (pubs p)) true) (= (Nat.beq (pub-slot p) (cell-slot k)) false)))))
