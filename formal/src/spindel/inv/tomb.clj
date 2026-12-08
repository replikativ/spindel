(ns ^:ansatz/lean spindel.inv.tomb
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.tomb."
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
            [spindel.inv.idle :refer :all]))

;; ===========================================================================
;; Part A. The rest part and the row-set lemmas
;; ===========================================================================

(a/defn ta-one [cs :- (List CompRow), r :- RunRow] Bool (Bool.or (Bool.not (run-alive r)) (untomb cs (:of r))))
(a/defn gtk [cs :- (List CompRow), rs :- (List RunRow), es :- (List EdgeRow)] Bool
  (Bool.and (tbl-all (ta-one cs) rs) (tbl-all (dep-untomb cs) es)))
(a/defn tombs-dormant-keys-ok [y :- Nat, cs :- (List CompRow), rs :- (List RunRow), es :- (List EdgeRow)] Bool
  (Bool.and (gtk cs rs es) (untomb cs y)))

;; ---- untomb under computation edits

;; a computation edit that never makes a row a tombstone (pointwise)
(a/defn no-entomb [f :- (=> CompRow CompRow), c :- CompRow] Bool (Bool.or (Bool.not (:tomb (f c))) (:tomb c)))

;; ---- key forms (frames provable by rfl)

(a/structure CKT [] (id Nat) (tomb Bool))
(a/defn ckt [c :- CompRow] CKT (CKT.mk (:id c) (:tomb c)))

;; ===========================================================================
;; Part B. The bundle tombs-dormant and its primitives
;; ===========================================================================

(a/defn tombs-dormant-rest [y :- Nat, w :- World] Bool (tombs-dormant-keys-ok y (:comps w) (:runs w) (:edges w)))
(a/defn tombs-dormant [y :- Nat, w :- World] Bool (Bool.and (well-formed w) (tombs-dormant-rest y w)))

;; a run edit on the rows with id x that keeps every alive row's computation no tombstone
(a/defn rq-t [cs :- (List CompRow), f :- (=> RunRow RunRow), q :- RunRow] Bool
  (Bool.or (Bool.not (run-alive (f q))) (untomb cs (:of (f q)))))

;; ---- the round context of the other bundles' normalization proofs: acts-alive and tombs-dormant 0
(a/defn trc [w :- World] Bool (Bool.and (acts-alive w) (tombs-dormant 0 w)))
