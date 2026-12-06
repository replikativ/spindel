(ns ^:ansatz/lean spindel.progress.validation
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.progress.validation."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.reach :refer :all]
            [spindel.edits :refer :all]
            [spindel.engine :refer :all]
            [spindel.progress.react :refer :all]))

;; A scan costs one final step and three per remaining entry. Marking a
;; computation seen transfers that much credit from the table to the scan.
(a/defn scan-cost [n :- Nat] Nat (+ (* 3 n) 1))
(a/defn row-credit [seen :- (List Nat), k :- CK8] Nat
  (if (reach-mem (:id k) seen) 0 (scan-cost (:nv k))))
(a/defn table-credit [seen :- (List Nat), ks :- (List CK8)] Nat
  (match ks nil 0 (cons k t) (+ (row-credit seen k) (table-credit seen t))))
(a/defn unused-credit [w :- World, seen :- (List Nat)] Nat
  (table-credit seen (ck8s (:comps w))))

(a/defn job-cost [j :- ValidateJob] Nat
  (match j
    (visit x) 1
    (scan x es) (scan-cost (List.length Valid es))
    (check x v es) (+ (scan-cost (List.length Valid es)) 1)))
(a/defn jobs-cost [js :- (List ValidateJob)] Nat
  (match js nil 0 (cons j t) (+ (job-cost j) (jobs-cost t))))
(a/defn remaining-cost [s :- Validating] Nat
  (+ (unused-credit (:world s) (:seen s)) (jobs-cost (:jobs s))))
