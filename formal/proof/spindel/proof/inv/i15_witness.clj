(ns ^:ansatz/lean spindel.proof.inv.i15-witness
  "Run and result evidence for I15. Provenance is independent of the graph
  and validity caches that it checks."
  (:require [ansatz.core :as a]
            [spindel.inv.i15-witness :refer :all]
            [spindel.state :refer :all]
            [spindel.proof.state :refer :all]))

(a/theorem i15-track-version [r :- RunRow, s :- SourceRow]
  (= (:version (i15-track-read r s)) (:version s)) (rfl))

(a/theorem i15-dirty-epoch [c :- CompRow, p :- I15Result]
  (=> (= (Nat.beq (:done-epoch c) (:epoch c)) false)
      (= (i15-result-epoch c p) false))
  (intro he) (simp only [i15-result-epoch he Bool.false_and]))

(a/theorem i15-stale-completion [g :- I15Ghost, r :- RunRow, c :- CompRow, res :- RunResult]
  (=> (= (Nat.beq (:epoch r) (:epoch c)) false)
      (= (:results (i15-publish g r c res)) (:results g)))
  (intro h) (simp only [i15-publish h]))

(a/theorem i15-stale-single-read [v :- Valid, rd :- I15Read]
  (=> (= (Nat.beq (:version v) (:version rd)) false)
      (= (i15-exact (List.cons Valid v (List.nil Valid))
                    (List.cons I15Read rd (List.nil I15Read))) false))
  (intro hv)
  (simp only [i15-exact i15-remove i15-read-at hv Bool.and_false]))
