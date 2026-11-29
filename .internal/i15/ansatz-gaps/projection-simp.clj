;; Reduced by the proof-gaps branch from the simplification used by dn2-of-ncw.
;; From formal/: bash ../.internal/i15/jvm.sh clojure -J-Xss16m -M -i ../.internal/i15/ansatz-gaps/projection-simp.clj
;; The companion Lean 4.36 script proves the same statement with the same simp set.
(ns ^:ansatz/lean projection-simp-regression
  (:require [ansatz.core :as a]))

(a/load-init!)

(a/structure GapRunRow [] (id Nat) (alive Bool))
(a/structure GapRunKey [] (id Nat) (alive Bool))

(a/defn gap-run-key [r :- GapRunRow] GapRunKey (GapRunKey.mk (:id r) (:alive r)))
(a/defn gap-reach-mem [x :- Nat, xs :- (List Nat)] Bool
  (match xs nil false (cons h t) (Bool.or (Nat.beq x h) (gap-reach-mem x t))))
(a/defn gap-row-ok [xs :- (List Nat), b :- Bool, r :- GapRunKey] Bool
  (Bool.or (gap-reach-mem (:id r) xs) b))

(a/theorem gap-row-ok-of-mem [xs :- (List Nat), b :- Bool, r :- GapRunRow]
  (=> (= (gap-reach-mem (:id r) xs) true)
      (= (gap-row-ok xs b (gap-run-key r)) true))
  (intro hk)
  (have hk2 (= (gap-reach-mem (:id (gap-run-key r)) xs) true)) (exact hk)
  (simp only [gap-row-ok hk2 Bool.true_or]))
