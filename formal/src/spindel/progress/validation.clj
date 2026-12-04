(ns ^:ansatz/lean spindel.progress.validation
  "Fuel suffices for the debtor-first validation and restoration walk. Each
  untouched computation can pay for scanning its validity entries once. A
  scan pays for visiting a debtor and checking its version after the visit."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.reach :refer :all]
            [spindel.edits :refer :all]
            [spindel.engine :refer :all]
            [spindel.validation :refer :all]
            [spindel.progress.react :refer :all]))

;; A scan costs one final step and three per remaining entry. Marking a
;; computation seen transfers that much credit from the table to the scan.
(a/defn scan-cost [n :- Nat] Nat (+ (* 3 n) 1))
(a/defn row-credit [seen :- (List Nat), k :- CK8] Nat
  (if (reach-mem (:id k) seen) 0 (scan-cost (:nv k))))
(a/defn table-credit [seen :- (List Nat), ks :- (List CK8)] Nat
  (match ks nil 0 (cons k t) (+ (row-credit seen k) (table-credit seen t))))

(a/theorem visit-credit-le [x :- Nat, seen :- (List Nat), ks :- (List CK8)]
  (<= (table-credit (List.cons Nat x seen) ks) (table-credit seen ks))
  (induction ks)
  (case [nil] (simp only [table-credit]) (omega))
  (case [cons k t ih]
    (simp only [table-credit row-credit reach-mem-cons])
    (cases hx (Nat.beq (:id k) x))
    (all_goals (simp only [hx Bool.true_or Bool.false_or ite_true]))
    (all_goals (omega))))

(a/theorem visit-pays-for-scan [x :- Nat, seen :- (List Nat), c :- CompRow, cs :- (List CompRow)]
  (=> (= (tbl-find comp-id x cs) (Option.some CompRow c))
      (= (reach-mem x seen) false)
      (<= (+ (table-credit (List.cons Nat x seen) (ck8s cs)) (scan-cost (List.length Valid (:validity c))))
          (table-credit seen (ck8s cs))))
  (induction cs)
  (case [nil] (intros h hs) (simp only [tbl-find] at h) (cases h))
  (case [cons k t ih]
    (intros h hs)
    (cases hx (Nat.beq (comp-id k) x))
    (case [true]
      (simp only [tbl-find hx] at h)
      (have eq := (Option.some.inj h))
      (have ix (= (:id k) x)) (exact (Nat.eq_of_beq_eq_true hx))
      (rw [eq] at ix)
      (rw [eq])
      (simp only [ck8s table-credit row-credit ck8 ix reach-mem-cons Nat.beq_refl Bool.true_or ite_true hs ite_false])
      (have dr := (visit-credit-le x seen (ck8s t)))
      (omega))
    (case [false]
      (simp only [tbl-find hx] at h)
      (have nx (= (Nat.beq (:id k) x) false)) (exact hx)
      (have dr := (ih h hs))
      (simp only [ck8s table-credit row-credit ck8 reach-mem-cons nx Bool.false_or])
      (omega))))

(a/theorem clear-credit-le [x :- Nat, seen :- (List Nat), ks :- (List CK8)]
  (<= (table-credit seen (tbl-upd ck8-id x ck8-react ks)) (table-credit seen ks))
  (induction ks)
  (case [nil] (simp only [table-credit tbl-upd]) (omega))
  (case [cons k t ih]
    (cases hx (Nat.beq (ck8-id k) x))
    (case [false] (simp only [tbl-upd hx table-credit]) (omega))
    (case [true]
      (simp only [tbl-upd hx table-credit row-credit ck8-react])
      (cases hs (reach-mem (:id k) seen))
      (all_goals (simp only [hs ite_true ite_false scan-cost]))
      (all_goals (omega)))))

(a/theorem ck8-demand-row [c :- CompRow] (= (ck8 (comp-demand-row c)) (ck8-react (ck8 c))) (rfl))
(a/defn unused-credit [w :- World, seen :- (List Nat)] Nat
  (table-credit seen (ck8s (:comps w))))
(a/theorem invalid-credit-le [w :- World, x :- Nat, seen :- (List Nat)]
  (<= (unused-credit (comp-upd w x comp-demand-row) seen) (unused-credit w seen))
  (simp only [unused-credit comp-upd set-comps (ck8s-upd-g x comp-demand-row ck8-react ck8-demand-row (:comps w))])
  (exact (clear-credit-le x seen (ck8s (:comps w)))))
(a/theorem restored-credit-le [w :- World, c :- CompRow, seen :- (List Nat)]
  (<= (unused-credit (react-one w c) seen) (unused-credit w seen))
  (simp only [unused-credit react-one])
  (rw [(ck8-react-edges (:validity c) (comp-upd w (:id c) comp-react-row) (:id c))])
  (simp only [comp-upd set-comps (ck8s-upd-g (:id c) comp-react-row ck8-react ck8-react-row (:comps w))])
  (exact (clear-credit-le (:id c) seen (ck8s (:comps w)))))

(a/theorem initial-credit-bound [cs :- (List CompRow)]
  (<= (table-credit (List.nil Nat) (ck8s cs))
      (+ (List.length Nat (tbl-ids comp-id cs)) (* 3 (List.length Nat (all-valid-zeros cs)))))
  (induction cs)
  (case [nil] (simp only [ck8s table-credit tbl-ids all-valid-zeros nlen-nil]) (omega))
  (case [cons c t ih]
    (simp only [ck8s table-credit row-credit reach-mem ck8 ite_false scan-cost
                tbl-ids nlen-cons all-valid-zeros nlen-app vz-len])
    (omega)))

(a/theorem finish-credit-le [w :- World, x :- Nat, valid :- Bool, seen :- (List Nat)]
  (<= (unused-credit (finish-validation w x valid) seen) (unused-credit w seen))
  (cases hf (comp-find w x))
  (case [none] (simp only [finish-validation hf]) (omega))
  (case [some c]
    (cases hi (:idle c))
    (case [false] (simp only [finish-validation hf hi]) (omega))
    (case [true]
      (cases ha (Bool.and valid (valid-debtors-awake w c)))
      (case [false] (simp only [finish-validation hf hi ha]) (exact (invalid-credit-le w x seen)))
      (case [true] (simp only [finish-validation hf hi ha]) (exact (restored-credit-le w c seen))))))

(a/defn job-cost [j :- ValidateJob] Nat
  (match j
    (visit x) 1
    (scan x es) (scan-cost (List.length Valid es))
    (check x v es) (+ (scan-cost (List.length Valid es)) 1)))
(a/defn jobs-cost [js :- (List ValidateJob)] Nat
  (match js nil 0 (cons j t) (+ (job-cost j) (jobs-cost t))))
(a/defn remaining-cost [s :- Validating] Nat
  (+ (unused-credit (:world s) (:seen s)) (jobs-cost (:jobs s))))

(a/theorem validation-job-decreases [w :- World, j :- ValidateJob, t :- (List ValidateJob), seen :- (List Nat)]
  (< (remaining-cost (validate-job w j t seen))
     (remaining-cost (Validating.mk w (List.cons ValidateJob j t) seen)))
  (cases j)
  (case [visit x]
    (cases hf (comp-find w x))
    (case [none] (simp only [remaining-cost validate-job hf jobs-cost job-cost]) (omega))
    (case [some c]
      (cases hi (Bool.and (:idle c) (Bool.not (reach-mem x seen))))
      (case [false] (simp only [remaining-cost validate-job hf hi jobs-cost job-cost]) (omega))
      (case [true]
        (cases hz (Nat.beq (:done-epoch c) 0))
        (case [false]
          (simp only [remaining-cost validate-job hf hi hz jobs-cost job-cost unused-credit])
          (simp only [Bool.and_eq_true] at hi)
          (have less := (visit-pays-for-scan x seen c (:comps w) hf (bnot-true _ (And.right hi))))
          (omega))
        (case [true]
          (simp only [remaining-cost validate-job hf hi hz jobs-cost job-cost])
          (have le := (finish-credit-le w x false seen))
          (omega)))))
  (case [scan x es]
    (cases es)
    (case [nil]
      (simp only [remaining-cost validate-job jobs-cost job-cost scan-cost List.length])
      (have le := (finish-credit-le w x true seen)) (omega))
    (case [cons v es]
      (simp only [remaining-cost validate-job jobs-cost job-cost scan-cost vlen-cons])
      (omega)))
  (case [check x v es]
    (cases hv (valid-debtor-after w v))
    (case [true] (simp only [remaining-cost validate-job hv jobs-cost job-cost]) (omega))
    (case [false] (simp only [remaining-cost validate-job hv jobs-cost job-cost])
      (have le := (finish-credit-le w x false seen)) (omega))))

(a/theorem validation-jobs-drain [fuel :- (List Nat)]
  (forall [s :- Validating] (=> (< (remaining-cost s) (List.length Nat fuel))
      (= (:jobs (validate-jobs fuel s)) (List.nil ValidateJob))))
  (induction fuel)
  (case [nil] (intros s h) (rw [nlen-nil] at h) (omega))
  (case [cons u f ih]
    (intros s h)
    (rw [nlen-cons] at h)
    (cases hj (:jobs s))
    (case [nil] (simp only [validate-jobs hj]))
    (case [cons j t]
      (simp only [validate-jobs hj])
      (apply (ih _))
      (have less := (validation-job-decreases (:world s) j t (:seen s)))
      (simp only [remaining-cost hj] at h)
      (simp only [remaining-cost] at less)
      (simp only [remaining-cost])
      (omega))))

;; No ordering or acyclicity premise is needed for the resource bound:
;; successful expansion records the id even if an input contains a cycle.
(a/theorem validation-fuel-suffices [w :- World, d :- Nat]
  (= (:jobs (validation-result w d)) (List.nil ValidateJob))
  (simp only [validation-result])
  (apply (validation-jobs-drain _ _))
  (have le := (initial-credit-bound (:comps w)))
  (simp only [remaining-cost unused-credit jobs-cost job-cost validate-fuel nlen-app nlen-cons])
  (omega))
