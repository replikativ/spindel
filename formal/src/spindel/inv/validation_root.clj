(ns ^:ansatz/lean spindel.inv.validation-root
  "An empty worklist after demand certifies that the requested computation
   is awake. Once its initial visit opens a scan, its scan or check is the
   last job on the stack until it finishes."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.step :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.inv.i14 :refer :all]
            [spindel.inv.validation :refer :all]
            [spindel.validation :refer :all]
            [spindel.progress.validation :refer :all]))

(a/theorem validation-react-one-awake [w :- World, c :- CompRow]
  (=> (= (well-formed w) true) (= (awake (:comps (react-one w c)) (:id c)) true))
  (intro hw)
  (have base := (well-formed-comp-upd w (:id c) comp-react-row comp-react-row-id comp-react-row-pending hw))
  (have awakened (= (awake (:comps (comp-upd w (:id c) comp-react-row)) (:id c)) true))
  (exact (awake-wake (:id c) comp-react-row comp-react-row-id (fn [q :- CompRow] (Eq.refl false)) (:comps w)))
  (have support := (comp-awake-owns-run-zero (:id c) _ base awakened))
  (exact (comp-awake-owns-run-awake (:id c) 0 _
           (comp-awake-owns-run-react-edges (:id c) 0 (:validity c) _ (:id c) support))))

(a/theorem finish-validation-awake [w :- World, d :- Nat, valid :- Bool]
  (=> (= (well-formed w) true) (= (awake (:comps (finish-validation w d valid)) d) true))
  (intro hw)
  (cases hf (comp-find w d))
  (case [none] (simp only [finish-validation hf]) (exact (awake-none w d hf)))
  (case [some c]
    (cases hi (:idle c))
    (case [false] (simp only [finish-validation hf hi]) (exact (awake-same w d c hw hf hi)))
    (case [true]
      (cases ok (Bool.and valid (valid-debtors-awake w c)))
      (case [false]
        (simp only [finish-validation hf hi ok])
        (exact (awake-wake d comp-demand-row comp-demand-row-id (fn [q :- CompRow] (Eq.refl false)) (:comps w))))
      (case [true]
        (have id := (tbl-find-id CompRow comp-id d c (:comps w) hf))
        (have ha := (validation-react-one-awake w c hw))
        (change (= (:id c) d) at id)
        (rw [id] at ha)
        (simp only [finish-validation hf hi ok])
        (exact ha)))))

(a/defn root-frame [d :- Nat, job :- ValidateJob] Prop
  (match job
    (visit x) False
    (scan x entries) (= x d)
    (check x entry entries) (= x d)))

(a/defn root-last [d :- Nat, job :- ValidateJob, rest :- (List ValidateJob)] Prop
  (match rest
    nil (root-frame d job)
    (cons next tail) (root-last d next tail)))

(a/defn root-obligation [d :- Nat, w :- World, jobs :- (List ValidateJob)] Prop
  (match jobs
    nil (= (awake (:comps w) d) true)
    (cons job rest) (root-last d job rest)))

(a/theorem validate-job-keeps-suffix [d :- Nat, w :- World, job :- ValidateJob,
                                      next :- ValidateJob, tail :- (List ValidateJob), seen :- (List Nat)]
  (=> (root-last d next tail)
      (root-obligation d (:world (validate-job w job (List.cons ValidateJob next tail) seen))
                         (:jobs (validate-job w job (List.cons ValidateJob next tail) seen))))
  (intro h)
  (cases job)
  (case [visit x]
    (cases hf (comp-find w x))
    (case [none] (simp only [validate-job hf root-obligation]) (exact h))
    (case [some c]
      (cases hi (Bool.and (:idle c) (Bool.not (reach-mem x seen))))
      (case [false] (simp only [validate-job hf hi root-obligation]) (exact h))
      (case [true]
        (cases hz (Nat.beq (:done-epoch c) 0))
        (case [false] (simp only [validate-job hf hi hz root-obligation root-last]) (exact h))
        (case [true] (simp only [validate-job hf hi hz root-obligation]) (exact h)))))
  (case [scan x es]
    (cases es)
    (case [nil] (simp only [validate-job root-obligation]) (exact h))
    (case [cons v t] (simp only [validate-job root-obligation root-last]) (exact h)))
  (case [check x v es]
    (cases hv (valid-debtor-after w v))
    (case [false] (simp only [validate-job hv root-obligation]) (exact h))
    (case [true] (simp only [validate-job hv root-obligation root-last]) (exact h))))

(a/theorem validate-job-root [d :- Nat, w :- World, job :- ValidateJob, rest :- (List ValidateJob), seen :- (List Nat)]
  (=> (= (well-formed w) true) (root-last d job rest)
      (root-obligation d (:world (validate-job w job rest seen)) (:jobs (validate-job w job rest seen))))
  (intros hw h)
  (cases rest)
  (case [cons next tail] (exact (validate-job-keeps-suffix d w job next tail seen h)))
  (case [nil]
    (cases job)
    (case [visit x] (cases h))
    (case [scan x es]
      (change (= x d) at h)
      (cases es)
      (case [nil] (simp only [validate-job root-obligation]) (rw [h]) (exact (finish-validation-awake w d true hw)))
      (case [cons v t] (simp only [validate-job root-obligation root-last root-frame]) (exact h)))
    (case [check x v es]
      (change (= x d) at h)
      (cases hv (valid-debtor-after w v))
      (case [false] (simp only [validate-job hv root-obligation]) (rw [h]) (exact (finish-validation-awake w d false hw)))
      (case [true] (simp only [validate-job hv root-obligation root-last root-frame]) (exact h)))))

(a/theorem root-job-well-formed [w :- World, j :- ValidateJob, js :- (List ValidateJob), seen :- (List Nat)]
  (=> (= (well-formed w) true) (= (well-formed (:world (validate-job w j js seen))) true))
  (intro h)
  (apply (validate-job-preserves (fn [v :- World] (= (well-formed v) true)) w j js seen))
  (intros v x c hf hi ha hv) (exact (well-formed-react-one v c hv))
  (intros v x c hf hi hv) (exact (well-formed-comp-upd v x comp-demand-row comp-demand-row-id comp-demand-row-pending hv))
  (exact h))

(a/theorem validate-jobs-root [d :- Nat, fuel :- (List Nat)]
  (forall [s :- Validating]
    (=> (= (well-formed (:world s)) true) (root-obligation d (:world s) (:jobs s))
        (root-obligation d (:world (validate-jobs fuel s)) (:jobs (validate-jobs fuel s)))))
  (induction fuel)
  (case [nil] (intros s hw h) (exact h))
  (case [cons u f ih]
    (intros s hw h)
    (cases hj (:jobs s))
    (case [nil] (simp only [validate-jobs hj]) (rw [hj] at h) (exact h))
    (case [cons j t]
      (simp only [validate-jobs hj])
      (rw [hj] at h)
      (exact (ih _ (root-job-well-formed _ j t _ hw) (validate-job-root d _ j t _ hw h))))))

(a/theorem initial-visit-root [w :- World, d :- Nat]
  (=> (= (well-formed w) true)
      (root-obligation d (:world (validate-job w (ValidateJob.visit d) (List.nil ValidateJob) (List.nil Nat)))
                         (:jobs (validate-job w (ValidateJob.visit d) (List.nil ValidateJob) (List.nil Nat)))))
  (intro hw)
  (cases hf (comp-find w d))
  (case [none] (simp only [validate-job hf root-obligation]) (exact (awake-none w d hf)))
  (case [some c]
    (cases hi (:idle c))
    (case [false] (simp only [validate-job hf hi Bool.false_and root-obligation]) (exact (awake-same w d c hw hf hi)))
    (case [true]
      (cases hz (Nat.beq (:done-epoch c) 0))
      (case [false] (simp only [validate-job hf hi reach-mem Bool.not_false Bool.and_true hz root-obligation root-last root-frame]))
      (case [true] (simp only [validate-job hf hi reach-mem Bool.not_false Bool.and_true hz root-obligation])
        (exact (finish-validation-awake w d false hw))))))

(a/theorem validation-result-awake [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (awake (:comps (:world (validation-result w d))) d) true))
  (intro hw)
  (have h (root-obligation d (:world (validation-result w d)) (:jobs (validation-result w d))))
  (exact (validate-jobs-root d (nat-tail (validate-fuel w))
           (validate-job w (ValidateJob.visit d) (List.nil ValidateJob) (List.nil Nat))
           (root-job-well-formed w (ValidateJob.visit d) (List.nil ValidateJob) (List.nil Nat) hw)
           (initial-visit-root w d hw)))
  (rw [(validation-fuel-suffices w d)] at h)
  (exact h))

(a/theorem i14-validity-raw-validated-demand [q :- (List Nat), ws :- (List Nat), w :- World, d :- Nat]
  (=> (= (i14-validity-raw q ws true w) true)
      (= (i14-validity-raw q (List.cons Nat d ws) true (:world (validation-result w d))) true))
  (intro h)
  (exact (i14-validity-raw-watch q ws true (:world (validation-result w d)) d
           (validation-result-awake w d (i14-validity-raw-well-formed q ws true w h))
           (validation-result-i14 q ws w d h))))
