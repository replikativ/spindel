(ns ^:ansatz/lean spindel.validation
  "Debtor-first validation of an idle computation. A visit checks each
   recorded dependency in effect order before restoring the owner's edges.
   A later mismatch leaves earlier debtor restorations in place."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.reach :refer [reach-mem]]
            [spindel.step :refer :all]
            [spindel.engine :refer :all]))

(a/inductive ValidateJob []
  (visit [id Nat])
  (scan [id Nat] [entries (List Valid)])
  (check [id Nat] [entry Valid] [entries (List Valid)]))

(a/structure Validating [] (world World) (jobs (List ValidateJob)) (seen (List Nat)))

(a/defn valid-debtor-after [w :- World, v :- Valid] Bool
  (Bool.and (Nat.beq (deb-version w (:debtor v)) (:version v))
            (match (comp-find w (:debtor v))
              none (Bool.or (source-has w (:debtor v)) (task-has w (:debtor v)))
              (some c) (Bool.and (comp-live c) (Bool.not (run-busy w c))))))

(a/defn valid-debtors-awake [w :- World, c :- CompRow] Bool
  (tbl-all (fn [v :- Valid]
             (match (comp-find w (:debtor v))
               none true
               (some q) (Bool.not (:idle q))))
           (:validity c)))

;; Each job can change the world in just two ways. Both require an extant
;; idle computation. Successful restoration also requires awake debtors.
(a/defn finish-validation [w :- World, x :- Nat, valid :- Bool] World
  (match (comp-find w x)
    none w
    (some c) (if (:idle c)
                 (if (Bool.and valid (valid-debtors-awake w c))
                     (react-one w c)
                     (comp-upd w x comp-demand-row))
                 w)))

(a/defn validate-job [w :- World, j :- ValidateJob, rest :- (List ValidateJob), seen :- (List Nat)] Validating
  (match j
    (visit x)
    (match (comp-find w x)
      none (Validating.mk w rest seen)
      (some c) (if (Bool.and (:idle c) (Bool.not (reach-mem x seen)))
                   (if (Nat.beq (:done-epoch c) 0)
                       (Validating.mk (finish-validation w x false) rest seen)
                       (Validating.mk w (List.cons ValidateJob (ValidateJob.scan x (:validity c)) rest)
                                      (List.cons Nat x seen)))
                   (Validating.mk w rest seen)))
    (scan x es)
    (match es
      nil (Validating.mk (finish-validation w x true) rest seen)
      (cons v t) (Validating.mk w
                   (List.cons ValidateJob (ValidateJob.visit (:debtor v))
                     (List.cons ValidateJob (ValidateJob.check x v t) rest)) seen))
    (check x v es)
    (if (valid-debtor-after w v)
        (Validating.mk w (List.cons ValidateJob (ValidateJob.scan x es) rest) seen)
        (Validating.mk (finish-validation w x false) rest seen))))

(a/defn validate-jobs [fuel :- (List Nat), cur :- Validating] Validating
  (match fuel
    nil cur
    (cons u f) (match (:jobs cur)
                 nil cur
                 (cons j t) (validate-jobs f (validate-job (:world cur) j t (:seen cur))))))

(a/defn validate-fuel [w :- World] (List Nat)
  (List.cons Nat 0 (List.cons Nat 0
    (List.append Nat (tbl-ids comp-id (:comps w))
      (List.append Nat (all-valid-zeros (:comps w))
        (List.append Nat (all-valid-zeros (:comps w)) (all-valid-zeros (:comps w))))))))

(a/defn validation-result [w :- World, d :- Nat] Validating
  (validate-jobs (validate-fuel w)
    (Validating.mk w (List.cons ValidateJob (ValidateJob.visit d) (List.nil ValidateJob)) (List.nil Nat))))

(a/defn restore-preserves [p :- (=> World Prop)] Prop
  (forall [w :- World, x :- Nat, c :- CompRow]
    (=> (= (comp-find w x) (Option.some CompRow c)) (= (:idle c) true)
        (= (valid-debtors-awake w c) true) (p w) (p (react-one w c)))))

(a/defn invalidate-preserves [p :- (=> World Prop)] Prop
  (forall [w :- World, x :- Nat, c :- CompRow]
    (=> (= (comp-find w x) (Option.some CompRow c)) (= (:idle c) true)
        (p w) (p (comp-upd w x comp-demand-row)))))

(a/theorem finish-validation-preserves [p :- (=> World Prop), w :- World, x :- Nat, valid :- Bool]
  (=> (restore-preserves p) (invalidate-preserves p) (p w) (p (finish-validation w x valid)))
  (intros restore invalidate h)
  (cases hf (comp-find w x))
  (case [none] (simp only [finish-validation hf]) (exact h))
  (case [some c]
    (cases hi (:idle c))
    (case [false] (simp only [finish-validation hf hi]) (exact h))
    (case [true]
      (cases ha (Bool.and valid (valid-debtors-awake w c)))
      (case [false] (simp only [finish-validation hf hi ha]) (exact (invalidate w x c hf hi h)))
      (case [true] (simp only [finish-validation hf hi ha])
        (simp only [Bool.and_eq_true] at ha)
        (exact (restore w x c hf hi (And.right ha) h))))))

(a/theorem validate-job-preserves [p :- (=> World Prop), w :- World, j :- ValidateJob,
                                  rest :- (List ValidateJob), seen :- (List Nat)]
  (=> (restore-preserves p) (invalidate-preserves p) (p w) (p (:world (validate-job w j rest seen))))
  (intros restore invalidate h)
  (cases j)
  (case [visit x]
    (cases hf (comp-find w x))
    (case [none] (simp only [validate-job hf]) (exact h))
    (case [some c]
      (cases hi (Bool.and (:idle c) (Bool.not (reach-mem x seen))))
      (case [false] (simp only [validate-job hf hi]) (exact h))
      (case [true]
        (cases hz (Nat.beq (:done-epoch c) 0))
        (case [false] (simp only [validate-job hf hi hz]) (exact h))
        (case [true] (simp only [validate-job hf hi hz])
          (exact (finish-validation-preserves p w x false restore invalidate h))))))
  (case [scan x es]
    (cases es)
    (case [nil] (simp only [validate-job]) (exact (finish-validation-preserves p w x true restore invalidate h)))
    (case [cons v t] (simp only [validate-job]) (exact h)))
  (case [check x v es]
    (cases hv (valid-debtor-after w v))
    (case [true] (simp only [validate-job hv]) (exact h))
    (case [false] (simp only [validate-job hv])
      (exact (finish-validation-preserves p w x false restore invalidate h)))))

(a/theorem validate-jobs-preserves [p :- (=> World Prop), fuel :- (List Nat)]
  (=> (restore-preserves p) (invalidate-preserves p)
      (forall [st :- Validating] (=> (p (:world st)) (p (:world (validate-jobs fuel st))))))
  (induction fuel)
  (case [nil] (intros restore invalidate st h) (simp only [validate-jobs]) (exact h))
  (case [cons u f ih]
    (intros restore invalidate st h)
    (cases hj (:jobs st))
    (case [nil] (simp only [validate-jobs hj]) (exact h))
    (case [cons j t] (simp only [validate-jobs hj])
      (exact (ih restore invalidate _ (validate-job-preserves p _ j t _ restore invalidate h))))))

(a/theorem validation-result-well-formed [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (validation-result w d))) true))
  (intro h)
  (have restore (restore-preserves (fn [v :- World] (= (well-formed v) true))))
  (intros v x c hf hi ha hv)
  (exact (well-formed-react-one v c hv))
  (have invalidate (invalidate-preserves (fn [v :- World] (= (well-formed v) true))))
  (intros v x c hf hi hv)
  (exact (well-formed-comp-upd v x comp-demand-row comp-demand-row-id comp-demand-row-pending hv))
  (exact (validate-jobs-preserves (fn [v :- World] (= (well-formed v) true)) (validate-fuel w)
            restore invalidate
            (Validating.mk w (List.cons ValidateJob (ValidateJob.visit d) (List.nil ValidateJob)) (List.nil Nat)) h)))
