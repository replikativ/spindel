(ns ^:ansatz/lean spindel.inv.validation
  "I14 preservation while validating idle computations debtor first."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.step :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.i14 :refer :all]
            [spindel.validation :refer :all]))

;; Carry every watch through the edit. A temporary watch on d gives an
;; awake witness in the resulting world as well.
(a/defn keeps-watches [q :- (List Nat), w :- World, z :- World] Prop
  (forall [ws :- (List Nat)]
    (=> (= (i14-validity-raw q ws true w) true) (= (i14-validity-raw q ws true z) true))))

(a/theorem keeps-watches-awake [q :- (List Nat), ws :- (List Nat), w :- World, z :- World, d :- Nat]
  (=> (keeps-watches q w z) (= (i14-validity-raw q ws true w) true)
      (= (awake (:comps w) d) true) (= (awake (:comps z) d) true))
  (intros keep h ha)
  (have hz := (keep (List.cons Nat d ws) (i14-validity-raw-watch q ws true w d ha h)))
  (have p := (i14-validity-raw-keys-ok-parts q (List.cons Nat d ws) true _ _ _
              (i14-validity-raw-rest-of q (List.cons Nat d ws) true z hz)))
  (have hw := (And.left (And.right (And.right p))))
  (simp only [tbl-all Bool.and_eq_true] at hw)
  (exact (And.left hw)))

(a/defn entry-awake [w :- World, v :- Valid] Bool (awake (:comps w) (:debtor v)))

(a/theorem keeps-watches-entries [q :- (List Nat), ws :- (List Nat), w :- World, z :- World, vs :- (List Valid)]
  (=> (keeps-watches q w z) (= (i14-validity-raw q ws true w) true)
      (= (tbl-all (entry-awake w) vs) true) (= (tbl-all (entry-awake z) vs) true))
  (intros keep h hv)
  (exact (tbl-all-mono Valid (entry-awake w) (entry-awake z)
           (fn [v :- Valid, ha :- (= (entry-awake w v) true)]
             (keeps-watches-awake q ws w z (:debtor v) keep h ha)) vs hv)))

(a/theorem react-add-keeps-watches [q :- (List Nat), w :- World, c :- Nat, v :- Valid]
  (=> (= (entry-awake w v) true) (keeps-watches q w (react-add w c v)))
  (intros ha ws h)
  (cases hk (react-ok w c v))
  (simp only [react-add hk]) (exact h)
  (have hn (= (i14-idle-dep-queued q (:comps w) (valid-edge w c v)) true))
  (simp only [entry-awake] at ha)
  (simp only [i14-idle-dep-queued valid-edge ha Bool.or_true])
  (simp only [react-add hk])
  (exact (i14-validity-raw-raise-for q ws _ c (:debtor v)
            (i14-validity-raw-insert-edge-checked q ws true w (valid-edge w c v) h hn))))

(a/theorem react-edges-awake-preserves [q :- (List Nat), ws :- (List Nat), vs :- (List Valid)]
  (forall [w :- World, c :- Nat]
    (=> (= (tbl-all (entry-awake w) vs) true) (= (i14-validity-raw q ws true w) true)
        (= (i14-validity-raw q ws true (react-edges w c vs)) true)))
  (induction vs)
  (case [nil] (intros w c hv h) (simp only [react-edges]) (exact h))
  (case [cons v t ih]
    (intros w c hv h)
    (simp only [tbl-all Bool.and_eq_true] at hv)
    (have keep := (react-add-keeps-watches q w c v (And.left hv)))
    (simp only [react-edges])
    (exact (ih _ c (keeps-watches-entries q ws w _ t keep h (And.right hv)) (keep ws h)))))

(a/theorem validation-restores-i14 [q :- (List Nat), ws :- (List Nat)]
  (restore-preserves (fn [w :- World] (= (i14-validity-raw q ws true w) true)))
  (intros w x c hf hi ha h)
  (have hw := (i14-validity-raw-well-formed q ws true w h))
  (have vs (= (tbl-all (entry-awake w) (:validity c)) true))
  (apply (tbl-all-mono Valid _ (entry-awake w) _ (:validity c) ha))
  (intros v hv)
  (cases hd (comp-find w (:debtor v)))
  (case [none] (exact (awake-none w (:debtor v) hd)))
  (case [some r]
    (simp only [hd] at hv)
    (cases hr (:idle r))
    (case [false] (exact (awake-same w (:debtor v) r hw hd hr)))
    (case [true] (simp only [hr Bool.not_true] at hv) (cases hv)))
  (have keep (keeps-watches q w (comp-upd w (:id c) comp-react-row)))
  (intros qs hq)
  (exact (i14-validity-raw-comp-wake q qs true w (:id c) comp-react-row
           comp-react-row-id comp-react-row-pending comp-react-row-dom14 hq))
  (exact (react-edges-awake-preserves q ws (:validity c) _ (:id c)
           (keeps-watches-entries q ws w _ (:validity c) keep h vs) (keep ws h))))

(a/theorem validation-result-i14 [q :- (List Nat), ws :- (List Nat), w :- World, d :- Nat]
  (=> (= (i14-validity-raw q ws true w) true)
      (= (i14-validity-raw q ws true (:world (validation-result w d))) true))
  (intro h)
  (have inv (invalidate-preserves (fn [z :- World] (= (i14-validity-raw q ws true z) true))))
  (intros z x c hf hi hz)
  (exact (i14-validity-raw-comp-wake q ws true z x comp-demand-row comp-demand-row-id comp-demand-row-pending comp-demand-row-dom14 hz))
  (exact (validate-jobs-preserves (fn [z :- World] (= (i14-validity-raw q ws true z) true))
           (validate-fuel w) (validation-restores-i14 q ws) inv
           (Validating.mk w (List.cons ValidateJob (ValidateJob.visit d) (List.nil ValidateJob)) (List.nil Nat)) h)))
