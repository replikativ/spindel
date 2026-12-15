(ns ^:ansatz/lean spindel.proof.engine
  "The theorems about spindel.engine, whose definitions stay in spindel.engine
  (which loads no proof)."
  (:require [ansatz.core :as a]
            [spindel.engine :refer :all]
            [spindel.cleanup :refer :all]
            [spindel.proof.cleanup :refer :all]
            [spindel.state :refer :all]
            [spindel.proof.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.proof.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.proof.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.proof.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.proof.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.proof.rule :refer :all]))

;; Reading map
;;
;; A step of the world is
;;
;;   world-step w it                = then-rule-r (raw w it)
;;   raw w it                       = then-cancel-losers w (host-guarded-transition w it)
;;   host-guarded-transition w it   = refuse when (host-item-refused w it), else (transition w it)
;;
;;   transition          the table: one branch per Item constructor, each `tN-<verb>` behind its
;;                       guard (`<item>-refused`, `require-root-open`)
;;   then-cancel-losers  after an accepted transition the `any` losers are cancelled
;;   then-rule-r         Rule R (rule.clj): rounds of normalize-then-filter until no row is
;;                       orphaned; normalize loops until `normalized`
;;
;; Names
;;   well-formed            the base invariant (edits.clj); `well-formed-<x>` says edit or
;;                          transition x keeps it
;;   <part>-<x>             the same for a part of the top invariant (i10-task-<x>, i8-closed-<x>);
;;                          these lemmas are in inv/ and are built by pres/
;;   tN-<verb>              transition N of the spec (§8); `t-<verb>` is a transition without a number
;;   <item>-refused         the guard that refuses the item
;;   world-released         the world's `released` flag
;;   <x>-in-run, <x>-top    x called from a run, or by the host at top level
;;   <x>-total              the statement for every item, accepted or refused
;;
;; Part A fresh rows. B row constructors, validation. C T4, T5, T3. D T11 dispatch.
;; E settle, T12. F T6, T22, T8. G the step: the table and the pipeline above.
;; The re-entry rule of §2 (an edge's cont is a k only if its run holds no finalizer entry and no
;; resource) is `reentrant-cont-needs-no-finalizer`, next to `await-cont` in part F; T7's half is
;; next to `track-cont` in step.clj.
;; README.md has the full legend ("Names") and the old names ("Old kernel names").

;; ===========================================================================
;; Part A. Inserting fresh rows: monotone edges-ref-ok, well-formed per table
;; ===========================================================================

(a/theorem cred-ok-mono [cs :- (List CompRow), cs2 :- (List CompRow), as :- (List ActRow), as2 :- (List ActRow),
                         e :- EdgeRow,
                         hc :- (forall [y :- Nat] (=> (= (tbl-has comp-id y cs) true) (= (tbl-has comp-id y cs2) true))),
                         ha :- (forall [y :- Nat] (=> (= (tbl-has act-id y as) true) (= (tbl-has act-id y as2) true)))]
  (=> (= (cred-ok cs as e) true) (= (cred-ok cs2 as2 e) true))
  (intro h)
  (cases hk (Nat.beq (:kind e) ek-dep))
  (case [true] (simp only [cred-ok hk] at h) (simp only [cred-ok hk]) (exact (hc _ h)))
  (case [false]
    (cases hh (host-cred e))
    (case [true] (simp [cred-ok hk hh]))
    (case [false] (simp only [cred-ok hk hh] at h) (simp only [cred-ok hk hh]) (exact (ha _ h)))))

(a/theorem deb-ok-mono [cs :- (List CompRow), cs2 :- (List CompRow), ts :- (List TaskRow), ts2 :- (List TaskRow),
                        xs :- (List SourceRow), xs2 :- (List SourceRow), rs :- (List ResRow), rs2 :- (List ResRow),
                        e :- EdgeRow,
                        hc :- (forall [y :- Nat] (=> (= (tbl-has comp-id y cs) true) (= (tbl-has comp-id y cs2) true))),
                        ht :- (forall [y :- Nat] (=> (= (tbl-has task-id y ts) true) (= (tbl-has task-id y ts2) true))),
                        hx :- (forall [y :- Nat] (=> (= (tbl-has source-id y xs) true) (= (tbl-has source-id y xs2) true))),
                        hr :- (forall [y :- Nat] (=> (= (tbl-has resource-id y rs) true) (= (tbl-has resource-id y rs2) true)))]
  (=> (= (deb-ok cs ts xs rs e) true) (= (deb-ok cs2 ts2 xs2 rs2 e) true))
  (intro h)
  (simp only [deb-ok Bool.or_eq_true Bool.and_eq_true] at h)
  (simp only [deb-ok Bool.or_eq_true Bool.and_eq_true])
  (cases h)
  (rename_i h1) (exact (Or.inl (hc _ h1)))
  (rename_i h1) (cases h1)
  (rename_i h2) (exact (Or.inr (Or.inl (ht _ h2))))
  (rename_i h2) (cases h2)
  (rename_i h3) (exact (Or.inr (Or.inr (Or.inl (hx _ h3)))))
  (rename_i h3) (exact (Or.inr (Or.inr (Or.inr (And.intro (And.left h3) (hr _ (And.right h3))))))))

(a/theorem has-ins-mono [A :- Type, idf :- (=> A Nat), r :- A, xs :- (List A)]
  (forall [y :- Nat] (=> (= (tbl-has idf y xs) true) (= (tbl-has idf y (tbl-ins r xs)) true)))
  (intros y h) (simp [tbl-has-ins h]))

(a/theorem has-same [A :- Type, idf :- (=> A Nat), xs :- (List A)]
  (forall [y :- Nat] (=> (= (tbl-has idf y xs) true) (= (tbl-has idf y xs) true)))
  (intros y h) (exact h))

(a/theorem comp-ins-edges-ref-ok [w :- World, r :- CompRow]
  (=> (= (edges-ref-ok w) true) (= (edges-ref-ok (comp-ins w r)) true))
  (intro h)
  (have hpq (forall [e :- EdgeRow]
              (=> (= (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w) e) true)
                  (= (edge-ok (tbl-ins r (:comps w)) (:tasks w) (:sources w) (:acts w) (:res w) e) true))))
  (intros e he)
  (simp only [edge-ok Bool.and_eq_true] at he)
  (simp only [edge-ok Bool.and_eq_true])
  (exact (And.intro
           (cred-ok-mono (:comps w) (tbl-ins r (:comps w)) (:acts w) (:acts w) e
             (has-ins-mono CompRow comp-id r (:comps w)) (has-same ActRow act-id (:acts w)) (And.left he))
           (deb-ok-mono (:comps w) (tbl-ins r (:comps w)) (:tasks w) (:tasks w) (:sources w) (:sources w)
             (:res w) (:res w) e (has-ins-mono CompRow comp-id r (:comps w)) (has-same TaskRow task-id (:tasks w))
             (has-same SourceRow source-id (:sources w)) (has-same ResRow resource-id (:res w)) (And.right he))))
  (simp only [edges-ref-ok comp-ins set-comps edges-ref-ok-in])
  (exact (tbl-all-mono EdgeRow (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w))
           (edge-ok (tbl-ins r (:comps w)) (:tasks w) (:sources w) (:acts w) (:res w)) hpq (:edges w) h)))

(a/theorem task-ins-edges-ref-ok [w :- World, r :- TaskRow]
  (=> (= (edges-ref-ok w) true) (= (edges-ref-ok (task-ins w r)) true))
  (intro h)
  (have hpq (forall [e :- EdgeRow]
              (=> (= (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w) e) true)
                  (= (edge-ok (:comps w) (tbl-ins r (:tasks w)) (:sources w) (:acts w) (:res w) e) true))))
  (intros e he)
  (simp only [edge-ok Bool.and_eq_true] at he)
  (simp only [edge-ok Bool.and_eq_true])
  (exact (And.intro (And.left he)
           (deb-ok-mono (:comps w) (:comps w) (:tasks w) (tbl-ins r (:tasks w)) (:sources w) (:sources w)
             (:res w) (:res w) e (has-same CompRow comp-id (:comps w)) (has-ins-mono TaskRow task-id r (:tasks w))
             (has-same SourceRow source-id (:sources w)) (has-same ResRow resource-id (:res w)) (And.right he))))
  (simp only [edges-ref-ok task-ins set-tasks edges-ref-ok-in])
  (exact (tbl-all-mono EdgeRow (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w))
           (edge-ok (:comps w) (tbl-ins r (:tasks w)) (:sources w) (:acts w) (:res w)) hpq (:edges w) h)))

(a/theorem act-ins-edges-ref-ok [w :- World, r :- ActRow]
  (=> (= (edges-ref-ok w) true) (= (edges-ref-ok (act-ins w r)) true))
  (intro h)
  (have hpq (forall [e :- EdgeRow]
              (=> (= (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w) e) true)
                  (= (edge-ok (:comps w) (:tasks w) (:sources w) (tbl-ins r (:acts w)) (:res w) e) true))))
  (intros e he)
  (simp only [edge-ok Bool.and_eq_true] at he)
  (simp only [edge-ok Bool.and_eq_true])
  (exact (And.intro
           (cred-ok-mono (:comps w) (:comps w) (:acts w) (tbl-ins r (:acts w)) e
             (has-same CompRow comp-id (:comps w)) (has-ins-mono ActRow act-id r (:acts w)) (And.left he))
           (And.right he)))
  (simp only [edges-ref-ok act-ins set-acts edges-ref-ok-in])
  (exact (tbl-all-mono EdgeRow (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w))
           (edge-ok (:comps w) (:tasks w) (:sources w) (tbl-ins r (:acts w)) (:res w)) hpq (:edges w) h)))

(defmacro ^:private definv-ins
  "inv-<p>-ins-fresh: inserting a row whose id is next-id, then bumping, keeps well-formed.
  `pe` proves pending-exact of the insert from pending-exact w, `er` edges-ref-ok."
  [prefix row pe er]
  (let [ins (symbol (str prefix "-ins")) idf (symbol (str prefix "-id"))]
    `(a/theorem ~(symbol (str "well-formed-" prefix "-ins-fresh")) [~'w :- ~'World, ~'r :- ~row]
       (~'=> (~'= (~idf ~'r) (:next-id ~'w)) (~'= (~'well-formed ~'w) true)
             (~'= (~'well-formed (~'bump (~ins ~'w ~'r))) true))
       (~'intros ~'hr ~'h)
       (~'have ~'hs (~'And (~'= (~'pending-exact ~'w) true) (~'And (~'= (~'edges-ref-ok ~'w) true) (~'= (~'ids-ok ~'w) true))))
       (~'exact (~'well-formed-parts ~'w ~'h))
       (~'exact (~'well-formed-intro (~'bump (~ins ~'w ~'r))
                  (~'Eq.trans (~'pending-exact-bump (~ins ~'w ~'r)) ~pe)
                  (~'Eq.trans (~'edges-ref-ok-bump (~ins ~'w ~'r)) ~er)
                  (~(symbol (str prefix "-ins-fresh-ids-ok")) ~'w ~'r ~'hr (~'And.right (~'And.right ~'hs))))))))

(definv-ins scope ScopeRow (Eq.trans (pending-exact-scope-ins w r) (And.left hs))
  (Eq.trans (edges-ref-ok-scope-ins w r) (And.left (And.right hs))))
(definv-ins run RunRow (Eq.trans (pending-exact-run-ins w r) (And.left hs))
  (Eq.trans (edges-ref-ok-run-ins w r) (And.left (And.right hs))))
(definv-ins task TaskRow (Eq.trans (pending-exact-task-ins w r) (And.left hs))
  (task-ins-edges-ref-ok w r (And.left (And.right hs))))
(definv-ins act ActRow (Eq.trans (pending-exact-act-ins w r) (And.left hs))
  (act-ins-edges-ref-ok w r (And.left (And.right hs))))

;; a computation arrives with its exact pending: the count of marked edges naming it (0 for a
;; fresh id in any world built by the transitions; computed so the lemma needs no I2 fact)
(a/theorem well-formed-comp-ins-fresh [w :- World, r :- CompRow]
  (=> (= (comp-id r) (:next-id w)) (= (:pending r) (marked-in (:id r) (:edges w)))
      (= (well-formed w) true) (= (well-formed (bump (comp-ins w r))) true))
  (intros hr hp h)
  (have hs (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (exact (well-formed-parts w h))
  (exact (well-formed-intro (bump (comp-ins w r))
           (Eq.trans (pending-exact-bump (comp-ins w r)) (pending-exact-comp-ins w r hp (And.left hs)))
           (Eq.trans (edges-ref-ok-bump (comp-ins w r)) (comp-ins-edges-ref-ok w r (And.left (And.right hs))))
           (comp-ins-fresh-ids-ok w r hr (And.right (And.right hs))))))

(a/theorem well-formed-insert-edge-checked [w :- World, e :- EdgeRow]
  (=> (= (well-formed w) true) (= (well-formed (insert-edge-checked w e)) true))
  (intro h)
  (cases hk (edge-ok-in w e))
  (simp only [insert-edge-checked hk]) (exact h)
  (simp only [insert-edge-checked hk]) (exact (well-formed-insert-edge-fresh w e hk h)))

(a/theorem well-formed-add-run-scope [w :- World, of :- Nat, epoch :- Nat, parent :- Nat, ei :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (add-run-scope w of epoch parent ei)) true))
  (intro h)
  (simp only [add-run-scope])
  (have h1 (= (well-formed (bump (run-ins w (new-run-row (:next-id w) of epoch (+ (:next-id w) 1) ei)))) true))
  (exact (well-formed-run-ins-fresh w (new-run-row (:next-id w) of epoch (+ (:next-id w) 1) ei) (rfl) h))
  (have he (= (scope-id (new-scope-row (+ (:next-id w) 1) parent))
              (:next-id (bump (run-ins w (new-run-row (:next-id w) of epoch (+ (:next-id w) 1) ei))))))
  (rfl)
  (exact (well-formed-scope-ins-fresh (bump (run-ins w (new-run-row (:next-id w) of epoch (+ (:next-id w) 1) ei)))
           (new-scope-row (+ (:next-id w) 1) parent) he h1)))
(a/theorem comp-set-rank-id [n :- Nat, c :- CompRow] (= (comp-id (comp-set-rank n c)) (comp-id c)) (rfl))
(a/theorem comp-set-rank-pending [n :- Nat, c :- CompRow] (= (:pending (comp-set-rank n c)) (:pending c)) (rfl))

(a/theorem well-formed-raise-loop [fuel :- (List Nat)]
  (forall [d :- Nat, w :- World, todo :- (List RJ)]
    (=> (= (well-formed w) true) (= (well-formed (:world (raise-loop fuel d w todo))) true)))
  (induction fuel)
  (case [nil] (intros d w todo h) (cases todo) (all_goals (simp only [raise-loop])) (all_goals (exact h)))
  (case [cons u f ih]
    (intros d w todo h)
    (cases todo)
    (case [nil] (simp only [raise-loop]) (exact h))
    (case [cons j t]
      (cases hd (Nat.beq (:node j) d))
      (case [true] (simp only [raise-loop hd]) (exact h))
      (case [false]
        (cases hn (Nat.ble (:need j) (comp-rank w (:node j))))
        (case [true] (simp only [raise-loop hd hn]) (exact (ih d w t h)))
        (case [false]
          (simp only [raise-loop hd hn])
          (exact (ih d _ _ (well-formed-comp-upd w (:node j) (comp-set-rank (:need j)) (comp-set-rank-id (:need j))
                              (comp-set-rank-pending (:need j)) h))))))))

(a/theorem well-formed-raise-for [w :- World, c :- Nat, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (raise-for w c d)) true))
  (intro h)
  (cases hd (comp-has w d))
  (simp only [raise-for raise-run hd]) (exact h)
  (simp only [raise-for raise-run hd]) (exact (well-formed-raise-loop (raise-fuel w) d w _ h)))
(a/theorem restored-edge-site [w :- World, e :- EdgeRow]
  (=> (= (:has-seen e) true)
      (= (:at (valid-edge w (:creditor e) (edge-valid w e))) (:at e)))
  (intro h)
  (simp only [edge-valid h valid-edge]))
(a/theorem comp-demand-row-id [c :- CompRow] (= (comp-id (comp-demand-row c)) (comp-id c)) (rfl))
(a/theorem comp-demand-row-pending [c :- CompRow] (= (:pending (comp-demand-row c)) (:pending c)) (rfl))

(a/theorem validation-result-worklist [w :- World, d :- Nat]
  (= (validation-result w d)
     (validate-jobs (validate-fuel w)
       (Validating.mk w (List.cons ValidateJob (ValidateJob.visit d) (List.nil ValidateJob)) (List.nil Nat))))
  (rfl))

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

(a/theorem demand-preserves [p :- (=> World Prop), w :- World, d :- Nat]
  (=> (restore-preserves p) (invalidate-preserves p) (p w) (p (demand-reactive w d)))
  (intros restore invalidate h)
  (exact (validate-jobs-preserves p (validate-fuel w) restore invalidate
           (Validating.mk w (List.cons ValidateJob (ValidateJob.visit d) (List.nil ValidateJob)) (List.nil Nat)) h)))

(a/theorem comp-react-row-id [c :- CompRow] (= (comp-id (comp-react-row c)) (comp-id c)) (rfl))
(a/theorem comp-react-row-pending [c :- CompRow] (= (:pending (comp-react-row c)) (:pending c)) (rfl))

(a/theorem well-formed-react-add [w :- World, c :- Nat, v :- Valid]
  (=> (= (well-formed w) true) (= (well-formed (react-add w c v)) true))
  (intro h)
  (cases hk (react-ok w c v))
  (simp only [react-add hk]) (exact h)
  (simp only [react-add hk])
  (exact (well-formed-raise-for _ c (:debtor v) (well-formed-insert-edge-checked w _ h))))

(a/theorem well-formed-react-edges [vs :- (List Valid)]
  (forall [w :- World, c :- Nat] (=> (= (well-formed w) true) (= (well-formed (react-edges w c vs)) true)))
  (induction vs)
  (case' [cons h t ih])
  (case' [nil])
  (intros w c hw) (simp only [react-edges]) (exact hw)
  (intros w c hw) (simp only [react-edges]) (exact (ih _ c (well-formed-react-add w c h hw))))

(a/theorem well-formed-react-one [w :- World, c :- CompRow]
  (=> (= (well-formed w) true) (= (well-formed (react-one w c)) true))
  (intro h)
  (simp only [react-one])
  (exact (well-formed-react-edges (:validity c) _ (:id c)
           (well-formed-comp-upd w (:id c) comp-react-row comp-react-row-id comp-react-row-pending h))))

(a/theorem well-formed-react-loop [fuel :- (List Nat)]
  (forall [w :- World, q :- (List Nat)] (=> (= (well-formed w) true) (= (well-formed (react-loop fuel w q)) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w q hw) (simp only [react-loop]) (exact hw)
  (intros w q hw)
  (cases q)
  (simp only [react-loop]) (exact hw)
  (rename_i x t)
  (cases hc (comp-find w x)) (case' [some c]) (case' [none])
  (simp only [react-loop hc]) (exact (ih w t hw))
  (cases hi (:idle c))
  (simp only [react-loop hc hi]) (exact (ih w t hw))
  (simp only [react-loop hc hi]) (exact (ih _ _ (well-formed-react-one w c hw))))

(a/theorem well-formed-demand-reactive [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (demand-reactive w d)) true))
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

(a/theorem validation-result-well-formed [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (validation-result w d))) true))
  (exact (well-formed-demand-reactive w d)))

(a/theorem well-formed-spawn-rows [w :- World, owner :- Nat, inputs :- (List Nat), loc :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (spawn-rows w owner inputs loc)) true))
  (intro h)
  (simp only [spawn-rows])
  (exact (well-formed-add-run-scope _ (:next-id w) 0 (task-scope-parent w owner) 0
           (well-formed-task-ins-fresh w (new-task-row (:next-id w) owner (+ (:next-id w) 1) inputs loc) (rfl) h))))
(a/theorem comp-rebasis-id [b :- Created, c :- CompRow] (= (comp-id (comp-rebasis b c)) (comp-id c)) (rfl))
(a/theorem comp-rebasis-pending [b :- Created, c :- CompRow] (= (:pending (comp-rebasis b c)) (:pending c)) (rfl))
(a/theorem comp-reject-row-id [x :- Nat, c :- CompRow] (= (comp-id (comp-reject-row x c)) (comp-id c)) (rfl))
(a/theorem comp-reject-row-pending [x :- Nat, c :- CompRow] (= (:pending (comp-reject-row x c)) (:pending c)) (rfl))
(a/theorem well-formed-t-reject [w :- World, st :- Nat, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-reject w st x))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-reject ht refuse]) (exact h))
  (case [some r]
    (cases hc (comp-find w (:of r)))
    (case [none] (simp only [t-reject ht hc refuse]) (exact h))
    (case [some c]
      (cases hg (Bool.and (Bool.not (:idle c)) (reach-mem x (created-ids (:basis c)))))
      (case [false] (simp only [t-reject ht hc hg refuse]) (exact h))
      (case [true] (simp only [t-reject ht hc hg accept])
        (exact (well-formed-comp-upd w (:of r) _ (comp-reject-row-id x) (comp-reject-row-pending x) h))))))
(a/theorem t-reject-refuse [w :- World, st :- Nat, x :- Nat]
  (=> (= (:accepted (t-reject w st x)) false) (= (:world (t-reject w st x)) w))
  (intro ha)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-reject ht refuse]))
  (case [some r]
    (cases hc (comp-find w (:of r)))
    (case [none] (simp only [t-reject ht hc refuse]))
    (case [some c]
      (cases hg (Bool.and (Bool.not (:idle c)) (reach-mem x (created-ids (:basis c)))))
      (case [false] (simp only [t-reject ht hc hg refuse]))
      (case [true] (simp [t-reject ht hc hg accept] at ha)))))

(a/theorem well-formed-t4-spawn [w :- World, st :- Nat, body :- Nat, fresh :- Nat, inputs :- (List Nat), flag :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (:world (t4-spawn w st body fresh inputs flag))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t4-spawn ht refuse]) (exact h)
  (cases hp (respawn-target w r fresh))
  (case [none]
    (cases hf (Nat.beq fresh (:next-id w)))
    (case [false] (simp only [t4-spawn ht hp hf refuse]) (exact h))
    (case [true]
      (simp only [t4-spawn ht hp hf accept])
      (exact (well-formed-run-upd _ (:id r) run-tick run-tick-run-id
               (well-formed-record-basis _ r fresh (well-formed-spawn-rows w (spawn-owner w r) inputs (spawn-loc w (spawn-owner w r) flag) h))))))
  (case [some t]
    (cases he (nat-list-eq inputs (:inputs t)))
    (case [false] (simp only [t4-spawn ht hp he refuse]) (exact h))
    (case [true]
      (simp only [t4-spawn ht hp he accept respawn-raw])
      (exact (well-formed-run-upd _ (:id r) run-tick run-tick-run-id
               (well-formed-comp-upd w (:of r) _ (comp-rebasis-id _) (comp-rebasis-pending _) h))))))

(a/theorem t4-spawn-refuse [w :- World, st :- Nat, body :- Nat, fresh :- Nat, inputs :- (List Nat), flag :- Bool]
  (=> (= (:accepted (t4-spawn w st body fresh inputs flag)) false) (= (:world (t4-spawn w st body fresh inputs flag)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t4-spawn ht refuse])
  (cases hp (respawn-target w r fresh))
  (case [none]
    (cases hf (Nat.beq fresh (:next-id w)))
    (case [false] (simp only [t4-spawn ht hp hf refuse]))
    (case [true] (simp [t4-spawn ht hp hf accept] at ha)))
  (case [some t]
    (cases he (nat-list-eq inputs (:inputs t)))
    (case [false] (simp only [t4-spawn ht hp he refuse]))
    (case [true] (simp [t4-spawn ht hp he accept] at ha))))

(a/theorem well-formed-t4-spawn-top [w :- World, scope :- Nat, body :- Nat, fresh :- Nat, inputs :- (List Nat), flag :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (:world (t4-spawn-top w scope body fresh inputs flag))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (scope-open-at w scope)))
  (simp only [t4-spawn-top hg refuse]) (exact h)
  (simp only [t4-spawn-top hg accept]) (exact (well-formed-spawn-rows w scope inputs (spawn-loc w scope flag) h)))

(a/theorem t4-spawn-top-refuse [w :- World, scope :- Nat, body :- Nat, fresh :- Nat, inputs :- (List Nat), flag :- Bool]
  (=> (= (:accepted (t4-spawn-top w scope body fresh inputs flag)) false) (= (:world (t4-spawn-top w scope body fresh inputs flag)) w))
  (intro ha)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (scope-open-at w scope)))
  (simp only [t4-spawn-top hg refuse])
  (simp [t4-spawn-top hg accept] at ha))
(a/theorem comp-start-row-id [rid :- Nat, c :- CompRow] (= (comp-id (comp-start-row rid c)) (comp-id c)) (rfl))
(a/theorem comp-start-row-pending [rid :- Nat, c :- CompRow] (= (:pending (comp-start-row rid c)) (:pending c)) (rfl))

(a/theorem well-formed-start-raw [w :- World, c :- CompRow]
  (=> (= (well-formed w) true) (= (well-formed (start-raw w c)) true))
  (intro h)
  (simp only [start-raw])
  (exact (well-formed-comp-upd _ (:id c) (comp-start-row (:next-id w)) (comp-start-row-id (:next-id w))
           (comp-start-row-pending (:next-id w)) (well-formed-add-run-scope w (:id c) (start-epoch c) 0 0 h))))

(a/theorem well-formed-t5-start [w :- World, cid :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t5-start w cid fresh))) true))
  (intro h)
  (cases hc (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [t5-start hc refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (startable w c)))
  (simp only [t5-start hc hg refuse]) (exact h)
  (simp only [t5-start hc hg accept]) (exact (well-formed-start-raw w c h)))

(a/theorem t5-start-refuse [w :- World, cid :- Nat, fresh :- Nat]
  (=> (= (:accepted (t5-start w cid fresh)) false) (= (:world (t5-start w cid fresh)) w))
  (intro ha)
  (cases hc (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [t5-start hc refuse])
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (startable w c)))
  (simp only [t5-start hc hg refuse])
  (simp [t5-start hc hg accept] at ha))
(a/theorem comp-adopt-row-id [c :- CompRow] (= (comp-id (comp-adopt-row c)) (comp-id c)) (rfl))
(a/theorem comp-adopt-row-pending [c :- CompRow] (= (:pending (comp-adopt-row c)) (:pending c)) (rfl))
(a/theorem comp-replace-row-id [i :- (List Nat), b :- Nat, c :- CompRow] (= (comp-id (comp-replace-row i b c)) (comp-id c)) (rfl))
(a/theorem comp-replace-row-pending [i :- (List Nat), b :- Nat, c :- CompRow] (= (:pending (comp-replace-row i b c)) (:pending c)) (rfl))

(a/theorem well-formed-mark-from [w :- World, c :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (mark-from w c)) true))
  (intro h) (exact (well-formed-nat-fold mark-edge well-formed-mark-edge _ w h)))

(a/theorem well-formed-t27-invalidate [w :- World, cid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (t27-invalidate w cid)) true))
  (intro h) (simp only [t27-invalidate])
  (exact (well-formed-comp-upd w cid (comp-invalidate-row (:next-id w)) (comp-invalidate-row-comp-id (:next-id w)) (comp-invalidate-row-pending (:next-id w)) h)))
(a/theorem well-formed-t27-restart [w :- World, cid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (t27-restart w cid)) true))
  (intro h) (simp only [t27-restart])
  (exact (well-formed-mark-from _ cid
           (well-formed-comp-upd _ cid comp-set-restart comp-set-restart-comp-id comp-set-restart-pending
             (well-formed-comp-upd w cid comp-inc-epoch comp-inc-epoch-comp-id comp-inc-epoch-pending h)))))
(a/theorem well-formed-t27-rerun-raw [w :- World, cid :- Nat, c :- CompRow]
  (=> (= (well-formed w) true) (= (well-formed (t27-rerun-raw w cid c)) true))
  (intro h)
  (cases hi (:idle c))
  (case [true] (simp only [t27-rerun-raw hi]) (exact (well-formed-t27-invalidate w cid h)))
  (case [false] (simp only [t27-rerun-raw hi]) (exact (well-formed-t27-restart w cid h))))
(a/theorem well-formed-t27-rerun [w :- World, cid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t27-rerun w cid))) true))
  (intro h)
  (cases hc (comp-find w cid))
  (case [none] (simp only [t27-rerun hc refuse]) (exact h))
  (case [some c] (simp only [t27-rerun hc accept]) (exact (well-formed-t27-rerun-raw w cid c h))))
(a/theorem t27-rerun-refuse [w :- World, cid :- Nat]
  (=> (= (:accepted (t27-rerun w cid)) false) (= (:world (t27-rerun w cid)) w))
  (intro ha)
  (cases hc (comp-find w cid))
  (case [none] (simp only [t27-rerun hc refuse]))
  (case [some c] (simp [t27-rerun hc accept] at ha)))

(a/theorem well-formed-create-comp-raw [w :- World, c :- Nat, owner :- Nat, inputs :- (List Nat), body :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (create-comp-raw w c owner inputs body)) true))
  (intro h)
  (cases hc (comp-find w c)) (case' [some row]) (case' [none])
  (simp only [create-comp-raw hc])
  (exact (well-formed-comp-ins-fresh w (new-comp-row w (:next-id w) owner inputs body) (rfl) (rfl) h))
  (cases hi (nat-list-eq (:inputs row) inputs))
  (simp only [create-comp-raw hc hi])
  (exact (well-formed-mark-from _ c (well-formed-comp-upd w c (comp-replace-row inputs body) (comp-replace-row-id inputs body)
                              (comp-replace-row-pending inputs body) h)))
  (simp only [create-comp-raw hc hi])
  (exact (well-formed-comp-upd w c comp-adopt-row comp-adopt-row-id comp-adopt-row-pending h)))

(a/theorem well-formed-t3-create [w :- World, st :- Nat, c :- Nat, inputs :- (List Nat), body :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t3-create w st c inputs body))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t3-create ht refuse]) (exact h)
  (cases hg (create-ok w c))
  (simp only [t3-create ht hg refuse]) (exact h)
  (simp only [t3-create ht hg accept])
  (exact (well-formed-run-upd _ (:id r) run-tick run-tick-run-id
           (well-formed-comp-upd _ (:of r) _ (comp-rebasis-id _) (comp-rebasis-pending _)
             (well-formed-create-comp-raw w c (source-owner w r) inputs body h)))))

(a/theorem t3-create-refuse [w :- World, st :- Nat, c :- Nat, inputs :- (List Nat), body :- Nat]
  (=> (= (:accepted (t3-create w st c inputs body)) false) (= (:world (t3-create w st c inputs body)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t3-create ht refuse])
  (cases hg (create-ok w c))
  (simp only [t3-create ht hg refuse])
  (simp [t3-create ht hg accept] at ha))

(a/theorem well-formed-t3-create-top [w :- World, scope :- Nat, c :- Nat, inputs :- (List Nat), body :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t3-create-top w scope c inputs body))) true))
  (intro h)
  (cases hg (Bool.and (create-ok w c) (scope-open-at w scope)))
  (simp only [t3-create-top hg refuse]) (exact h)
  (simp only [t3-create-top hg accept]) (exact (well-formed-create-comp-raw w c scope inputs body h)))

(a/theorem t3-create-top-refuse [w :- World, scope :- Nat, c :- Nat, inputs :- (List Nat), body :- Nat]
  (=> (= (:accepted (t3-create-top w scope c inputs body)) false) (= (:world (t3-create-top w scope c inputs body)) w))
  (intro ha)
  (cases hg (Bool.and (create-ok w c) (scope-open-at w scope)))
  (simp only [t3-create-top hg refuse])
  (simp [t3-create-top hg accept] at ha))

(a/theorem blocked-sound [w :- World, x :- Nat]
  (=> (= (reach-mem x (blocked-set w)) true) (Derive (blocked-base w) (blocked-deps w) (blocked-leaf w) x))
  (intro h)
  (simp only [blocked-set blocked-res derive-run-l-eq] at h)
  (exact (derive-run-sound _ _ _ _ _ x h)))

(a/theorem blocked-complete [w :- World, x :- Nat]
  (=> (forall [a :- Nat] (=> (= (reach-mem a (blocked-nodes w)) true)
        (forall [b :- Nat] (=> (= (reach-mem b (blocked-deps w a)) true) (= (blocked-leaf w b) false) (= (reach-mem b (blocked-nodes w)) true)))))
      (= (blocked-converged w) true)
      (Derive (blocked-base w) (blocked-deps w) (blocked-leaf w) x)
      (= (reach-mem x (blocked-nodes w)) true)
      (= (reach-mem x (blocked-set w)) true))
  (intros hcl hc hd hx)
  (simp only [blocked-converged blocked-res derive-run-l-eq] at hc)
  (simp only [blocked-set blocked-res derive-run-l-eq])
  (exact (derive-run-complete _ _ _ _ _ x hcl hc hd hx)))
(a/theorem entry-is-earliest [w :- World, c :- Nat, e :- EdgeRow]
  (=> (= (entry-edge w c) (Option.some EdgeRow e))
      (= (earliest (Option.none EdgeRow) (tbl-filter (fired-dep-of c) (:edges w))) (Option.some EdgeRow e)))
  (intro h)
  (cases hf (restart-forced w c))
  (case [false] (simp only [entry-edge hf] at h) (exact h))
  (case [true] (simp [entry-edge hf] at h)))
(a/theorem comp-cut-row-id [restart :- Bool, reads :- (List PrefixRead), h :- Bool, k :- Nat, bs :- (List AdoptBase), c :- CompRow] (= (comp-id (comp-cut-row restart reads h k bs c)) (comp-id c)) (rfl))
(a/theorem comp-cut-row-pending [restart :- Bool, reads :- (List PrefixRead), h :- Bool, k :- Nat, bs :- (List AdoptBase), c :- CompRow] (= (:pending (comp-cut-row restart reads h k bs c)) (:pending c)) (rfl))
(a/theorem comp-set-run-id [rid :- Nat, c :- CompRow] (= (comp-id (comp-set-run rid c)) (comp-id c)) (rfl))
(a/theorem comp-set-run-pending [rid :- Nat, c :- CompRow] (= (:pending (comp-set-run rid c)) (:pending c)) (rfl))

(a/theorem dispatchable-ready [w :- World, c :- CompRow, fresh :- Nat]
  (=> (= (dispatchable w c fresh) true)
      (= (Bool.and (Bool.not (:idle c)) (Bool.and (needs-run w c) (eligible w c))) true))
  (intro h)
  (simp only [dispatchable Bool.and_eq_true] at h)
  (simp only [Bool.and_eq_true])
  (exact (And.right (And.right h))))

(a/theorem well-formed-cancel-predecessor [w :- World, c :- CompRow]
  (=> (= (well-formed w) true) (= (well-formed (cancel-predecessor w c)) true))
  (intro h) (exact (well-formed-run-cascade w _ h)))

(a/theorem well-formed-cancel-pred [w :- World, c :- CompRow]
  (=> (= (well-formed w) true) (= (well-formed (cancel-pred w c)) true))
  (intro h) (exact (well-formed-run-cascade _ _ (well-formed-drop-edges _ _ (well-formed-cancel-predecessor w c h)))))

(a/theorem well-formed-cut-suffix [w :- World, c :- Nat, has :- Bool, cut :- Nat, cid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (cut-suffix w c has cut cid)) true))
  (intro h)
  (simp only [cut-suffix])
  (exact (well-formed-comp-upd _ c _ (comp-cut-row-id _ _ has cut _) (comp-cut-row-pending _ _ has cut _)
           (well-formed-drop-edges w (keep-prefix c has cut cid (expired-reads w c)) h))))

(a/theorem well-formed-consume-entry [w :- World, e :- EdgeRow]
  (=> (= (well-formed w) true) (= (well-formed (consume-entry w e)) true))
  (intro h)
  (cases hf (deb-final w (:debtor e)))
  (cases hr (body-entry w e))
  (simp only [consume-entry hr hf])
  (exact (well-formed-edge-upd w (:id e) (edge-rearm (deb-value w (:debtor e)) (deb-version w (:debtor e)))
           (edge-rearm-edge-id _ _) (edge-rearm-kind _ _) (edge-rearm-creditor _ _)
           (edge-rearm-debtor _ _) (edge-rearm-marked _ _) h))
  (simp only [consume-entry hr hf]) (exact (well-formed-edge-set-phase w (:id e) ph-armed h))
  (simp only [consume-entry hf]) (exact (well-formed-remove-edge w (:id e) h)))

(a/theorem well-formed-new-run-of [w :- World, c :- CompRow, ei :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (new-run-of w c ei)) true))
  (intro h)
  (simp only [new-run-of])
  (exact (well-formed-comp-upd _ (:id c) (comp-set-run (:next-id w)) (comp-set-run-id (:next-id w))
           (comp-set-run-pending (:next-id w)) (well-formed-add-run-scope w (:id c) (:epoch c) 0 ei h))))

(a/theorem well-formed-dispatch-selected [w :- World, c :- CompRow]
  (=> (= (well-formed w) true) (= (well-formed (dispatch-selected w c)) true))
  (intro h)
  (cases he (entry-edge w (:id c))) (case' [some e]) (case' [none])
  (simp only [dispatch-selected he])
  (exact (well-formed-new-run-of _ c 0 (well-formed-cut-suffix _ (:id c) false 0 0 h)))
  (simp only [dispatch-selected he])
  (exact (well-formed-new-run-of _ c _ (well-formed-consume-entry _ e (well-formed-cut-suffix _ (:id c) true (:at e) (:id e) h)))))

(a/theorem well-formed-dispatch-raw [w :- World, c :- CompRow]
  (=> (= (well-formed w) true) (= (well-formed (dispatch-raw w c)) true))
  (intro h)
  (have hp := (well-formed-cancel-pred w c h))
  (cases hr (comp-find (cancel-pred w c) (:id c)))
  (case [none] (simp only [dispatch-raw hr]) (exact hp))
  (case [some current] (simp only [dispatch-raw hr]) (exact (well-formed-dispatch-selected _ current hp))))

(a/theorem well-formed-t11-dispatch [w :- World, cid :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t11-dispatch w cid fresh))) true))
  (intro h)
  (cases hc (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [t11-dispatch hc refuse]) (exact h)
  (cases hg (dispatchable w c fresh))
  (simp only [t11-dispatch hc hg refuse]) (exact h)
  (simp only [t11-dispatch hc hg accept]) (exact (well-formed-dispatch-raw w c h)))

(a/theorem t11-dispatch-refuse [w :- World, cid :- Nat, fresh :- Nat]
  (=> (= (:accepted (t11-dispatch w cid fresh)) false) (= (:world (t11-dispatch w cid fresh)) w))
  (intro ha)
  (cases hc (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [t11-dispatch hc refuse])
  (cases hg (dispatchable w c fresh))
  (simp only [t11-dispatch hc hg refuse])
  (simp [t11-dispatch hc hg accept] at ha))

(a/theorem well-formed-settle-edge [changed :- Bool, ver :- Nat, w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (settle-edge changed ver w x)) true))
  (intro h)
  (cases hf (edge-find w x)) (case' [some e]) (case' [none])
  (simp only [settle-edge hf]) (exact h)
  (have h1 (= (well-formed (if (Nat.beq (:phase e) ph-armed)
                              (if (Bool.or (edge-behind ver e) (member-current w e)) (fire-dep w e) w)
                              w)) true))
  (cases hp (Nat.beq (:phase e) ph-armed))
  (simp only [hp]) (exact h)
  (cases hc (Bool.or (edge-behind ver e) (member-current w e)))
  (simp only [hp hc]) (exact h)
  (simp only [hp hc]) (exact (well-formed-fire-dep w e h))
  (simp only [settle-edge hf])
  (exact (well-formed-unmark-edge _ x h1)))

(a/theorem well-formed-settle-host [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (settle-host w d)) true))
  (intro h) (exact (well-formed-nat-fold (fire-edge (deb-result w d)) (well-formed-fire-edge (deb-result w d)) _ w h)))

(a/theorem well-formed-settle-one [w :- World, d :- Nat, changed :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (settle-one w d changed)) true))
  (intro h)
  (simp only [settle-one])
  (exact (well-formed-settle-host _ d (well-formed-nat-fold (settle-edge changed (deb-version w d))
                                (well-formed-settle-edge changed (deb-version w d)) _ w h))))

(a/theorem well-formed-settle-loop [fuel :- (List Nat)]
  (forall [w :- World, q :- (List Nat)] (=> (= (well-formed w) true) (= (well-formed (:world (settle-loop fuel w q))) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w q hw) (simp only [settle-loop]) (exact hw)
  (intros w q hw)
  (cases q)
  (simp only [settle-loop]) (exact hw)
  (rename_i d t)
  (simp only [settle-loop])
  (exact (ih _ _ (well-formed-settle-one w d false hw))))

(a/theorem well-formed-settle [w :- World, d :- Nat, changed :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (settle w d changed)) true))
  (intro h)
  (cases hr (ready-id w d))
  (simp only [settle hr]) (exact h)
  (simp only [settle hr settle-res])
  (exact (well-formed-settle-loop (settle-fuel w) _ _ (well-formed-settle-one w d changed h))))

(a/theorem well-formed-finalize-if-final [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (finalize-if-final w d)) true))
  (intro h)
  (cases hf (deb-final w d))
  (simp only [finalize-if-final hf]) (exact h)
  (simp only [finalize-if-final hf]) (exact (well-formed-t10-finalize-debtor w d h)))
(a/theorem run-complete-row-id [r :- RunRow] (= (run-id (run-complete-row r)) (run-id r)) (rfl))
(a/theorem comp-result-row-id [res :- RunResult, chg :- Bool, ep :- Nat, c :- CompRow] (= (comp-id (comp-result-row res chg ep c)) (comp-id c)) (rfl))
(a/theorem comp-result-row-pending [res :- RunResult, chg :- Bool, ep :- Nat, c :- CompRow] (= (:pending (comp-result-row res chg ep c)) (:pending c)) (rfl))
(a/theorem task-result-row-id [res :- RunResult, t :- TaskRow] (= (task-id (task-result-row res t)) (task-id t)) (rfl))

(a/theorem well-formed-complete-body [w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (:world (complete-body w r res chg))) true))
  (intro h)
  (cases hc (comp-find w (:of r)))
  (case [none]
    (cases hk (task-find w (:of r)))
    (case [none] (simp only [complete-body hc hk]) (exact h))
    (case [some k]
      (simp only [complete-body hc hk complete-task])
      (exact (well-formed-nat-fold (fire-edge res) (well-formed-fire-edge res) _ _
               (well-formed-cancel-res _ r (well-formed-task-upd w (:id k) (task-result-row res) (task-result-row-id res) h))))))
  (case [some c]
    (cases he (Nat.beq (:epoch r) (:epoch c)))
    (case [false] (simp only [complete-body hc he]) (exact h))
    (case [true]
      (simp only [complete-body hc he complete-comp])
      (exact (well-formed-settle _ (:id c) _ (well-formed-drop-edges _ (keep-completed-edge c)
               (well-formed-cancel-res _ r (well-formed-comp-upd w (:id c) (comp-result-row res chg (:epoch r))
                 (comp-result-row-id res chg (:epoch r)) (comp-result-row-pending res chg (:epoch r)) h))))))))

(a/theorem well-formed-retire-after [w :- World, rid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (retire-after w rid)) true))
  (intro h)
  (cases hr (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [retire-after hr]) (exact h)
  (cases ht (retirable r))
  (simp only [retire-after hr ht]) (exact (well-formed-cleanup-set w rid _ h))
  (simp only [retire-after hr ht]) (exact h))

(a/theorem well-formed-complete-raw [w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (complete-raw w r res chg)) true))
  (intro h)
  (have h0 := (well-formed-run-upd w (:id r) run-complete-row run-complete-row-id h))
  (simp only [complete-raw])
  (exact (well-formed-finalize-if-final _ (:of r) (well-formed-run-cascade _ _ (well-formed-retire-after _ (:id r) (well-formed-complete-body _ r res chg h0))))))

;; §4.3 (a): the worker's obligation, after its run's completion
(a/theorem well-formed-oblig-done [w :- World, k :- Nat, res :- RunResult]
  (=> (= (well-formed w) true) (= (well-formed (oblig-done w k res)) true))
  (intro h)
  (cases hf (router-of-worker k (:routers w))) (case' [some x]) (case' [none])
  (simp only [oblig-done hf]) (exact h)
  (simp only [oblig-done hf]) (exact (well-formed-oblig-raise w x _ _ h)))
(a/theorem well-formed-t12-complete [w :- World, st :- Nat, tag :- Nat, v :- Nat, chg :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (:world (t12-complete w st tag v chg))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t12-complete ht refuse]) (exact h)
  (cases hn (run-normal r))
  (simp only [t12-complete ht hn refuse]) (exact h)
  (simp only [t12-complete ht hn accept]) (exact (well-formed-oblig-done _ (:of r) _ (well-formed-complete-raw w r _ chg h))))

(a/theorem t12-complete-refuse [w :- World, st :- Nat, tag :- Nat, v :- Nat, chg :- Bool]
  (=> (= (:accepted (t12-complete w st tag v chg)) false) (= (:world (t12-complete w st tag v chg)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t12-complete ht refuse])
  (cases hn (run-normal r))
  (simp only [t12-complete ht hn refuse])
  (simp [t12-complete ht hn accept] at ha))
;; The rule as theorems (true also when k itself is the restart code): a mode other than `one`, a
;; finalizer entry or a resource gives `cont-restart`. `reentrant-cont-needs-no-finalizer` states
;; the rule for both definitions (`track-cont`, step.clj): a cont other than restart needs a run
;; with no finalizer entry and no resource.
(a/theorem await-cont-restart-with-finalizer [r :- RunRow, mode :- Nat, k :- Nat]
  (=> (= (fins-empty (:finalizers r)) false) (= (await-cont r mode k) cont-restart))
  (intro h)
  (simp only [await-cont h Bool.false_and Bool.and_false]))

(a/theorem await-cont-restart-with-resource [r :- RunRow, mode :- Nat, k :- Nat]
  (=> (= (nats-empty (:resources r)) false) (= (await-cont r mode k) cont-restart))
  (intro h)
  (simp only [await-cont h Bool.and_false]))

(a/theorem await-cont-restart-unless-mode-one [r :- RunRow, mode :- Nat, k :- Nat]
  (=> (= (Nat.beq mode am-one) false) (= (await-cont r mode k) cont-restart))
  (intro h)
  (simp only [await-cont h Bool.false_and]))

(a/theorem await-cont-reentrant-needs-no-finalizer [r :- RunRow, mode :- Nat, k :- Nat]
  (=> (Not (= (await-cont r mode k) cont-restart))
      (And (= (Nat.beq mode am-one) true)
           (And (= (fins-empty (:finalizers r)) true) (= (nats-empty (:resources r)) true))))
  (intro hne)
  (cases hm (Nat.beq mode am-one))
  (case [false] (exact (absurd (await-cont-restart-unless-mode-one r mode k hm) hne)))
  (case [true]
    (cases hf (fins-empty (:finalizers r)))
    (case [false] (exact (absurd (await-cont-restart-with-finalizer r mode k hf) hne)))
    (case [true]
      (cases hz (nats-empty (:resources r)))
      (case [false] (exact (absurd (await-cont-restart-with-resource r mode k hz) hne)))
      (case [true] (exact (And.intro (rfl) (And.intro (rfl) (rfl))))))))

(a/theorem reentrant-cont-needs-no-finalizer [r :- RunRow, mode :- Nat, k :- Nat]
  (And (=> (Not (= (track-cont r k) cont-restart))
           (And (= (fins-empty (:finalizers r)) true) (= (nats-empty (:resources r)) true)))
       (=> (Not (= (await-cont r mode k) cont-restart))
           (And (= (Nat.beq mode am-one) true)
                (And (= (fins-empty (:finalizers r)) true) (= (nats-empty (:resources r)) true)))))
  (exact (And.intro (track-cont-reentrant-needs-no-finalizer r k) (await-cont-reentrant-needs-no-finalizer r mode k))))

;; T6: the cont of the edges it writes. The wiring (`await-step`) writes, per distinct debtor, either
;; the row `await-edge` (inserted with a fresh id; a wait edge always restarts) or the site's
;; existing dep edge updated by `edge-reawait (await-cont r mode k)`, r being the run as it is in
;; the input world. `t6-await-reentrant-needs-no-finalizer` is stated about these two rows, not
;; about the resulting world: after the wiring the transition fills, parks and finalizes, and
;; Rule R follows. That the rows are in the world after the wiring is `current-members-prefix-fields`
;; (inv/members/await_wire.clj), under the invariant. T22's host-wait edge (`host-wait-edge`) is
;; `cont-restart` by definition.
(a/theorem await-edge-cont [w :- World, r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, d :- Nat]
  (= (:cont (await-edge w r a mode k d)) (if (as-dep w r d) (await-cont r mode k) cont-restart))
  (cases hd (as-dep w r d))
  (all_goals (simp only [await-edge hd])))

(a/theorem edge-reawait-cont [c :- Nat, e :- EdgeRow]
  (= (:cont (edge-reawait c e)) c) (rfl))

(a/theorem t6-await-reentrant-needs-no-finalizer [w :- World, r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, d :- Nat, e0 :- EdgeRow, e :- EdgeRow]
  (=> (Or (= e (await-edge w r a mode k d)) (= e (edge-reawait (await-cont r mode k) e0)))
      (Not (= (:cont e) cont-restart))
      (And (= (Nat.beq mode am-one) true)
           (And (= (fins-empty (:finalizers r)) true) (= (nats-empty (:resources r)) true))))
  (intros hw hne)
  (apply (await-cont-reentrant-needs-no-finalizer r mode k))
  (intro hc)
  (apply hne)
  (cases hw)
  (case [inl h] (rw [h]) (rw [await-edge-cont]) (rw [hc])
    (cases hd (as-dep w r d)) (all_goals (simp only [hd])))
  (case [inr h] (rw [h]) (exact hc)))
(a/theorem act-set-members-id [ms :- (List Member), a :- ActRow] (= (act-id (act-set-members ms a)) (act-id a)) (rfl))
(a/theorem run-park-row-id [r :- RunRow] (= (run-id (run-park-row r)) (run-id r)) (rfl))

(a/theorem edge-reawait-edge-id [c :- Nat, e :- EdgeRow] (= (edge-id (edge-reawait c e)) (edge-id e)) (rfl))
(a/theorem edge-reawait-kind [c :- Nat, e :- EdgeRow] (= (:kind (edge-reawait c e)) (:kind e)) (rfl))
(a/theorem edge-reawait-creditor [c :- Nat, e :- EdgeRow] (= (:creditor (edge-reawait c e)) (:creditor e)) (rfl))
(a/theorem edge-reawait-debtor [c :- Nat, e :- EdgeRow] (= (:debtor (edge-reawait c e)) (:debtor e)) (rfl))
(a/theorem edge-reawait-marked [c :- Nat, e :- EdgeRow] (= (:marked (edge-reawait c e)) (:marked e)) (rfl))

(a/theorem well-formed-await-step [r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, acc :- AwAcc, d :- Nat]
  (=> (= (well-formed (:world acc)) true) (= (well-formed (:world (await-step r a mode k acc d))) true))
  (intro h)
  (cases hd (as-dep (:world acc) r d))
  (case [false]
    (simp only [await-step hd])
    (exact (well-formed-insert-edge-checked _ _ h)))
  (case [true]
    (cases hs (site-edge (:edges (:world acc)) (:of r) (:effect-index r) d))
    (case [none]
      (simp only [await-step hd hs])
      (simp only [await-new-dep])
      (exact (well-formed-comp-upd _ (:of r) (comp-consume-adopt (:effect-index r) d)
               (comp-consume-adopt-comp-id _ _) (comp-consume-adopt-pending _ _)
               (well-formed-raise-for _ (:of r) d (well-formed-insert-edge-checked _ _ h)))))
    (case [some e]
      (simp only [await-step hd hs])
      (exact (well-formed-comp-upd _ (:of r) (comp-consume-adopt (:effect-index r) d)
               (comp-consume-adopt-comp-id _ _) (comp-consume-adopt-pending _ _)
               (well-formed-edge-upd _ (:id e) (edge-reawait (await-cont r mode k)) (edge-reawait-edge-id _)
                 (edge-reawait-kind _) (edge-reawait-creditor _) (edge-reawait-debtor _) (edge-reawait-marked _) h))))))

(a/theorem well-formed-await-wire [r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, ds :- (List Nat)]
  (forall [acc :- AwAcc] (=> (= (well-formed (:world acc)) true) (= (well-formed (:world (await-wire r a mode k acc ds))) true)))
  (induction ds)
  (case' [cons d t ih])
  (case' [nil])
  (intros acc h) (simp only [await-wire]) (exact h)
  (intros acc h) (simp only [await-wire]) (exact (ih _ (well-formed-await-step r a mode k acc d h))))

(a/theorem well-formed-fast-fill [ps :- (List DE), w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (fast-fill ps w d)) true))
  (intro h)
  (cases hr (fast-ready w d))
  (simp only [fast-fill hr]) (exact h)
  (cases hm (still-member w (pair-edge d ps)))
  (simp only [fast-fill hr hm]) (exact h)
  (simp only [fast-fill hr hm]) (exact (well-formed-fire-edge _ w _ h)))

(a/theorem well-formed-park-if [w :- World, a :- Nat, rid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (park-if w a rid)) true))
  (intro h)
  (cases ha (act-has w a))
  (simp only [park-if ha]) (exact h)
  (simp only [park-if ha]) (exact (well-formed-run-upd w rid run-park-row run-park-row-id h)))

(a/theorem well-formed-await-pre [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
  (=> (= (well-formed w) true) (= (well-formed (await-pre w r ds mode k mine)) true))
  (intro h)
  (have h1 := (well-formed-run-upd w (:id r) run-tick run-tick-run-id h))
  (have he (= (act-id (ActRow.mk (:next-id w) (:id r) mode (List.nil Member) (none-slots ds) (nat-len ds) k mine))
              (:next-id (run-upd w (:id r) run-tick))))
  (rfl)
  (simp only [await-pre])
  (exact (well-formed-nat-fold demand-reactive well-formed-demand-reactive _ _
           (well-formed-act-ins-fresh _ _ he h1))))

(a/theorem well-formed-await-post [a :- Nat, rid :- Nat, ds :- (List Nat), acc :- AwAcc]
  (=> (= (well-formed (:world acc)) true) (= (well-formed (await-post a rid ds acc)) true))
  (intro h)
  (have h2 (= (well-formed (act-upd (:world acc) a (act-set-members (mk-members (:pairs acc) 0 ds)))) true))
  (exact (well-formed-act-upd (:world acc) a (act-set-members (mk-members (:pairs acc) 0 ds))
           (act-set-members-id (mk-members (:pairs acc) 0 ds)) h))
  (have h3 (= (well-formed (nat-fold (fast-fill (:pairs acc))
                            (act-upd (:world acc) a (act-set-members (mk-members (:pairs acc) 0 ds)))
                            (nat-distinct ds))) true))
  (exact (well-formed-nat-fold (fast-fill (:pairs acc)) (well-formed-fast-fill (:pairs acc)) (nat-distinct ds)
           (act-upd (:world acc) a (act-set-members (mk-members (:pairs acc) 0 ds))) h2))
  (have h4 := (well-formed-park-if (nat-fold (fast-fill (:pairs acc))
                            (act-upd (:world acc) a (act-set-members (mk-members (:pairs acc) 0 ds)))
                            (nat-distinct ds)) a rid h3))
  (exact (well-formed-nat-fold finalize-if-final well-formed-finalize-if-final (nat-distinct ds) _ h4)))

(a/theorem well-formed-await-raw [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
  (=> (= (well-formed w) true) (= (well-formed (await-raw w r ds mode k mine)) true))
  (intro h)
  (have h1 (= (well-formed (:world (await-acc w r ds mode k mine))) true))
  (exact (well-formed-await-wire r (:next-id w) mode k (nat-distinct ds)
           (AwAcc.mk (await-pre w r ds mode k mine) (List.nil DE) true) (well-formed-await-pre w r ds mode k mine h)))
  (exact (well-formed-await-post (:next-id w) (:id r) ds (await-acc w r ds mode k mine) h1)))

(a/theorem well-formed-t6-await [w :- World, st :- Nat, ds :- (List Nat), mode :- Nat, k :- Nat, fresh :- Nat, mine :- (List Nat)]
  (=> (= (well-formed w) true) (= (well-formed (:world (t6-await w st ds mode k fresh mine))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t6-await ht refuse]) (exact h)
  (cases hg (Bool.and (await-ok w r ds mode fresh) (:ok (await-acc w r ds mode k mine))))
  (simp only [t6-await ht hg refuse]) (exact h)
  (simp only [t6-await ht hg accept]) (exact (well-formed-await-raw w r ds mode k mine h)))

(a/theorem t6-await-refuse [w :- World, st :- Nat, ds :- (List Nat), mode :- Nat, k :- Nat, fresh :- Nat, mine :- (List Nat)]
  (=> (= (:accepted (t6-await w st ds mode k fresh mine)) false) (= (:world (t6-await w st ds mode k fresh mine)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t6-await ht refuse])
  (cases hg (Bool.and (await-ok w r ds mode fresh) (:ok (await-acc w r ds mode k mine))))
  (simp only [t6-await ht hg refuse])
  (simp [t6-await ht hg accept] at ha))

(a/theorem well-formed-host-await-raw [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (host-await-raw w d)) true))
  (intro h)
  (have h1 (= (well-formed (host-await-dem w d)) true))
  (exact (well-formed-demand-reactive _ d (well-formed-insert-edge-checked w (host-wait-edge d) h)))
  (cases hr (fast-ready (host-await-dem w d) d))
  (simp only [host-await-raw hr]) (exact h1)
  (simp only [host-await-raw hr]) (exact (well-formed-fire-edge _ _ (:next-id w) h1)))

(a/theorem well-formed-t22-host-await [w :- World, d :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t22-host-await w d fresh))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (deb-exists w d)))
  (simp only [t22-host-await hg refuse]) (exact h)
  (simp only [t22-host-await hg accept]) (exact (well-formed-host-await-raw w d h)))

(a/theorem t22-host-await-refuse [w :- World, d :- Nat, fresh :- Nat]
  (=> (= (:accepted (t22-host-await w d fresh)) false) (= (:world (t22-host-await w d fresh)) w))
  (intro ha)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (deb-exists w d)))
  (simp only [t22-host-await hg refuse])
  (simp [t22-host-await hg accept] at ha))

(a/theorem well-formed-t22-host-unawait [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t22-host-unawait w x))) true))
  (intro h)
  (cases hf (edge-find w x)) (case' [some e]) (case' [none])
  (simp only [t22-host-unawait hf refuse]) (exact h)
  (cases hk (Bool.and (Nat.beq (:kind e) ek-wait) (Nat.beq (:creditor e) 0)))
  (simp only [t22-host-unawait hf hk refuse]) (exact h)
  (simp only [t22-host-unawait hf hk accept]) (exact (well-formed-remove-edge w x h)))

(a/theorem t22-host-unawait-refuse [w :- World, x :- Nat]
  (=> (= (:accepted (t22-host-unawait w x)) false) (= (:world (t22-host-unawait w x)) w))
  (intro ha)
  (cases hf (edge-find w x)) (case' [some e]) (case' [none])
  (simp only [t22-host-unawait hf refuse])
  (cases hk (Bool.and (Nat.beq (:kind e) ek-wait) (Nat.beq (:creditor e) 0)))
  (simp only [t22-host-unawait hf hk refuse])
  (simp [t22-host-unawait hf hk accept] at ha))

(a/theorem well-formed-t8-observe-any-kind [w :- World, d :- Nat, cb :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t8-observe-any-kind w d cb fresh))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (edge-ok-in w (observe-edge w d cb))))
  (simp only [t8-observe-any-kind hg refuse]) (exact h)
  (have he (= (edge-ok-in w (observe-edge w d cb)) true))
  (simp only [Bool.and_eq_true] at hg) (exact (And.right hg))
  (have h1 := (well-formed-demand-reactive _ d (well-formed-insert-edge-fresh w (observe-edge w d cb) he h)))
  (simp only [t8-observe-any-kind hg accept observe-raw])
  (cases hr (observe-ready (demand-reactive (insert-edge-fresh w (observe-edge w d cb)) d) d))
  (simp only [hr]) (exact h1)
  (simp only [hr]) (exact (well-formed-fire-edge _ _ (:next-id w) h1)))

(a/theorem t8-observe-any-kind-refuse [w :- World, d :- Nat, cb :- Nat, fresh :- Nat]
  (=> (= (:accepted (t8-observe-any-kind w d cb fresh)) false) (= (:world (t8-observe-any-kind w d cb fresh)) w))
  (intro ha)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (edge-ok-in w (observe-edge w d cb))))
  (simp only [t8-observe-any-kind hg refuse])
  (simp [t8-observe-any-kind hg accept] at ha))
(a/theorem run-enter-row-id [r :- RunRow] (= (run-id (run-enter-row r)) (run-id r)) (rfl))

(a/theorem well-formed-t-schedule [w :- World, rid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-schedule w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-schedule hf refuse]) (exact h)
  (cases hg (schedule-ok w r))
  (simp only [t-schedule hf hg refuse]) (exact h)
  (simp only [t-schedule hf hg accept]) (exact (well-formed-run-upd w rid run-enter-row run-enter-row-id h)))

(a/theorem t-schedule-refuse [w :- World, rid :- Nat]
  (=> (= (:accepted (t-schedule w rid)) false) (= (:world (t-schedule w rid)) w))
  (intro ha)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-schedule hf refuse])
  (cases hg (schedule-ok w r))
  (simp only [t-schedule hf hg refuse])
  (simp [t-schedule hf hg accept] at ha))
(a/theorem comp-first-handle-id [c :- CompRow] (= (comp-id (comp-first-handle c)) (comp-id c)) (rfl))
(a/theorem comp-first-handle-pending [c :- CompRow] (= (:pending (comp-first-handle c)) (:pending c)) (rfl))
(a/theorem task-first-handle-id [t :- TaskRow] (= (task-id (task-first-handle t)) (task-id t)) (rfl))
(a/theorem source-first-handle-id [s :- SourceRow] (= (source-id (source-first-handle s)) (source-id s)) (rfl))
(a/theorem pub-first-handle-id [p :- PubRow] (= (pub-id (pub-first-handle p)) (pub-id p)) (rfl))

(defmacro ^:private defnew-lemmas
  [f find upd row-f inv-lemma inv-args next-f & [tomb?]]
  (let [inv (symbol (str "well-formed-" f)) ref (symbol (str f "-refuse"))
        next-inv (when next-f (symbol (str "well-formed-" next-f))) next-ref (when next-f (symbol (str next-f "-refuse")))]
    `(do
       (a/theorem ~inv [~'w :- ~'World, ~'x :- ~'Nat]
         (~'=> (~'= (~'well-formed ~'w) true) (~'= (~'well-formed (:world (~f ~'w ~'x))) true))
         (~'intro ~'h)
         (~'cases ~'hc (~find ~'w ~'x)) (~'case' [~'some ~'c]) (~'case' [~'none])
         ~@(if next-f
             [`(~'simp ~'only [~f ~'hc]) `(~'exact (~next-inv ~'w ~'x ~'h))]
             [`(~'simp ~'only [~f ~'hc ~'refuse]) `(~'exact ~'h)])
         (~'cases ~'hn (~'Nat.beq (:handles ~'c) 0))
         (~'simp ~'only [~f ~'hc ~'hn ~'refuse]) (~'exact ~'h)
         ~@(if tomb?
             [`(~'cases ~'ht (:tomb ~'c))
              `(~'simp ~'only [~f ~'hc ~'hn ~'ht ~'accept])
              `(~'exact (~inv-lemma ~'w ~'x ~row-f ~@inv-args ~'h))
              `(~'simp ~'only [~f ~'hc ~'hn ~'ht ~'refuse]) `(~'exact ~'h)]
             [`(~'simp ~'only [~f ~'hc ~'hn ~'accept])
              `(~'exact (~inv-lemma ~'w ~'x ~row-f ~@inv-args ~'h))]))
       (a/theorem ~ref [~'w :- ~'World, ~'x :- ~'Nat]
         (~'=> (~'= (:accepted (~f ~'w ~'x)) false) (~'= (:world (~f ~'w ~'x)) ~'w))
         (~'intro ~'ha)
         (~'cases ~'hc (~find ~'w ~'x)) (~'case' [~'some ~'c]) (~'case' [~'none])
         ~@(if next-f
             [`(~'simp ~'only [~f ~'hc] ~'at ~'ha) `(~'simp ~'only [~f ~'hc]) `(~'exact (~next-ref ~'w ~'x ~'ha))]
             [`(~'simp ~'only [~f ~'hc ~'refuse])])
         (~'cases ~'hn (~'Nat.beq (:handles ~'c) 0))
         (~'simp ~'only [~f ~'hc ~'hn ~'refuse])
         ~@(if tomb?
             [`(~'cases ~'ht (:tomb ~'c))
              `(~'simp [~f ~'hc ~'hn ~'ht ~'accept] ~'at ~'ha)
              `(~'simp ~'only [~f ~'hc ~'hn ~'ht ~'refuse])]
             [`(~'simp [~f ~'hc ~'hn ~'accept] ~'at ~'ha)])))))

(defnew-lemmas new-pub-handle pub-find pub-upd pub-first-handle well-formed-pub-upd [pub-first-handle-id] nil)
(defnew-lemmas new-source-handle source-find source-upd source-first-handle well-formed-source-upd [source-first-handle-id] new-pub-handle)
(defnew-lemmas new-task-handle task-find task-upd task-first-handle well-formed-task-upd [task-first-handle-id] new-source-handle)
(defnew-lemmas t-handle-new comp-find comp-upd comp-first-handle well-formed-comp-upd [comp-first-handle-id comp-first-handle-pending] new-task-handle true)

;; ===========================================================================
;; Part F2. Source operations (§4.3), finalizers (B3, B8), host cancel (T14), scopes (T16,
;; Q10 detach), release-world (T21)
;; ===========================================================================

;; ---- allocation without a row (the take fast path allocates the activation and edge ids
;; it does not keep, as the engine does)
(a/theorem next-id-bump-pos [w :- World] (= (Nat.blt 0 (:next-id (bump w))) true) (simp only [bump set-next-id Nat.blt_eq]) (omega))
(a/theorem all-ids-bump [w :- World] (= (all-ids (bump w)) (all-ids w)) (rfl))

(a/theorem ids-ok-bump [w :- World]
  (=> (= (ids-ok w) true) (= (ids-ok (bump w)) true))
  (intro h)
  (simp only [ids-ok Bool.and_eq_true] at h)
  (have hu (= (ids-unique (bump w)) true)) (exact (And.left h))
  (have hb (= (ids-below w) true)) (exact (And.right h))
  (simp only [ids-below Bool.and_eq_true] at hb)
  (have hmono (forall [i :- Nat] (=> (= (id-in-range (:next-id w) i) true) (= (id-in-range (+ (:next-id w) 1) i) true))))
  (intros i hi)
  (simp only [id-in-range Bool.and_eq_true Nat.blt_eq] at hi)
  (simp only [id-in-range Bool.and_eq_true Nat.blt_eq])
  (omega)
  (have hall (= (tbl-all (id-in-range (+ (:next-id w) 1)) (all-ids w)) true))
  (exact (tbl-all-mono Nat (id-in-range (:next-id w)) (id-in-range (+ (:next-id w) 1)) hmono (all-ids w) (And.right hb)))
  (have hb2 (= (ids-below (bump w)) true))
  (simp only [ids-below Bool.and_eq_true (all-ids-bump w)])
  (exact (And.intro (next-id-bump-pos w) hall))
  (simp only [ids-ok hu hb2 Bool.and_self]))

(a/theorem well-formed-bump [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (bump w)) true))
  (intro h)
  (have hs (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (exact (well-formed-parts w h))
  (exact (well-formed-intro (bump w) (Eq.trans (pending-exact-bump w) (And.left hs))
           (Eq.trans (edges-ref-ok-bump w) (And.left (And.right hs)))
           (ids-ok-bump w (And.right (And.right hs))))))

(a/theorem well-formed-set-released [w :- World, v :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (set-released w v)) true))
  (intro h) (exact h))
(a/theorem well-formed-set-pending-act [w :- World, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (set-pending-act w v)) true))
  (intro h) (exact h))
(a/theorem well-formed-set-base [w :- World, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (set-base w v)) true))
  (intro h) (exact h))
(a/theorem source-bump-id [s :- SourceRow] (= (source-id (source-bump s)) (source-id s)) (rfl))
(a/theorem source-enqueue-id [v :- Nat, s :- SourceRow] (= (source-id (source-enqueue v s)) (source-id s)) (rfl))
(a/theorem source-permit-id [s :- SourceRow] (= (source-id (source-permit s)) (source-id s)) (rfl))
(a/theorem source-consume-id [s :- SourceRow] (= (source-id (source-consume s)) (source-id s))
  (cases ha (source-available s)) (all_goals (cases h (Nat.beq (:kind s) sk-mailbox)))
  (all_goals (simp [source-consume source-id ha h])))
(a/theorem well-formed-deliver-fire [w :- World, x :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (deliver-fire w x v)) true))
  (intro h)
  (simp only [deliver-fire])
  (exact (well-formed-nat-fold (fire-edge (RunResult.mk res-ok v)) (well-formed-fire-edge (RunResult.mk res-ok v))
           (edges-onto x (:edges w)) _
           (well-formed-source-upd w x (source-write v) (source-write-source-id v) h))))

(a/theorem well-formed-t-deliver [w :- World, x :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-deliver w x v))) true))
  (intro h)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-deliver hs refuse]) (exact h)
  (cases hg (deliverable s))
  (simp only [t-deliver hs hg refuse]) (exact h)
  (simp only [t-deliver hs hg accept deliver-raw])
  (exact (well-formed-t10-finalize-debtor _ x (well-formed-nat-fold (fire-edge (RunResult.mk res-ok v)) (well-formed-fire-edge (RunResult.mk res-ok v))
                                    _ _ (well-formed-deliver-fire w x v h)))))

(a/theorem t-deliver-refuse [w :- World, x :- Nat, v :- Nat]
  (=> (= (:accepted (t-deliver w x v)) false) (= (:world (t-deliver w x v)) w))
  (intro ha)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-deliver hs refuse])
  (cases hg (deliverable s))
  (simp only [t-deliver hs hg refuse])
  (simp [t-deliver hs hg accept] at ha))
(a/theorem releasable-open [s :- SourceRow] (=> (= (releasable s) true) (= (open-kind sk-semaphore s) true))
  (intro h) (simp only [releasable Bool.and_eq_true] at h) (exact (And.left h)))

(a/theorem well-formed-serve-or [w :- World, x :- Nat, res :- RunResult, keep :- (=> SourceRow SourceRow),
                         hk :- (forall [s :- SourceRow] (= (source-id (keep s)) (source-id s)))]
  (=> (= (well-formed w) true) (= (well-formed (serve-or w x res keep)) true))
  (intro h)
  (cases hz (Nat.beq (oldest-waiter w x) 0))
  (simp only [serve-or hz]) (exact (well-formed-fire-edge res w _ h))
  (simp only [serve-or hz]) (exact (well-formed-source-upd w x keep hk h)))

(a/theorem well-formed-t-post [w :- World, x :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-post w x v))) true))
  (intro h)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-post hs refuse]) (exact h)
  (cases hg (open-kind sk-mailbox s))
  (simp only [t-post hs hg refuse]) (exact h)
  (simp only [t-post hs hg accept post-raw])
  (exact (well-formed-serve-or _ x _ (source-enqueue v) (source-enqueue-id v) (well-formed-source-upd w x source-bump source-bump-id h))))

(a/theorem t-post-refuse [w :- World, x :- Nat, v :- Nat]
  (=> (= (:accepted (t-post w x v)) false) (= (:world (t-post w x v)) w))
  (intro ha)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-post hs refuse])
  (cases hg (open-kind sk-mailbox s))
  (simp only [t-post hs hg refuse])
  (simp [t-post hs hg accept] at ha))

(a/theorem well-formed-t-release [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-release w x))) true))
  (intro h)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-release hs refuse]) (exact h)
  (cases hg (releasable s))
  (simp only [t-release hs hg refuse]) (exact h)
  (simp only [t-release hs hg accept release-raw])
  (exact (well-formed-serve-or _ x _ source-permit source-permit-id (well-formed-source-upd w x source-bump source-bump-id h))))

(a/theorem t-release-refuse [w :- World, x :- Nat]
  (=> (= (:accepted (t-release w x)) false) (= (:world (t-release w x)) w))
  (intro ha)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-release hs refuse])
  (cases hg (releasable s))
  (simp only [t-release hs hg refuse])
  (simp [t-release hs hg accept] at ha))
(a/theorem run-tick-park-id [r :- RunRow] (= (run-id (run-tick-park r)) (run-id r)) (rfl))

(a/theorem well-formed-take-park [w :- World, r :- RunRow, x :- Nat, k :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (take-park w r x k)) true))
  (intro h)
  (simp only [take-park])
  (exact (well-formed-run-upd _ (:id r) run-tick-park run-tick-park-id
           (well-formed-insert-edge-checked _ _ (well-formed-act-ins-fresh w (take-act w r k) (rfl) h)))))

(a/theorem well-formed-take-now [w :- World, r :- RunRow, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (take-now w r x)) true))
  (intro h)
  (simp only [take-now])
  (exact (well-formed-bump _ (well-formed-bump _ (well-formed-run-upd _ (:id r) run-tick run-tick-run-id
                                   (well-formed-source-upd w x source-consume source-consume-id h))))))

(a/theorem well-formed-t-take [w :- World, st :- Nat, x :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-take w st x k fresh))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-take ht refuse]) (exact h)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-take ht hs refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (takeable s))))
  (simp only [t-take ht hs hg refuse]) (exact h)
  (cases hv (take-ready w r s))
  (simp only [t-take ht hs hg hv accept]) (exact (well-formed-take-park w r x k h))
  (simp only [t-take ht hs hg hv accept]) (exact (well-formed-take-now w r x h)))

(a/theorem t-take-refuse [w :- World, st :- Nat, x :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (:accepted (t-take w st x k fresh)) false) (= (:world (t-take w st x k fresh)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-take ht refuse])
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-take ht hs refuse])
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (takeable s))))
  (simp only [t-take ht hs hg refuse])
  (cases hv (take-ready w r s))
  (all_goals (simp [t-take ht hs hg hv accept] at ha)))

(a/theorem t-take-l4 [w :- World, st :- Nat, x :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (run-tok-ok w st) false) (= (:world (t-take w st x k fresh)) w))
  (intro hf) (simp only [t-take (run-tok-none w st hf) refuse]))
;; a predicate that does not read the own publications is kept by `set-pubs` and `arm-pub`
(a/theorem set-pubs-frame [P :- (=> World Bool), hP :- (forall [w :- World, v :- (List PubRow)] (= (P (set-pubs w v)) (P w))),
                           w :- World, v :- (List PubRow)]
  (=> (= (P w) true) (= (P (set-pubs w v)) true))
  (intro h) (rw [hP]) (exact h))
(a/theorem arm-pub-frame [P :- (=> World Bool), hP :- (forall [w :- World, v :- (List PubRow)] (= (P (set-pubs w v)) (P w))),
                          w :- World, kind :- Nat, z :- Nat]
  (=> (= (P w) true) (= (P (arm-pub w kind z)) true))
  (intro h) (simp only [arm-pub]) (exact (set-pubs-frame P hP w _ h)))
(a/theorem well-formed-arm-pub [w :- World, kind :- Nat, z :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (arm-pub w kind z)) true))
  (intro h) (simp only [arm-pub]) (exact (well-formed-set-pubs w _ h)))

(a/theorem well-formed-arm-park [w :- World, r :- RunRow, kind :- Nat, k :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (arm-park w r kind k)) true))
  (intro h)
  (simp only [arm-park])
  (exact (well-formed-take-park _ (run-arm (:next-id w) r) (:next-id w) k (well-formed-arm-raw w r kind h))))

(a/theorem well-formed-t17-arm [w :- World, st :- Nat, kind :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t17-arm w st kind k fresh))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t17-arm ht refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (arm-allowed w r kind))))
  (simp only [t17-arm ht hg refuse]) (exact h)
  (simp only [t17-arm ht hg accept])
  (exact (well-formed-arm-park (arm-pub w kind (:next-id w)) r kind k (well-formed-arm-pub w kind (:next-id w) h))))

(a/theorem t17-arm-refuse [w :- World, st :- Nat, kind :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (:accepted (t17-arm w st kind k fresh)) false) (= (:world (t17-arm w st kind k fresh)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t17-arm ht refuse])
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (arm-allowed w r kind))))
  (simp only [t17-arm ht hg refuse])
  (simp [t17-arm ht hg accept] at ha))

(a/theorem t17-arm-l4 [w :- World, st :- Nat, kind :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (run-tok-ok w st) false) (= (:world (t17-arm w st kind k fresh)) w))
  (intro hf) (simp only [t17-arm (run-tok-none w st hf) refuse]))
(a/theorem run-fin-push-id [fz :- Finalizer, r :- RunRow] (= (run-id (run-fin-push fz r)) (run-id r)) (rfl))
(a/theorem run-fin-pop-id [r :- RunRow] (= (run-id (run-fin-pop r)) (run-id r)) (rfl))
(a/theorem run-fin-pop-end-id [r :- RunRow] (= (run-id (run-fin-pop-end r)) (run-id r)) (rfl))
(a/theorem run-fin-exit-id [r :- RunRow] (= (run-id (run-fin-exit r)) (run-id r)) (rfl))
(a/theorem region-open-normal [r :- RunRow]
  (=> (= (region-open-ok r) true) (= (run-normal r) true))
  (intro h) (simp only [region-open-ok Bool.and_eq_true] at h) (exact (And.left h)))

(a/theorem well-formed-t-finally-enter [w :- World, st :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-finally-enter w st))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-finally-enter ht refuse]) (exact h)
  (cases hg (region-open-ok r))
  (simp only [t-finally-enter ht hg refuse]) (exact h)
  (simp only [t-finally-enter ht hg accept]) (exact (well-formed-run-upd w (:id r) _ (run-fin-push-id _) h)))

(a/theorem t-finally-enter-refuse [w :- World, st :- Nat]
  (=> (= (:accepted (t-finally-enter w st)) false) (= (:world (t-finally-enter w st)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-finally-enter ht refuse])
  (cases hg (region-open-ok r))
  (simp only [t-finally-enter ht hg refuse])
  (simp [t-finally-enter ht hg accept] at ha))

(a/theorem t-finally-enter-l4 [w :- World, st :- Nat]
  (=> (= (run-tok-ok w st) false) (= (:world (t-finally-enter w st)) w))
  (intro hf) (simp only [t-finally-enter (run-tok-none w st hf) refuse]))

(a/theorem well-formed-t-finally-exit [w :- World, st :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-finally-exit w st))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-finally-exit ht refuse]) (exact h)
  (cases he (finally-exit-refused (:finalizers r)))
  (case [true] (simp only [t-finally-exit ht he refuse]) (exact h))
  (case [false] (simp only [t-finally-exit ht he accept]) (exact (well-formed-run-upd w (:id r) run-fin-exit run-fin-exit-id h))))

(a/theorem t-finally-exit-refuse [w :- World, st :- Nat]
  (=> (= (:accepted (t-finally-exit w st)) false) (= (:world (t-finally-exit w st)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-finally-exit ht refuse])
  (cases he (finally-exit-refused (:finalizers r)))
  (case [true] (simp only [t-finally-exit ht he refuse]))
  (case [false] (simp [t-finally-exit ht he accept] at ha)))

(a/theorem well-formed-t-finally-leave [w :- World, st :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-finally-leave w st))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-finally-leave ht refuse]) (exact h)
  (cases he (finally-leave-refused (:finalizers r)))
  (case [true] (simp only [t-finally-leave ht he refuse]) (exact h))
  (case [false] (simp only [t-finally-leave ht he accept]) (exact (well-formed-run-upd w (:id r) run-fin-pop run-fin-pop-id h))))

(a/theorem t-finally-leave-refuse [w :- World, st :- Nat]
  (=> (= (:accepted (t-finally-leave w st)) false) (= (:world (t-finally-leave w st)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-finally-leave ht refuse])
  (cases he (finally-leave-refused (:finalizers r)))
  (case [true] (simp only [t-finally-leave ht he refuse]))
  (case [false] (simp [t-finally-leave ht he accept] at ha)))

(a/theorem well-formed-t-slice-exit [w :- World, rid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-slice-exit w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-slice-exit hf refuse]) (exact h)
  (cases hg (exit-ready r))
  (simp only [t-slice-exit hf hg refuse]) (exact h)
  (simp only [t-slice-exit hf hg accept t13-retire])
  (exact (well-formed-run-cascade _ _ (well-formed-run-upd w rid run-fin-pop-end run-fin-pop-end-id h))))

(a/theorem t-slice-exit-refuse [w :- World, rid :- Nat]
  (=> (= (:accepted (t-slice-exit w rid)) false) (= (:world (t-slice-exit w rid)) w))
  (intro ha)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-slice-exit hf refuse])
  (cases hg (exit-ready r))
  (simp only [t-slice-exit hf hg refuse])
  (simp [t-slice-exit hf hg accept] at ha))

(a/theorem t-finally-exit-l4 [w :- World, st :- Nat]
  (=> (= (run-tok-ok w st) false) (= (:world (t-finally-exit w st)) w))
  (intro hf) (simp only [t-finally-exit (run-tok-none w st hf) refuse]))
(a/theorem t-finally-leave-l4 [w :- World, st :- Nat]
  (=> (= (run-tok-ok w st) false) (= (:world (t-finally-leave w st)) w))
  (intro hf) (simp only [t-finally-leave (run-tok-none w st hf) refuse]))

(a/theorem well-formed-t-finalize [w :- World, rid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-finalize w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-finalize hf refuse]) (exact h)
  (cases hg (cleanup-ready w r))
  (simp only [t-finalize hf hg refuse]) (exact h)
  (simp only [t-finalize hf hg accept]) (exact (well-formed-run-upd w rid run-enter-row run-enter-row-id h)))

(a/theorem t-finalize-refuse [w :- World, rid :- Nat]
  (=> (= (:accepted (t-finalize w rid)) false) (= (:world (t-finalize w rid)) w))
  (intro ha)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-finalize hf refuse])
  (cases hg (cleanup-ready w r))
  (simp only [t-finalize hf hg refuse])
  (simp [t-finalize hf hg accept] at ha))

(a/theorem well-formed-t14-host-cancel [w :- World, rid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t14-host-cancel w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t14-host-cancel hf refuse]) (exact h)
  (cases hg (host-cancel-ok w r))
  (cases hd (host-cancel-done w r))
  (simp only [t14-host-cancel hf hg cancel-done hd refuse]) (exact h)
  (simp only [t14-host-cancel hf hg cancel-done hd accept]) (exact (well-formed-run-cascade w _ h))
  (simp only [t14-host-cancel hf hg]) (exact (well-formed-t14-cancel w rid false h)))

(a/theorem t14-host-cancel-refuse [w :- World, rid :- Nat]
  (=> (= (:accepted (t14-host-cancel w rid)) false) (= (:world (t14-host-cancel w rid)) w))
  (intro ha)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t14-host-cancel hf refuse])
  (cases hg (host-cancel-ok w r))
  (cases hd (host-cancel-done w r))
  (simp only [t14-host-cancel hf hg cancel-done hd refuse])
  (simp [t14-host-cancel hf hg cancel-done hd accept] at ha)
  (simp only [t14-host-cancel hf hg] at ha) (simp only [t14-host-cancel hf hg]) (exact (t14-cancel-refuse w rid false ha)))
(a/theorem close-absent-world [w :- World, s :- Nat] (= (:world (close-absent w s)) w)
  (cases h (scope-has w s)) (all_goals (simp only [close-absent h refuse accept])))

(a/theorem well-formed-t-open-scope [w :- World, st :- Nat, s :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-open-scope w st s))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-open-scope ht refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq s (:next-id w)) (open-ok w r)))
  (simp only [t-open-scope ht hg refuse]) (exact h)
  (have hs (= s (:next-id w))) (simp only [Bool.and_eq_true Nat.beq_eq] at hg) (exact (And.left hg))
  (simp only [t-open-scope ht hg accept])
  (exact (well-formed-scope-ins-fresh w (ScopeRow.mk s (cur-scope w r) scope-explicit true) hs h)))

(a/theorem t-open-scope-refuse [w :- World, st :- Nat, s :- Nat]
  (=> (= (:accepted (t-open-scope w st s)) false) (= (:world (t-open-scope w st s)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-open-scope ht refuse])
  (cases hg (Bool.and (Nat.beq s (:next-id w)) (open-ok w r)))
  (simp only [t-open-scope ht hg refuse])
  (simp [t-open-scope ht hg accept] at ha))

(a/theorem t-open-scope-l4 [w :- World, st :- Nat, s :- Nat]
  (=> (= (run-tok-ok w st) false) (= (:world (t-open-scope w st s)) w))
  (intro hf) (simp only [t-open-scope (run-tok-none w st hf) refuse]))

(a/theorem well-formed-t-close-scope [w :- World, s :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-close-scope w s))) true))
  (intro h)
  (cases hg (scope-explicit-at w s))
  (simp only [t-close-scope hg close-absent-world]) (exact h)
  (simp only [t-close-scope hg]) (exact (well-formed-t16-close-scope w s h)))

(a/theorem t-close-scope-refuse [w :- World, s :- Nat]
  (=> (= (:accepted (t-close-scope w s)) false) (= (:world (t-close-scope w s)) w))
  (intro ha)
  (cases hg (scope-explicit-at w s))
  (simp only [t-close-scope hg close-absent-world])
  (simp only [t-close-scope hg] at ha) (simp only [t-close-scope hg]) (exact (t16-close-scope-refuse w s ha)))
(a/theorem task-set-owner-id [s :- Nat, t :- TaskRow] (= (task-id (task-set-owner s t)) (task-id t)) (rfl))
(a/theorem scope-set-parent-id [p :- Nat, s :- ScopeRow] (= (scope-id (scope-set-parent p s)) (scope-id s)) (rfl))

(a/theorem well-formed-t-detach [w :- World, k :- Nat, s :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-detach w k s))) true))
  (intro h)
  (cases hf (task-find w k)) (case' [some t]) (case' [none])
  (simp only [t-detach hf refuse]) (exact h)
  (cases hg (detach-ok w t s))
  (simp only [t-detach hf hg refuse]) (exact h)
  (simp only [t-detach hf hg accept remove-empty-at detach-move])
  (exact (well-formed-remove-if-empty _ _ (well-formed-scope-upd _ _ (scope-set-parent s) (scope-set-parent-id s)
                                    (well-formed-task-upd w k (task-set-owner s) (task-set-owner-id s) h)))))

(a/theorem t-detach-refuse [w :- World, k :- Nat, s :- Nat]
  (=> (= (:accepted (t-detach w k s)) false) (= (:world (t-detach w k s)) w))
  (intro ha)
  (cases hf (task-find w k)) (case' [some t]) (case' [none])
  (simp only [t-detach hf refuse])
  (cases hg (detach-ok w t s))
  (simp only [t-detach hf hg refuse])
  (simp [t-detach hf hg accept] at ha))
(a/theorem comp-no-handles-id [c :- CompRow] (= (comp-id (comp-no-handles c)) (comp-id c)) (rfl))
(a/theorem comp-no-handles-pending [c :- CompRow] (= (:pending (comp-no-handles c)) (:pending c)) (rfl))
(a/theorem task-no-handles-id [t :- TaskRow] (= (task-id (task-no-handles t)) (task-id t)) (rfl))
(a/theorem source-no-handles-id [s :- SourceRow] (= (source-id (source-no-handles s)) (source-id s)) (rfl))
(a/theorem pub-no-handles-id [p :- PubRow] (= (pub-id (pub-no-handles p)) (pub-id p)) (rfl))
(a/theorem well-formed-release-unborn [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (release-unborn w)) true))
  (intro h) (simp only [release-unborn]) (exact (well-formed-set-owed _ _ (well-formed-set-released w true h))))

(a/theorem well-formed-zero-handles [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (zero-handles w)) true))
  (intro h)
  (have hc (forall [w :- World, x :- Nat] (=> (= (well-formed w) true) (= (well-formed (comp-zero-handles w x)) true))))
  (intros w2 x h2) (exact (well-formed-comp-upd w2 x comp-no-handles comp-no-handles-id comp-no-handles-pending h2))
  (have ht (forall [w :- World, x :- Nat] (=> (= (well-formed w) true) (= (well-formed (task-zero-handles w x)) true))))
  (intros w2 x h2) (exact (well-formed-task-upd w2 x task-no-handles task-no-handles-id h2))
  (have hs (forall [w :- World, x :- Nat] (=> (= (well-formed w) true) (= (well-formed (source-zero-handles w x)) true))))
  (intros w2 x h2) (exact (well-formed-source-upd w2 x source-no-handles source-no-handles-id h2))
  (have hp (forall [w :- World, x :- Nat] (=> (= (well-formed w) true) (= (well-formed (pub-zero-handles w x)) true))))
  (intros w2 x h2) (exact (well-formed-pub-upd w2 x pub-no-handles pub-no-handles-id h2))
  (have hr (forall [w :- World, x :- Nat] (=> (= (well-formed w) true) (= (well-formed (router-zero-handles w x)) true))))
  (intros w2 x h2) (exact (well-formed-router-upd w2 x router-no-handles h2))
  (simp only [zero-handles])
  (exact (well-formed-nat-fold router-zero-handles hr _ _ (well-formed-nat-fold pub-zero-handles hp _ _ (well-formed-nat-fold source-zero-handles hs _ _
           (well-formed-nat-fold task-zero-handles ht _ _ (well-formed-nat-fold comp-zero-handles hc _ _ h)))))))

(a/theorem well-formed-revoke-roots [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (revoke-roots w)) true))
  (intro h)
  (simp only [revoke-roots])
  (exact (well-formed-set-base _ 0 (well-formed-set-pending-act _ 0 (well-formed-set-pins _ _ (well-formed-drop-edges _ not-host (well-formed-set-released w true h)))))))

(a/theorem well-formed-close-scope-keep [keep :- (List Nat), w :- World, s :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (close-scope-keep keep w s)) true))
  (intro h)
  (cases hs (scope-has w s))
  (simp only [close-scope-keep hs]) (exact h)
  (simp only [close-scope-keep hs t16-close-with-subtree])
  (exact (well-formed-remove-if-empty _ (scope-subtree-keep w s keep) (well-formed-close-local w (scope-subtree-keep w s keep) h))))

(a/theorem well-formed-wind-close [w0 :- World, w :- World]
  (=> (= (well-formed w) true) (= (well-formed (wind-close w0 w)) true))
  (intro h) (simp only [wind-close])
  (exact (well-formed-nat-fold (close-scope-keep (kept-scopes w0)) (well-formed-close-scope-keep (kept-scopes w0)) _ w h)))

(a/theorem well-formed-done-res-cancel [w :- World, rid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (done-res-cancel w rid)) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [done-res-cancel hf]) (exact h)
  (cases hd (run-done-normal r))
  (simp only [done-res-cancel hf hd]) (exact h)
  (simp only [done-res-cancel hf hd]) (exact (well-formed-cancel-res w r h)))

(a/theorem well-formed-wind-start [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (wind-start w)) true))
  (intro h) (simp only [wind-start])
  (exact (well-formed-nat-fold done-res-cancel well-formed-done-res-cancel _ _ (well-formed-zero-handles _ (well-formed-revoke-roots w h)))))

(a/theorem well-formed-oblig-running [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (oblig-running w x)) true))
  (intro h)
  (cases hf (router-running-of x (:routers w))) (case' [some rx]) (case' [none])
  (simp only [oblig-running hf]) (exact h)
  (simp only [oblig-running hf]) (exact (well-formed-oblig-run w rx _ _ h)))
(a/theorem well-formed-oblig-sweep [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (oblig-sweep w)) true))
  (intro h) (simp only [oblig-sweep]) (exact (well-formed-nat-fold oblig-running well-formed-oblig-running _ w h)))
(a/theorem well-formed-t21-release-world [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (:world (t21-release-world w))) true))
  (intro h)
  (cases hr (:released w))
  (simp only [t21-release-world hr accept release-world-raw])
  (exact (well-formed-set-winding _ false (well-formed-oblig-sweep _ (well-formed-run-cascade _ _ (well-formed-wind-close w _ (well-formed-wind-start _ (well-formed-set-winding w true h)))))))
  (simp only [t21-release-world hr refuse]) (exact h))

(a/theorem t21-release-world-refuse [w :- World]
  (=> (= (:accepted (t21-release-world w)) false) (= (:world (t21-release-world w)) w))
  (intro ha)
  (cases hr (:released w))
  (simp [t21-release-world hr accept] at ha)
  (simp only [t21-release-world hr refuse]))
(a/theorem well-formed-inherit-zero [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (inherit-zero w)) true))
  (intro h)
  (have hc (forall [w :- World, x :- Nat] (=> (= (well-formed w) true) (= (well-formed (comp-zero-handles w x)) true))))
  (intros w2 x h2) (exact (well-formed-comp-upd w2 x comp-no-handles comp-no-handles-id comp-no-handles-pending h2))
  (have ht (forall [w :- World, x :- Nat] (=> (= (well-formed w) true) (= (well-formed (task-zero-handles w x)) true))))
  (intros w2 x h2) (exact (well-formed-task-upd w2 x task-no-handles task-no-handles-id h2))
  (have hs (forall [w :- World, x :- Nat] (=> (= (well-formed w) true) (= (well-formed (source-zero-handles w x)) true))))
  (intros w2 x h2) (exact (well-formed-source-upd w2 x source-no-handles source-no-handles-id h2))
  (have hr (forall [w :- World, x :- Nat] (=> (= (well-formed w) true) (= (well-formed (router-zero-handles w x)) true))))
  (intros w2 x h2) (exact (well-formed-router-upd w2 x router-no-handles h2))
  (simp only [inherit-zero])
  (exact (well-formed-nat-fold router-zero-handles hr _ _ (well-formed-nat-fold source-zero-handles hs _ _
           (well-formed-nat-fold task-zero-handles ht _ _ (well-formed-nat-fold comp-zero-handles hc _ _ h))))))
(a/theorem well-formed-inherit-raw [w :- World, z :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (inherit-raw w z)) true))
  (intro h) (simp only [inherit-raw]) (exact (well-formed-set-pending-act _ z (well-formed-set-pubs _ _ (well-formed-inherit-zero w h)))))
(a/theorem well-formed-t-inherit [w :- World, z :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-inherit w z))) true))
  (intro h)
  (cases hr (:released w))
  (simp only [t-inherit hr accept]) (exact (well-formed-inherit-raw w z h))
  (simp only [t-inherit hr refuse]) (exact h))
(a/theorem t-inherit-refuse [w :- World, z :- Nat]
  (=> (= (:accepted (t-inherit w z)) false) (= (:world (t-inherit w z)) w))
  (intro ha)
  (cases hr (:released w))
  (simp [t-inherit hr accept] at ha)
  (simp only [t-inherit hr refuse]))

(a/theorem well-formed-create-source-in-run [w :- World, r :- RunRow, kind :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (create-source-in-run w r kind v)) true))
  (intro h)
  (simp only [create-source-in-run])
  (exact (well-formed-run-upd _ (:id r) run-tick run-tick-run-id
           (well-formed-record-basis _ r (:next-id w)
             (well-formed-source-ins-fresh w (new-source (:next-id w) (source-owner-in-run w r) kind v) (rfl) h)))))

(a/theorem well-formed-t1-create-nonstream [w :- World, st :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t1-create-nonstream w st kind v fresh))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t1-create-nonstream ht refuse]) (exact h)
  (cases ho (readopt-source w r fresh))
  (case [none]
    (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (source-kind-ok kind)))
    (case [false] (simp only [t1-create-nonstream ht ho hg refuse]) (exact h))
    (case [true] (simp only [t1-create-nonstream ht ho hg accept]) (exact (well-formed-create-source-in-run w r kind v h))))
  (case [some x]
    (cases hk (source-compatible x kind v))
    (case [false] (simp only [t1-create-nonstream ht ho hk refuse]) (exact h))
    (case [true]
      (simp only [t1-create-nonstream ht ho hk accept respawn-raw])
      (exact (well-formed-run-upd _ (:id r) run-tick run-tick-run-id
               (well-formed-comp-upd w (:of r) _ (comp-rebasis-id _) (comp-rebasis-pending _) h))))))

(a/theorem t1-create-nonstream-refuse [w :- World, st :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (:accepted (t1-create-nonstream w st kind v fresh)) false) (= (:world (t1-create-nonstream w st kind v fresh)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t1-create-nonstream ht refuse])
  (cases ho (readopt-source w r fresh))
  (case [none]
    (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (source-kind-ok kind)))
    (case [false] (simp only [t1-create-nonstream ht ho hg refuse]))
    (case [true] (simp [t1-create-nonstream ht ho hg accept] at ha)))
  (case [some x]
    (cases hk (source-compatible x kind v))
    (case [false] (simp only [t1-create-nonstream ht ho hk refuse]))
    (case [true] (simp [t1-create-nonstream ht ho hk accept] at ha))))

;; ===========================================================================
;; Part F3. C0 async sequences (§4.3 link/stream, §8.1): links are once-cells owned by the root
;; scope (deferred-like for finality and awaiting); a pull link is realized by a realizer task
;; started at its first demand; a stream (a T1 kind) holds its tail link
;; ===========================================================================

(a/theorem deliver-raw-res [w :- World, x :- Nat, v :- Nat]
  (= (deliver-raw w x v) (deliver-res w x v (RunResult.mk res-ok v))) (rfl))

(a/theorem well-formed-create-link-in-run [w :- World, r :- RunRow]
  (=> (= (well-formed w) true) (= (well-formed (create-link-in-run w r)) true))
  (intro h)
  (simp only [create-link-in-run])
  (exact (well-formed-run-upd _ (:id r) run-tick run-tick-run-id
           (well-formed-record-basis _ r (:next-id w)
             (well-formed-source-ins-fresh w (new-link (:next-id w) root-scope-id 0) (rfl) h)))))

(a/theorem well-formed-t-create-link [w :- World, st :- Nat, l :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-create-link w st l))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-create-link ht refuse]) (exact h))
  (case [some r]
    (cases ho (readopt-source w r l))
    (case [none]
      (cases hg (Nat.beq l (:next-id w)))
      (case [false] (simp only [t-create-link ht ho hg refuse]) (exact h))
      (case [true] (simp only [t-create-link ht ho hg accept]) (exact (well-formed-create-link-in-run w r h))))
    (case [some x]
      (cases hk (Nat.beq (:kind x) sk-link))
      (case [false] (simp only [t-create-link ht ho hk refuse]) (exact h))
      (case [true]
        (simp only [t-create-link ht ho hk accept respawn-raw])
        (exact (well-formed-run-upd _ (:id r) run-tick run-tick-run-id
                 (well-formed-comp-upd w (:of r) _ (comp-rebasis-id _) (comp-rebasis-pending _) h)))))))

(a/theorem t-create-link-refuse [w :- World, st :- Nat, l :- Nat]
  (=> (= (:accepted (t-create-link w st l)) false) (= (:world (t-create-link w st l)) w))
  (intro ha)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-create-link ht refuse]))
  (case [some r]
    (cases ho (readopt-source w r l))
    (case [none]
      (cases hg (Nat.beq l (:next-id w)))
      (case [false] (simp only [t-create-link ht ho hg refuse]))
      (case [true] (simp [t-create-link ht ho hg accept] at ha)))
    (case [some x]
      (cases hk (Nat.beq (:kind x) sk-link))
      (case [false] (simp only [t-create-link ht ho hk refuse]))
      (case [true] (simp [t-create-link ht ho hk accept] at ha)))))

(a/theorem well-formed-t-create-link-top [w :- World, scope :- Nat, l :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-create-link-top w scope l))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq l (:next-id w)) (scope-open-at w scope)))
  (simp only [t-create-link-top hg refuse]) (exact h)
  (simp only [t-create-link-top hg accept])
  (exact (well-formed-source-ins-fresh w (new-link (:next-id w) scope 0) (rfl) h)))

(a/theorem t-create-link-top-refuse [w :- World, scope :- Nat, l :- Nat]
  (=> (= (:accepted (t-create-link-top w scope l)) false) (= (:world (t-create-link-top w scope l)) w))
  (intro ha)
  (cases hg (Bool.and (Nat.beq l (:next-id w)) (scope-open-at w scope)))
  (simp only [t-create-link-top hg refuse])
  (simp [t-create-link-top hg accept] at ha))

(a/theorem well-formed-stream-rows [w :- World, owner :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (stream-rows w owner v)) true))
  (intro h)
  (simp only [stream-rows])
  (exact (well-formed-source-ins-fresh (bump (source-ins w (new-stream (:next-id w) owner v)))
           (new-link (+ (:next-id w) 1) root-scope-id (:next-id w)) (rfl)
           (well-formed-source-ins-fresh w (new-stream (:next-id w) owner v) (rfl) h))))

(a/theorem well-formed-create-stream-in-run [w :- World, r :- RunRow, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (create-stream-in-run w r v)) true))
  (intro h)
  (simp only [create-stream-in-run])
  (exact (well-formed-run-upd _ (:id r) run-tick run-tick-run-id
           (well-formed-record-basis _ r (:next-id w) (well-formed-stream-rows w (source-owner-in-run w r) v h)))))

(a/theorem well-formed-t1-create-stream [w :- World, st :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t1-create-stream w st v fresh))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t1-create-stream ht refuse]) (exact h))
  (case [some r]
    (cases ho (readopt-source w r fresh))
    (case [none]
      (cases hg (Nat.beq fresh (:next-id w)))
      (case [false] (simp only [t1-create-stream ht ho hg refuse]) (exact h))
      (case [true] (simp only [t1-create-stream ht ho hg accept]) (exact (well-formed-create-stream-in-run w r v h))))
    (case [some x]
      (cases hk (source-compatible x sk-stream v))
      (case [false] (simp only [t1-create-stream ht ho hk refuse]) (exact h))
      (case [true]
        (simp only [t1-create-stream ht ho hk accept respawn-raw])
        (exact (well-formed-run-upd _ (:id r) run-tick run-tick-run-id
                 (well-formed-comp-upd w (:of r) _ (comp-rebasis-id _) (comp-rebasis-pending _) h)))))))

(a/theorem t1-create-stream-refuse [w :- World, st :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (:accepted (t1-create-stream w st v fresh)) false) (= (:world (t1-create-stream w st v fresh)) w))
  (intro ha)
  (cases ht (tok-run w st))
  (case [none] (simp only [t1-create-stream ht refuse]))
  (case [some r]
    (cases ho (readopt-source w r fresh))
    (case [none]
      (cases hg (Nat.beq fresh (:next-id w)))
      (case [false] (simp only [t1-create-stream ht ho hg refuse]))
      (case [true] (simp [t1-create-stream ht ho hg accept] at ha)))
    (case [some x]
      (cases hk (source-compatible x sk-stream v))
      (case [false] (simp only [t1-create-stream ht ho hk refuse]))
      (case [true] (simp [t1-create-stream ht ho hk accept] at ha)))))

(a/theorem well-formed-t1-create-source [w :- World, st :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t1-create-source w st kind v fresh))) true))
  (intro h)
  (cases hk (Nat.beq kind sk-stream))
  (simp only [t1-create-source hk]) (exact (well-formed-t1-create-nonstream w st kind v fresh h))
  (simp only [t1-create-source hk]) (exact (well-formed-t1-create-stream w st v fresh h)))

(a/theorem t1-create-source-refuse [w :- World, st :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (:accepted (t1-create-source w st kind v fresh)) false) (= (:world (t1-create-source w st kind v fresh)) w))
  (intro ha)
  (cases hk (Nat.beq kind sk-stream))
  (simp only [t1-create-source hk] at ha) (simp only [t1-create-source hk]) (exact (t1-create-nonstream-refuse w st kind v fresh ha))
  (simp only [t1-create-source hk] at ha) (simp only [t1-create-source hk]) (exact (t1-create-stream-refuse w st v fresh ha)))

(a/theorem well-formed-t1-create-source-top [w :- World, scope :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t1-create-source-top w scope kind v fresh))) true))
  (intro h)
  (cases hk (Nat.beq kind sk-stream))
  (simp only [t1-create-source-top hk]) (exact (well-formed-t1-create-nonstream-top w scope kind v fresh h))
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (scope-open-at w scope)))
  (simp only [t1-create-source-top hk hg refuse]) (exact h)
  (simp only [t1-create-source-top hk hg accept]) (exact (well-formed-stream-rows w scope v h)))

(a/theorem t1-create-source-top-refuse [w :- World, scope :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (:accepted (t1-create-source-top w scope kind v fresh)) false) (= (:world (t1-create-source-top w scope kind v fresh)) w))
  (intro ha)
  (cases hk (Nat.beq kind sk-stream))
  (simp only [t1-create-source-top hk] at ha) (simp only [t1-create-source-top hk]) (exact (t1-create-nonstream-top-refuse w scope kind v fresh ha))
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (scope-open-at w scope)))
  (simp only [t1-create-source-top hk hg refuse])
  (simp [t1-create-source-top hk hg accept] at ha))

(a/theorem well-formed-link-demand-raw [w :- World, l :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (link-demand-raw w l)) true))
  (intro h)
  (simp only [link-demand-raw])
  (exact (well-formed-source-upd _ l _ (link-set-rtask-id _)
           (well-formed-task-upd _ (:next-id w) task-no-handles task-no-handles-id (well-formed-spawn-rows w root-scope-id (List.nil Nat) false h)))))

(a/theorem well-formed-t-link-demand [w :- World, l :- Nat, k :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-link-demand w l k))) true))
  (intro h)
  (cases hf (source-find w l)) (case' [some s]) (case' [none])
  (simp only [t-link-demand hf refuse]) (exact h)
  (cases hg (demand-ok w s l k))
  (simp only [t-link-demand hf hg refuse]) (exact h)
  (cases hk (Nat.beq k l))
  (case [true] (simp only [t-link-demand hf hg hk accept])
    (exact (well-formed-source-upd w l (link-set-rtask l) (link-set-rtask-id l) h)))
  (simp only [t-link-demand hf hg hk accept]) (exact (well-formed-link-demand-raw w l h)))

(a/theorem t-link-demand-refuse [w :- World, l :- Nat, k :- Nat]
  (=> (= (:accepted (t-link-demand w l k)) false) (= (:world (t-link-demand w l k)) w))
  (intro ha)
  (cases hf (source-find w l)) (case' [some s]) (case' [none])
  (simp only [t-link-demand hf refuse])
  (cases hg (demand-ok w s l k))
  (simp only [t-link-demand hf hg refuse])
  (cases hk (Nat.beq k l))
  (simp [t-link-demand hf hg hk accept] at ha)
  (simp [t-link-demand hf hg hk accept] at ha))

(a/theorem well-formed-link-next-raw [w :- World, l :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (link-next-raw w l v)) true))
  (intro h)
  (simp only [link-next-raw])
  (exact (well-formed-realize-link _ l v false _ (well-formed-source-ins-fresh w (new-link (:next-id w) root-scope-id 0) (rfl) h))))

(a/theorem well-formed-link-realize-raw [w :- World, l :- Nat, tag :- Nat, v :- Nat, n :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (link-realize-raw w l tag v n))) true))
  (intro h)
  (cases h1 (Nat.beq tag res-ok))
  (case [true]
    (cases h2 (Nat.beq n (:next-id w)))
    (case [false] (simp only [link-realize-raw h1 h2 refuse]) (exact h))
    (case [true] (simp only [link-realize-raw h1 h2 accept]) (exact (well-formed-link-next-raw w l v h))))
  (case [false]
    (cases h2 (Nat.beq n 0))
    (case [false] (simp only [link-realize-raw h1 h2 refuse]) (exact h))
    (case [true]
      (cases h3 (Nat.beq tag res-none))
      (case [true] (simp only [link-realize-raw h1 h2 h3 accept]) (exact (well-formed-realize-link w l 0 false 0 h)))
      (case [false]
        (cases h4 (Nat.beq tag res-err))
        (case [false] (simp only [link-realize-raw h1 h2 h3 h4 refuse]) (exact h))
        (case [true] (simp only [link-realize-raw h1 h2 h3 h4 accept]) (exact (well-formed-realize-link w l v true 0 h)))))))

(a/theorem link-realize-raw-refuse [w :- World, l :- Nat, tag :- Nat, v :- Nat, n :- Nat]
  (=> (= (:accepted (link-realize-raw w l tag v n)) false) (= (:world (link-realize-raw w l tag v n)) w))
  (intro ha)
  (cases h1 (Nat.beq tag res-ok))
  (case [true]
    (cases h2 (Nat.beq n (:next-id w)))
    (case [false] (simp only [link-realize-raw h1 h2 refuse]))
    (case [true] (simp [link-realize-raw h1 h2 accept] at ha)))
  (case [false]
    (cases h2 (Nat.beq n 0))
    (case [false] (simp only [link-realize-raw h1 h2 refuse]))
    (case [true]
      (cases h3 (Nat.beq tag res-none))
      (case [true] (simp [link-realize-raw h1 h2 h3 accept] at ha))
      (case [false]
        (cases h4 (Nat.beq tag res-err))
        (case [false] (simp only [link-realize-raw h1 h2 h3 h4 refuse]))
        (case [true] (simp [link-realize-raw h1 h2 h3 h4 accept] at ha))))))

(a/theorem well-formed-t-link-realize [w :- World, l :- Nat, tag :- Nat, v :- Nat, n :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-link-realize w l tag v n))) true))
  (intro h)
  (cases hf (source-find w l)) (case' [some s]) (case' [none])
  (simp only [t-link-realize hf refuse]) (exact h)
  (cases hg (link-can-realize w s tag))
  (simp only [t-link-realize hf hg refuse]) (exact h)
  (simp only [t-link-realize hf hg]) (exact (well-formed-link-realize-raw w l tag v n h)))

(a/theorem t-link-realize-refuse [w :- World, l :- Nat, tag :- Nat, v :- Nat, n :- Nat]
  (=> (= (:accepted (t-link-realize w l tag v n)) false) (= (:world (t-link-realize w l tag v n)) w))
  (intro ha)
  (cases hf (source-find w l)) (case' [some s]) (case' [none])
  (simp only [t-link-realize hf refuse])
  (cases hg (link-can-realize w s tag))
  (simp only [t-link-realize hf hg refuse])
  (simp only [t-link-realize hf hg] at ha) (simp only [t-link-realize hf hg]) (exact (link-realize-raw-refuse w l tag v n ha)))

(a/theorem well-formed-append-raw [w :- World, x :- Nat, v :- Nat, old :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (append-raw w x v old)) true))
  (intro h)
  (simp only [append-raw])
  (exact (well-formed-realize-link _ old v false _
           (well-formed-source-ins-fresh (source-upd w x (stream-set-tail (:next-id w))) (new-link (:next-id w) root-scope-id x) (rfl)
             (well-formed-source-upd w x (stream-set-tail (:next-id w)) (stream-set-tail-id _) h)))))

(a/theorem well-formed-t-append [w :- World, x :- Nat, v :- Nat, t :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-append w x v t))) true))
  (intro h)
  (cases hf (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-append hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream s) (Bool.and (Nat.beq t (:next-id w)) (link-pending w (:tail s)))))
  (simp only [t-append hf hg refuse]) (exact h)
  (simp only [t-append hf hg accept]) (exact (well-formed-append-raw w x v _ h)))

(a/theorem t-append-refuse [w :- World, x :- Nat, v :- Nat, t :- Nat]
  (=> (= (:accepted (t-append w x v t)) false) (= (:world (t-append w x v t)) w))
  (intro ha)
  (cases hf (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-append hf refuse])
  (cases hg (Bool.and (open-kind sk-stream s) (Bool.and (Nat.beq t (:next-id w)) (link-pending w (:tail s)))))
  (simp only [t-append hf hg refuse])
  (simp [t-append hf hg accept] at ha))

(a/theorem well-formed-close-raw [w :- World, x :- Nat, t :- Nat, tag :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (close-raw w x t tag v)) true))
  (intro h)
  (simp only [close-raw])
  (exact (well-formed-close-source _ x (well-formed-end-link w t _ v h))))

(a/theorem well-formed-t-close [w :- World, x :- Nat, tag :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-close w x tag v))) true))
  (intro h)
  (cases hf (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-close hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream s) (close-tag-ok tag)))
  (simp only [t-close hf hg refuse]) (exact h)
  (simp only [t-close hf hg accept]) (exact (well-formed-close-raw w x _ tag v h)))

(a/theorem t-close-refuse [w :- World, x :- Nat, tag :- Nat, v :- Nat]
  (=> (= (:accepted (t-close w x tag v)) false) (= (:world (t-close w x tag v)) w))
  (intro ha)
  (cases hf (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t-close hf refuse])
  (cases hg (Bool.and (open-kind sk-stream s) (close-tag-ok tag)))
  (simp only [t-close hf hg refuse])
  (simp [t-close hf hg accept] at ha))

(a/theorem host-await-private-refused [w :- World, d :- Nat]
  (=> (= (resource-has w d) true) (= (host-await-refused w d) true))
  (intro h)
  (simp only [host-await-refused public-await-kind-refused h Bool.or_true]))
(a/theorem arm-refused-cleanup [w :- World, st :- Nat] (=> (= (arm-refused w st) false) (= (in-cleanup w st) false))
  (intro h) (exact h))
(a/theorem take-refused-cleanup [w :- World, st :- Nat, x :- Nat] (=> (= (take-refused w st x) false) (= (in-cleanup w st) false))
  (intro h) (exact h))

(a/theorem well-formed-t8-observe [w :- World, d :- Nat, cb :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t8-observe w d cb fresh))) true))
  (intro h)
  (cases hs (source-kind-at w sk-stream d))
  (simp only [t8-observe hs]) (exact (well-formed-t8-observe-any-kind w d cb fresh h))
  (simp only [t8-observe hs refuse]) (exact h))

(a/theorem t8-observe-refuse [w :- World, d :- Nat, cb :- Nat, fresh :- Nat]
  (=> (= (:accepted (t8-observe w d cb fresh)) false) (= (:world (t8-observe w d cb fresh)) w))
  (intro ha)
  (cases hs (source-kind-at w sk-stream d))
  (simp only [t8-observe hs] at ha) (simp only [t8-observe hs]) (exact (t8-observe-any-kind-refuse w d cb fresh ha))
  (simp only [t8-observe hs refuse]))

(a/theorem well-formed-require-root-open [w :- World, b :- Bool, o :- Outcome]
  (=> (= (well-formed w) true) (= (well-formed (:world o)) true) (= (well-formed (:world (require-root-open w b o))) true))
  (intros h ho)
  (cases hg (root-open-if b w))
  (simp only [require-root-open hg refuse]) (exact h)
  (simp only [require-root-open hg]) (exact ho))

(a/theorem require-root-open-refuse [w :- World, b :- Bool, o :- Outcome]
  (=> (= (:accepted (require-root-open w b o)) false) (=> (= (:accepted o) false) (= (:world o) w)) (= (:world (require-root-open w b o)) w))
  (intros ha ho)
  (cases hg (root-open-if b w))
  (simp only [require-root-open hg refuse])
  (simp only [require-root-open hg] at ha) (simp only [require-root-open hg]) (exact (ho ha)))

(a/theorem require-root-open-l4 [w :- World, b :- Bool, o :- Outcome]
  (=> (= (:accepted o) false) (= (:accepted (require-root-open w b o)) false))
  (intro ho)
  (cases hg (root-open-if b w))
  (simp only [require-root-open hg refuse])
  (simp only [require-root-open hg]) (exact ho))

(a/theorem open-at-has [w :- World, s :- Nat] (=> (= (scope-open-at w s) true) (= (tbl-has scope-id s (:scopes w)) true))
  (intro h)
  (cases hf (scope-find w s))
  (case [none] (simp [scope-open-at hf] at h))
  (case [some sc] (exact (tbl-find-has ScopeRow scope-id s sc (:scopes w) hf))))
(a/theorem own-ok-parts [w :- World, s :- Nat]
  (=> (= (own-ok w s) true)
      (And (= (:released w) false) (And (= (Nat.beq s 2) false) (= (tbl-has scope-id s (:scopes w)) true))))
  (intro h)
  (simp only [own-ok root-scope-id Bool.and_eq_true] at h)
  (exact (And.intro (bnot-true _ (And.left h))
           (And.intro (bnot-true _ (And.left (And.right h)))
                      (open-at-has w s (And.left (And.right (And.right h))))))))
(a/theorem own-ok-nonlocal [w :- World, s :- Nat]
  (=> (= (own-ok w s) true) (= (scope-local w s) false))
  (intro h)
  (simp only [own-ok Bool.and_eq_true] at h)
  (exact (bnot-true _ (And.right (And.right (And.right h))))))
(a/theorem own-local-refused [w :- World, s :- Nat, m :- Nat]
  (=> (= (scope-local w s) true) (= (t-own w s m) (refuse w)))
  (intro h)
  (simp only [t-own own-ok h Bool.not_true Bool.and_false]))
(a/theorem well-formed-remove-empty-at [w :- World, o :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (remove-empty-at w o)) true))
  (intro h) (simp only [remove-empty-at]) (exact (well-formed-remove-if-empty w (scope-subtree w o) h)))
(a/theorem well-formed-t-own [w :- World, s :- Nat, m :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-own w s m))) true))
  (intro h)
  (cases ho (own-ok w s))
  (case [false] (simp only [t-own ho refuse]) (exact h))
  (case [true] (simp only [t-own ho accept]) (exact (well-formed-fork-ins-fresh w (ForkRow.mk (:next-id w) m s) (rfl) h))))
(a/theorem t-own-refuse [w :- World, s :- Nat, m :- Nat]
  (=> (= (:accepted (t-own w s m)) false) (= (:world (t-own w s m)) w))
  (intro ha)
  (cases ho (own-ok w s))
  (case [false] (simp only [t-own ho refuse]))
  (case [true] (simp [t-own ho accept] at ha)))
(a/theorem well-formed-t-owned-done [w :- World, s :- Nat, c :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-owned-done w s c))) true))
  (intro h)
  (cases hm (tbl-any (marker-of s c) (:forks w)))
  (case [false] (simp only [t-owned-done hm refuse]) (exact h))
  (case [true] (simp only [t-owned-done hm accept]) (exact (well-formed-remove-empty-at (fork-del w c) s (well-formed-fork-del w c h)))))
(a/theorem t-owned-done-refuse [w :- World, s :- Nat, c :- Nat]
  (=> (= (:accepted (t-owned-done w s c)) false) (= (:world (t-owned-done w s c)) w))
  (intro ha)
  (cases hm (tbl-any (marker-of s c) (:forks w)))
  (case [false] (simp only [t-owned-done hm refuse]))
  (case [true] (simp [t-owned-done hm accept] at ha)))
(a/theorem well-formed-t-drain [w :- World, ids :- (List Nat)]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-drain w ids))) true))
  (intro h)
  (cases hm (tbl-any (fork-in ids) (:forks w)))
  (case [false] (simp only [t-drain hm refuse]) (exact h))
  (case [true]
    (simp only [t-drain hm accept])
    (exact (well-formed-nat-fold remove-empty-at well-formed-remove-empty-at (owners-in ids (:forks w)) (nat-fold fork-del w ids)
             (well-formed-nat-fold fork-del well-formed-fork-del ids w h)))))
(a/theorem t-drain-refuse [w :- World, ids :- (List Nat)]
  (=> (= (:accepted (t-drain w ids)) false) (= (:world (t-drain w ids)) w))
  (intro ha)
  (cases hm (tbl-any (fork-in ids) (:forks w)))
  (case [false] (simp only [t-drain hm refuse]))
  (case [true] (simp [t-drain hm accept] at ha)))
(a/theorem run-drop-fins-id [r :- RunRow] (= (run-id (run-drop-fins r)) (run-id r)) (rfl))
(a/theorem task-final-res-tag [w :- World, k :- Nat, v :- Nat]
  (= (Nat.beq (:tag (task-final-res w k (RunResult.mk res-err v))) res-none) false)
  (cases hf (task-find w k)) (case' [some t]) (case' [none])
  (simp only [task-final-res hf res-err res-none])
  (cases ht (Nat.beq (:tag (:result t)) res-none))
  (simp only [task-final-res hf]) (rw [ht]) (exact ht)
  (simp only [task-final-res hf]) (rw [ht]))

(a/theorem well-formed-ack-if [rid :- Nat, w :- World, z :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (ack-if rid w z)) true))
  (intro h)
  (cases hu (tbl-all (no-debtor z) (:edges w)))
  (case [false] (simp only [ack-if hu]) (exact h))
  (case [true] (simp only [ack-if hu]) (exact (well-formed-ack-raw w z rid hu h))))
(a/theorem well-formed-retire-pre [w :- World, r :- RunRow]
  (=> (= (well-formed w) true) (= (well-formed (retire-pre w r)) true))
  (intro h)
  (simp only [retire-pre])
  (exact (well-formed-run-upd _ (:id r) run-drop-fins run-drop-fins-id
           (well-formed-nat-fold (ack-if (:id r)) (well-formed-ack-if (:id r)) (:resources r) _ (well-formed-cancel-acts w (:id r) h)))))
(a/theorem well-formed-retire-one [v :- Nat, w :- World, rid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (retire-one v w rid)) true))
  (intro h)
  (cases hf (run-find w rid))
  (case [none] (simp only [retire-one hf]) (exact h))
  (case [some r]
    (have hp := (well-formed-retire-pre w r h))
    (cases hf1 (run-find (retire-pre w r) rid))
    (case [none] (simp only [retire-one hf hf1]) (exact hp))
    (case [some r1]
      (cases ha (Bool.and (run-alive r1) (run-of-local (retire-pre w r) r1)))
      (case [true] (simp only [retire-one hf hf1 ha]) (exact (well-formed-complete-raw _ r1 _ _ hp)))
      (case [false] (simp only [retire-one hf hf1 ha t13-retire]) (exact (well-formed-run-cascade _ _ hp))))))
;; §4.3: the obligations of the fork-local workers, once the runs are retired
(a/theorem well-formed-oblig-local [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (oblig-local w x)) true))
  (intro h)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [oblig-local hf]) (exact h)
  (cases hl (local-worker w rx))
  (simp only [oblig-local hf hl]) (exact h)
  (simp only [oblig-local hf hl]) (exact (well-formed-oblig-raise w rx _ _ h)))
(a/theorem well-formed-oblig-locals [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (oblig-locals w)) true))
  (intro h) (simp only [oblig-locals]) (exact (well-formed-nat-fold oblig-local well-formed-oblig-local _ w h)))
(a/theorem well-formed-t28-retire-local [w :- World, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t28-retire-local w v))) true))
  (intro h)
  (cases hm (tbl-any (run-of-local w) (:runs w)))
  (case [false] (simp only [t28-retire-local hm refuse]) (exact h))
  (case [true] (simp only [t28-retire-local hm accept])
    (exact (well-formed-oblig-locals _ (well-formed-nat-fold (retire-one v) (well-formed-retire-one v) (local-order w) w h)))))
;; S4: the activation's fire clears the unborn mark and runs the owed obligations first; refused with the world unchanged
(a/theorem well-formed-act-owed [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (act-owed w)) true))
  (intro h) (simp only [act-owed])
  (exact (well-formed-nat-fold oblig-running well-formed-oblig-running _ _ (well-formed-set-owed _ _ (well-formed-set-unborn w _ h)))))
(a/theorem well-formed-t-resource-fire [w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-resource-fire w z tag v))) true))
  (intro h)
  (cases hd (act-due w z))
  (case [false] (simp only [t-resource-fire hd]) (exact (well-formed-t18-resource-fire w z tag v h)))
  (case [true]
    (cases ha (:accepted (t18-resource-fire (act-owed w) z tag v)))
    (case [false] (simp only [t-resource-fire hd ha refuse]) (exact h))
    (case [true] (simp only [t-resource-fire hd ha]) (exact (well-formed-t18-resource-fire _ z tag v (well-formed-act-owed w h))))))
(a/theorem t-resource-fire-refuse [w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (:accepted (t-resource-fire w z tag v)) false) (= (:world (t-resource-fire w z tag v)) w))
  (intro hr)
  (cases hd (act-due w z))
  (case [false] (simp only [t-resource-fire hd] at hr) (simp only [t-resource-fire hd]) (exact (t18-resource-fire-refuse w z tag v hr)))
  (case [true]
    (cases ha (:accepted (t18-resource-fire (act-owed w) z tag v)))
    (case [false] (simp only [t-resource-fire hd ha refuse]))
    (case [true] (simp only [t-resource-fire hd ha] at hr) (simp [ha] at hr))))
(a/theorem t28-retire-local-refuse [w :- World, v :- Nat]
  (=> (= (:accepted (t28-retire-local w v)) false) (= (:world (t28-retire-local w v)) w))
  (intro ha)
  (cases hm (tbl-any (run-of-local w) (:runs w)))
  (case [false] (simp only [t28-retire-local hm refuse]))
  (case [true] (simp [t28-retire-local hm accept] at ha)))
(a/theorem well-formed-t-handle-drop [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-handle-drop w x))) true))
  (intro h)
  (cases hi (inherited w x))
  (simp only [t-handle-drop hi]) (exact (well-formed-t19 w x h))
  (simp only [t-handle-drop hi refuse]) (exact h))
(a/theorem t-handle-drop-refuse [w :- World, x :- Nat]
  (=> (= (:accepted (t-handle-drop w x)) false) (= (:world (t-handle-drop w x)) w))
  (intro ha)
  (cases hi (inherited w x))
  (simp only [t-handle-drop hi] at ha) (simp only [t-handle-drop hi]) (exact (t19-refuse w x ha))
  (simp only [t-handle-drop hi refuse]))
(a/theorem well-formed-t-handle-new-own [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-handle-new-own w x))) true))
  (intro h)
  (cases hi (inherited w x))
  (simp only [t-handle-new-own hi]) (exact (well-formed-t-handle-new w x h))
  (simp only [t-handle-new-own hi refuse]) (exact h))
(a/theorem t-handle-new-own-refuse [w :- World, x :- Nat]
  (=> (= (:accepted (t-handle-new-own w x)) false) (= (:world (t-handle-new-own w x)) w))
  (intro ha)
  (cases hi (inherited w x))
  (simp only [t-handle-new-own hi] at ha) (simp only [t-handle-new-own hi]) (exact (t-handle-new-refuse w x ha))
  (simp only [t-handle-new-own hi refuse]))
;; Theorem (fork = snapshot): a handle item on an inherited row is refused
(a/theorem handle-inherited-refused [w :- World, x :- Nat]
  (=> (= (inherited w x) true)
      (And (= (:accepted (t-handle-drop w x)) false) (= (:accepted (t-handle-new-own w x)) false)))
  (intro hi) (apply And.intro)
  (simp only [t-handle-drop hi refuse])
  (simp only [t-handle-new-own hi refuse]))

;; §4.3 routers (PR 10(b))
(a/theorem well-formed-router-stream-rows [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (router-stream-rows w)) true))
  (intro h) (simp only [router-stream-rows])
  (exact (well-formed-source-upd _ (:next-id w) source-no-handles source-no-handles-id (well-formed-stream-rows w 0 0 h))))
(a/theorem well-formed-terminal-link [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (terminal-link w)) true))
  (intro h) (simp only [terminal-link])
  (exact (well-formed-source-upd _ (:next-id w) source-no-handles source-no-handles-id
           (well-formed-source-ins-fresh w (new-link (:next-id w) root-scope-id 0) (rfl) h))))
(a/theorem well-formed-router-rows [w :- World, owner :- Nat, scope :- Nat, loc :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (router-rows w owner scope loc)) true))
  (intro h) (simp only [router-rows])
  (exact (well-formed-task-upd _ (+ (:next-id w) 4) task-no-handles task-no-handles-id
           (well-formed-spawn-rows _ owner (List.nil Nat) loc
             (well-formed-terminal-link _ (well-formed-router-stream-rows _ (well-formed-router-ins _ _ (well-formed-bump w h))))))))
(a/theorem well-formed-t-router-create [w :- World, st :- Nat, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-router-create w st x))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-router-create ht refuse]) (exact h)
  (cases hx (Nat.beq x (:next-id w)))
  (simp only [t-router-create ht hx refuse]) (exact h)
  (simp only [t-router-create ht hx accept])
  (exact (well-formed-run-upd _ (:id r) run-tick run-tick-run-id
           (well-formed-record-basis _ r (+ x 4) (well-formed-router-rows w (spawn-owner w r) (router-scope w r) _ h)))))
(a/theorem t-router-create-refuse [w :- World, st :- Nat, x :- Nat]
  (=> (= (:accepted (t-router-create w st x)) false) (= (:world (t-router-create w st x)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-router-create ht refuse])
  (cases hx (Nat.beq x (:next-id w)))
  (simp only [t-router-create ht hx refuse])
  (simp [t-router-create ht hx accept] at ha))
(a/theorem well-formed-t-router-create-top [w :- World, scope :- Nat, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-router-create-top w scope x))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq x (:next-id w)) (scope-open-at w scope)))
  (simp only [t-router-create-top hg refuse]) (exact h)
  (simp only [t-router-create-top hg accept]) (exact (well-formed-router-rows w scope scope _ h)))
(a/theorem t-router-create-top-refuse [w :- World, scope :- Nat, x :- Nat]
  (=> (= (:accepted (t-router-create-top w scope x)) false) (= (:world (t-router-create-top w scope x)) w))
  (intro ha)
  (cases hg (Bool.and (Nat.beq x (:next-id w)) (scope-open-at w scope)))
  (simp only [t-router-create-top hg refuse])
  (simp [t-router-create-top hg accept] at ha))
(a/theorem well-formed-t-router-sealed [w :- World, x :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-router-sealed w x v))) true))
  (intro h)
  (cases hx (Nat.beq x (:next-id w)))
  (simp only [t-router-sealed hx refuse]) (exact h)
  (simp only [t-router-sealed hx accept])
  (exact (well-formed-end-link _ (+ x 1) true v (well-formed-terminal-link _ (well-formed-router-ins _ _ (well-formed-bump w h))))))
(a/theorem t-router-sealed-refuse [w :- World, x :- Nat, v :- Nat]
  (=> (= (:accepted (t-router-sealed w x v)) false) (= (:world (t-router-sealed w x v)) w))
  (intro ha)
  (cases hx (Nat.beq x (:next-id w)))
  (simp only [t-router-sealed hx refuse])
  (simp [t-router-sealed hx accept] at ha))
(a/theorem well-formed-reply-rows [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (reply-rows w)) true))
  (intro h) (simp only [reply-rows])
  (exact (well-formed-source-ins-fresh w (new-source (:next-id w) root-scope-id sk-deferred 0) (rfl) h)))
;; the control stream's row survives the reply's allocation (its id is below next-id); its kind is the guard's
(a/theorem source-find-reply-rows [w :- World, y :- Nat, c :- SourceRow]
  (=> (= (well-formed w) true) (= (source-find w y) (Option.some SourceRow c)) (= (source-find (reply-rows w) y) (Option.some SourceRow c)))
  (intros h hf)
  (cases hy (Nat.beq (:next-id w) y))
  (case [false]
    (simp only [source-find] at hf)
    (simp only [reply-rows bump source-find source-ins tbl-ins set-next-id set-sources tbl-find new-source source-id hy])
    (exact hf))
  (case [true]
    (have e (= (:next-id w) y)) (exact (Nat.eq_of_beq_eq_true hy))
    (have hi := (And.right (And.right (well-formed-parts w h))))
    (simp only [ids-ok ids-below all-ids tbl-all-nat-app Bool.and_eq_true] at hi)
    (have rs := (And.left (And.right (And.right (And.right (And.right (And.right (And.right hi))))))))
    (have rn := (range-not-mem _ _ rs))
    (have hm := (tbl-find-has SourceRow source-id y c (:sources w) hf))
    (rw [← nat-mem-ids] at hm) (rw [e] at rn) (rw [hm] at rn) (cases rn)))
(a/theorem open-kind-and-kind [k :- Nat, c :- SourceRow, b :- Bool]
  (=> (= (Bool.and (open-kind k c) b) true) (= (Nat.beq (:kind c) k) true))
  (intro h) (simp only [open-kind Bool.and_eq_true] at h) (exact (And.left (And.left h))))
(a/theorem well-formed-sub-enqueue [w :- World, x :- RouterRow, d :- Nat, e :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (sub-enqueue w x d e))) true))
  (intro h)
  (cases hf (source-find w (:ctl x))) (case' [some c]) (case' [none])
  (simp only [sub-enqueue hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream c) (link-pending w (:tail c))))
  (simp only [sub-enqueue hf hg refuse]) (exact h)
  (simp only [sub-enqueue hf hg accept])
  (exact (well-formed-router-upd _ (:id x) (router-enqueue-row d) (well-formed-append-raw _ (:ctl x) e (:tail c) (well-formed-reply-rows w h)))))
(a/theorem sub-enqueue-refuse [w :- World, x :- RouterRow, d :- Nat, e :- Nat]
  (=> (= (:accepted (sub-enqueue w x d e)) false) (= (:world (sub-enqueue w x d e)) w))
  (intro ha)
  (cases hf (source-find w (:ctl x))) (case' [some c]) (case' [none])
  (simp only [sub-enqueue hf refuse])
  (cases hg (Bool.and (open-kind sk-stream c) (link-pending w (:tail c))))
  (simp only [sub-enqueue hf hg refuse])
  (simp [sub-enqueue hf hg accept] at ha))
(a/theorem well-formed-sub-sealed [w :- World, v :- Nat, a :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (sub-sealed w v a)) true))
  (intro h) (simp only [sub-sealed])
  (exact (well-formed-alias-count _ _ (well-formed-settle-reply _ _ a (well-formed-reply-rows _ (well-formed-end-link _ (:next-id w) true v (well-formed-terminal-link w h)))))))
(a/theorem well-formed-router-sub-raw [w :- World, x :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (router-sub-raw w x d dec v a))) true))
  (intro h)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [router-sub-raw hf refuse]) (exact h)
  (cases h2 (Nat.beq dec 2))
  (case [true]
    (cases hd (Nat.beq d (+ (:next-id w) 1)))
    (case [false] (simp only [router-sub-raw hf h2 hd refuse]) (exact h))
    (case [true] (simp only [router-sub-raw hf h2 hd accept]) (exact (well-formed-sub-sealed w v a h))))
  (case [false]
    (cases hd (Nat.beq d (:next-id w)))
    (case [false] (simp only [router-sub-raw hf h2 hd refuse]) (exact h))
    (case [true]
      (cases h0 (Nat.beq dec 0))
      (case [true]
        (cases hs (Nat.beq (:state rx) rs-running))
        (case [false] (simp only [router-sub-raw hf h2 hd h0 hs refuse]) (exact h))
        (case [true] (simp only [router-sub-raw hf h2 hd h0 hs]) (exact (well-formed-sub-enqueue w rx d v h))))
      (case [false]
        (cases h1 (Nat.beq dec 1))
        (case [false] (simp only [router-sub-raw hf h2 hd h0 h1 refuse]) (exact h))
        (case [true]
          (cases hs (Nat.beq (:state rx) rs-running))
          (case [true] (simp only [router-sub-raw hf h2 hd h0 h1 hs refuse]) (exact h))
          (case [false] (simp only [router-sub-raw hf h2 hd h0 h1 hs accept])
            (exact (well-formed-alias-count _ (:t rx) (well-formed-settle-reply _ d v (well-formed-reply-rows w h))))))))))
(a/theorem router-sub-raw-refuse [w :- World, x :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat]
  (=> (= (:accepted (router-sub-raw w x d dec v a)) false) (= (:world (router-sub-raw w x d dec v a)) w))
  (intro ha)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [router-sub-raw hf refuse])
  (cases h2 (Nat.beq dec 2))
  (case [true]
    (cases hd (Nat.beq d (+ (:next-id w) 1)))
    (case [false] (simp only [router-sub-raw hf h2 hd refuse]))
    (case [true] (simp [router-sub-raw hf h2 hd accept] at ha)))
  (case [false]
    (cases hd (Nat.beq d (:next-id w)))
    (case [false] (simp only [router-sub-raw hf h2 hd refuse]))
    (case [true]
      (cases h0 (Nat.beq dec 0))
      (case [true]
        (cases hs (Nat.beq (:state rx) rs-running))
        (case [false] (simp only [router-sub-raw hf h2 hd h0 hs refuse]))
        (case [true] (simp only [router-sub-raw hf h2 hd h0 hs] at ha) (simp only [router-sub-raw hf h2 hd h0 hs])
          (exact (sub-enqueue-refuse w rx d v ha))))
      (case [false]
        (cases h1 (Nat.beq dec 1))
        (case [false] (simp only [router-sub-raw hf h2 hd h0 h1 refuse]))
        (case [true]
          (cases hs (Nat.beq (:state rx) rs-running))
          (case [true] (simp only [router-sub-raw hf h2 hd h0 h1 hs refuse]))
          (case [false] (simp [router-sub-raw hf h2 hd h0 h1 hs accept] at ha)))))))
(a/theorem well-formed-tick-if [o :- Outcome, rid :- Nat]
  (=> (= (well-formed (:world o)) true) (= (well-formed (:world (tick-if o rid))) true))
  (intro h)
  (cases ha (:accepted o))
  (simp only [tick-if ha]) (exact h)
  (simp only [tick-if ha accept]) (exact (well-formed-run-upd _ rid run-tick run-tick-run-id h)))
(a/theorem well-formed-t-router-sub [w :- World, st :- Nat, x :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-router-sub w st x d dec v a))) true))
  (intro h)
  (cases h0 (Nat.beq st 0))
  (case [true] (simp only [t-router-sub h0]) (exact (well-formed-router-sub-raw w x d dec v a h)))
  (case [false]
    (cases ht (tok-run w st)) (case' [some r]) (case' [none])
    (simp only [t-router-sub h0 ht refuse]) (exact h)
    (simp only [t-router-sub h0 ht]) (exact (well-formed-tick-if _ (:id r) (well-formed-router-sub-raw w x d dec v a h)))))
(a/theorem t-router-sub-refuse [w :- World, st :- Nat, x :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat]
  (=> (= (:accepted (t-router-sub w st x d dec v a)) false) (= (:world (t-router-sub w st x d dec v a)) w))
  (intro ha)
  (cases h0 (Nat.beq st 0))
  (case [true] (simp only [t-router-sub h0] at ha) (simp only [t-router-sub h0]) (exact (router-sub-raw-refuse w x d dec v a ha)))
  (case [false]
    (cases ht (tok-run w st)) (case' [some r]) (case' [none])
    (simp only [t-router-sub h0 ht refuse])
    (cases hb (:accepted (router-sub-raw w x d dec v a)))
    (case [false] (simp only [t-router-sub h0 ht tick-if hb]) (exact (router-sub-raw-refuse w x d dec v a hb)))
    (case [true] (simp [t-router-sub h0 ht tick-if hb accept] at ha))))
(a/theorem well-formed-t-router-serve [w :- World, x :- Nat, d :- Nat, s :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-router-serve w x d s v))) true))
  (intro h)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [t-router-serve hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.and (Nat.beq d (pending-head rx)) (Nat.blt 0 d))))
  (simp only [t-router-serve hf hg refuse]) (exact h)
  (cases hs (Nat.beq s (:next-id w)))
  (case [true] (simp only [t-router-serve hf hg hs accept])
    (exact (well-formed-settle-reply _ d v (well-formed-router-stream-rows _ (well-formed-router-upd w x (router-served-row s true) h)))))
  (case [false]
    (cases hm (reach-mem s (:streams rx)))
    (case [false] (simp only [t-router-serve hf hg hs hm refuse]) (exact h))
    (case [true] (simp only [t-router-serve hf hg hs hm accept])
      (exact (well-formed-router-upd _ x (router-served-row s false) (well-formed-settle-reply w d v h))))))
(a/theorem t-router-serve-refuse [w :- World, x :- Nat, d :- Nat, s :- Nat, v :- Nat]
  (=> (= (:accepted (t-router-serve w x d s v)) false) (= (:world (t-router-serve w x d s v)) w))
  (intro ha)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [t-router-serve hf refuse])
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.and (Nat.beq d (pending-head rx)) (Nat.blt 0 d))))
  (simp only [t-router-serve hf hg refuse])
  (cases hs (Nat.beq s (:next-id w)))
  (case [true] (simp [t-router-serve hf hg hs accept] at ha))
  (case [false]
    (cases hm (reach-mem s (:streams rx)))
    (case [false] (simp only [t-router-serve hf hg hs hm refuse]))
    (case [true] (simp [t-router-serve hf hg hs hm accept] at ha))))
(a/theorem well-formed-t-router-stage [w :- World, x :- Nat, tag :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-router-stage w x tag v))) true))
  (intro h)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [t-router-stage hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.or (Nat.beq tag rs-ended) (Nat.beq tag rs-failed))))
  (simp only [t-router-stage hf hg refuse]) (exact h)
  (simp only [t-router-stage hf hg accept]) (exact (well-formed-router-upd w x (router-stage-row tag v) h)))
(a/theorem t-router-stage-refuse [w :- World, x :- Nat, tag :- Nat, v :- Nat]
  (=> (= (:accepted (t-router-stage w x tag v)) false) (= (:world (t-router-stage w x tag v)) w))
  (intro ha)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [t-router-stage hf refuse])
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.or (Nat.beq tag rs-ended) (Nat.beq tag rs-failed))))
  (simp only [t-router-stage hf hg refuse])
  (simp [t-router-stage hf hg accept] at ha))
(a/theorem well-formed-t-router-ev [w :- World, x :- Nat, as :- (List Nat)]
  (=> (= (well-formed w) true) (= (well-formed (:world (t-router-ev w x as))) true))
  (intro h) (cases hr (:released w))
  (simp only [t-router-ev hr accept]) (exact (well-formed-set-ev w _ h))
  (simp only [t-router-ev hr refuse]) (exact h))
(a/theorem t-router-ev-refuse [w :- World, x :- Nat, as :- (List Nat)]
  (=> (= (:accepted (t-router-ev w x as)) false) (= (:world (t-router-ev w x as)) w))
  (intro ha) (cases hr (:released w))
  (simp [t-router-ev hr accept] at ha)
  (simp only [t-router-ev hr refuse]))

(a/theorem well-formed-transition [w :- World, it :- Item]
  (=> (= (well-formed w) true) (= (well-formed (:world (transition w it))) true))
  (intro h)
  (cases it)
  (all_goals (simp only [transition]))
  (rename_i st kind v fresh) (cases hc (create-in-scope-refused w st))
  (simp only [hc]) (exact (well-formed-require-root-open w _ _ h (well-formed-t1-create-source w st kind v fresh h)))
  (simp only [hc refuse]) (exact h)
  (rename_i scope kind v fresh) (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-require-root-open w _ _ h (well-formed-t1-create-source-top w scope kind v fresh h)))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t2-write w _ _ h))
  (rename_i st x k fresh) (cases hc (in-cleanup w st))
  (simp only [hc]) (exact (well-formed-t7-track w _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (rename_i d cb fresh) (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-t8-observe w _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t8-unobserve w _ h))
  (exact (well-formed-t9-fire w _ _ _ h))
  (exact (well-formed-t15-resource-ack w _ h))
  (rename_i st kind k fresh) (cases hc (arm-refused w st))
  (simp only [hc]) (exact (well-formed-t17-arm w _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t-resource-fire w _ _ _ h))
  (exact (well-formed-t-handle-drop w _ h))
  (rename_i x) (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-t20-pin w _ h))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t20-unpin w _ h))
  (rename_i st c i b) (cases hc (create-refused w st))
  (simp only [hc]) (exact (well-formed-t3-create w _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-t3-create-top w _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (rename_i st b fresh ins loc) (cases hc (create-in-scope-refused w st))
  (simp only [hc]) (cases hl (spawn-local-refused w st loc))
  (simp only [hl]) (exact (well-formed-t4-spawn w _ _ _ _ _ h))
  (simp only [hl refuse]) (exact h)
  (simp only [hc refuse]) (exact h)
  (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-t4-spawn-top w _ _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t5-start w _ _ h))
  (rename_i st ds m k fresh mine) (cases hc (await-refused w st ds m))
  (simp only [hc]) (exact (well-formed-t6-await w _ _ _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t11-dispatch w _ _ h))
  (rename_i st tag v chg) (cases hc (complete-refused w st tag))
  (simp only [hc]) (exact (well-formed-t12-complete w _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t-schedule w _ h))
  (rename_i d fresh) (cases hc (host-await-refused w d))
  (simp only [hc]) (exact (well-formed-t22-host-await w _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t22-host-unawait w _ h))
  (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-t-handle-new-own w _ h))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t-deliver w _ _ h))
  (exact (well-formed-t-post w _ _ h))
  (rename_i st x k fresh) (cases hc (take-refused w st x))
  (simp only [hc]) (exact (well-formed-t-take w _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t-release w _ h))
  (exact (well-formed-t-finalize w _ h))
  (exact (well-formed-t14-host-cancel w _ h))
  (exact (well-formed-t21-release-world w h))
  (exact (well-formed-t-open-scope w _ _ h))
  (exact (well-formed-t-close-scope w _ h))
  (rename_i k s) (cases hc (detach-local-refused w k s))
  (simp only [hc]) (exact (well-formed-t-detach w _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t-finally-enter w _ h))
  (exact (well-formed-t-finally-exit w _ h))
  (exact (well-formed-t-slice-exit w _ h))
  (rename_i st l) (cases hc (create-refused w st))
  (simp only [hc]) (exact (well-formed-require-root-open w _ _ h (well-formed-t-create-link w st l h)))
  (simp only [hc refuse]) (exact h)
  (rename_i sc l) (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-require-root-open w _ _ h (well-formed-t-create-link-top w sc l h)))
  (simp only [hc refuse]) (exact h)
  (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-t-link-demand w _ _ h))
  (simp only [hc refuse]) (exact h)
  (rename_i l tag v n) (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-require-root-open w _ _ h (well-formed-t-link-realize w l tag v n h)))
  (simp only [hc refuse]) (exact h)
  (rename_i x v t) (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-require-root-open w _ _ h (well-formed-t-append w x v t h)))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t-close w _ _ _ h))
  (exact (well-formed-t-finally-leave w _ h))
  (exact (well-formed-t-own w _ _ h))
  (exact (well-formed-t-owned-done w _ _ h))
  (exact (well-formed-t-drain w _ h))
  (exact (well-formed-t28-retire-local w _ h))
  (exact (well-formed-t-reject w _ _ h))
  (exact (well-formed-t27-rerun w _ h))
  (exact (well-formed-t-inherit w _ h))
  (rename_i st x) (cases hc (create-in-scope-refused w st))
  (simp only [hc]) (exact (well-formed-require-root-open w _ _ h (well-formed-t-router-create w st x h)))
  (simp only [hc refuse]) (exact h)
  (rename_i sc x) (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-require-root-open w _ _ h (well-formed-t-router-create-top w sc x h)))
  (simp only [hc refuse]) (exact h)
  (rename_i sc x v) (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-require-root-open w _ _ h (well-formed-t-router-sealed w x v h)))
  (simp only [hc refuse]) (exact h)
  (rename_i st x d dec v a) (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-require-root-open w _ _ h (well-formed-t-router-sub w st x d dec v a h)))
  (simp only [hc refuse]) (exact h)
  (rename_i x d s v) (cases hc (world-released w))
  (simp only [hc]) (exact (well-formed-require-root-open w _ _ h (well-formed-t-router-serve w x d s v h)))
  (simp only [hc refuse]) (exact h)
  (exact (well-formed-t-router-stage w _ _ _ h))
  (exact (well-formed-t-router-ev w _ _ h)))

(a/theorem transition-refuse [w :- World, it :- Item]
  (=> (= (:accepted (transition w it)) false) (= (:world (transition w it)) w))
  (intro ha)
  (cases it)
  (all_goals (simp only [transition] at ha))
  (all_goals (simp only [transition]))
  (rename_i st kind v fresh) (cases hc (create-in-scope-refused w st))
  (simp only [hc] at ha) (simp only [hc]) (exact (require-root-open-refuse w _ _ ha (t1-create-source-refuse w st kind v fresh)))
  (simp only [hc refuse])
  (rename_i scope kind v fresh) (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (require-root-open-refuse w _ _ ha (t1-create-source-top-refuse w scope kind v fresh)))
  (simp only [hc refuse])
  (exact (t2-write-refuse w _ _ ha))
  (rename_i st x k fresh) (cases hc (in-cleanup w st))
  (simp only [hc] at ha) (simp only [hc]) (exact (t7-track-refuse w _ _ _ _ ha))
  (simp only [hc refuse])
  (rename_i d cb fresh) (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (t8-observe-refuse w _ _ _ ha))
  (simp only [hc refuse])
  (exact (t8-unobserve-refuse w _ ha))
  (exact (t9-fire-refuse w _ _ _ ha))
  (exact (t15-resource-ack-refuse w _ ha))
  (rename_i st kind k fresh) (cases hc (arm-refused w st))
  (simp only [hc] at ha) (simp only [hc]) (exact (t17-arm-refuse w _ _ _ _ ha))
  (simp only [hc refuse])
  (exact (t-resource-fire-refuse w _ _ _ ha))
  (exact (t-handle-drop-refuse w _ ha))
  (rename_i x) (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (t20-pin-refuse w _ ha))
  (simp only [hc refuse])
  (exact (t20-unpin-refuse w _ ha))
  (rename_i st c i b) (cases hc (create-refused w st))
  (simp only [hc] at ha) (simp only [hc]) (exact (t3-create-refuse w _ _ _ _ ha))
  (simp only [hc refuse])
  (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (t3-create-top-refuse w _ _ _ _ ha))
  (simp only [hc refuse])
  (rename_i st b fresh ins loc) (cases hc (create-in-scope-refused w st))
  (simp only [hc] at ha) (simp only [hc]) (cases hl (spawn-local-refused w st loc))
  (simp only [hl] at ha) (simp only [hl]) (exact (t4-spawn-refuse w _ _ _ _ _ ha))
  (simp only [hl refuse])
  (simp only [hc refuse])
  (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (t4-spawn-top-refuse w _ _ _ _ _ ha))
  (simp only [hc refuse])
  (exact (t5-start-refuse w _ _ ha))
  (rename_i st ds m k fresh mine) (cases hc (await-refused w st ds m))
  (simp only [hc] at ha) (simp only [hc]) (exact (t6-await-refuse w _ _ _ _ _ _ ha))
  (simp only [hc refuse])
  (exact (t11-dispatch-refuse w _ _ ha))
  (rename_i st tag v chg) (cases hc (complete-refused w st tag))
  (simp only [hc] at ha) (simp only [hc]) (exact (t12-complete-refuse w _ _ _ _ ha))
  (simp only [hc refuse])
  (exact (t-schedule-refuse w _ ha))
  (rename_i d fresh) (cases hc (host-await-refused w d))
  (simp only [hc] at ha) (simp only [hc]) (exact (t22-host-await-refuse w _ _ ha))
  (simp only [hc refuse])
  (exact (t22-host-unawait-refuse w _ ha))
  (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (t-handle-new-own-refuse w _ ha))
  (simp only [hc refuse])
  (exact (t-deliver-refuse w _ _ ha))
  (exact (t-post-refuse w _ _ ha))
  (rename_i st x k fresh) (cases hc (take-refused w st x))
  (simp only [hc] at ha) (simp only [hc]) (exact (t-take-refuse w _ _ _ _ ha))
  (simp only [hc refuse])
  (exact (t-release-refuse w _ ha))
  (exact (t-finalize-refuse w _ ha))
  (exact (t14-host-cancel-refuse w _ ha))
  (exact (t21-release-world-refuse w ha))
  (exact (t-open-scope-refuse w _ _ ha))
  (exact (t-close-scope-refuse w _ ha))
  (rename_i k s) (cases hc (detach-local-refused w k s))
  (simp only [hc] at ha) (simp only [hc]) (exact (t-detach-refuse w _ _ ha))
  (simp only [hc refuse])
  (exact (t-finally-enter-refuse w _ ha))
  (exact (t-finally-exit-refuse w _ ha))
  (exact (t-slice-exit-refuse w _ ha))
  (rename_i st l) (cases hc (create-refused w st))
  (simp only [hc] at ha) (simp only [hc]) (exact (require-root-open-refuse w _ _ ha (t-create-link-refuse w st l)))
  (simp only [hc refuse])
  (rename_i sc l) (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (require-root-open-refuse w _ _ ha (t-create-link-top-refuse w sc l)))
  (simp only [hc refuse])
  (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (t-link-demand-refuse w _ _ ha))
  (simp only [hc refuse])
  (rename_i l tag v n) (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (require-root-open-refuse w _ _ ha (t-link-realize-refuse w l tag v n)))
  (simp only [hc refuse])
  (rename_i x v t) (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (require-root-open-refuse w _ _ ha (t-append-refuse w x v t)))
  (simp only [hc refuse])
  (exact (t-close-refuse w _ _ _ ha))
  (exact (t-finally-leave-refuse w _ ha))
  (exact (t-own-refuse w _ _ ha))
  (exact (t-owned-done-refuse w _ _ ha))
  (exact (t-drain-refuse w _ ha))
  (exact (t28-retire-local-refuse w _ ha))
  (exact (t-reject-refuse w _ _ ha))
  (exact (t27-rerun-refuse w _ ha))
  (exact (t-inherit-refuse w _ ha))
  (rename_i st x) (cases hc (create-in-scope-refused w st))
  (simp only [hc] at ha) (simp only [hc]) (exact (require-root-open-refuse w _ _ ha (t-router-create-refuse w st x)))
  (simp only [hc refuse])
  (rename_i sc x) (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (require-root-open-refuse w _ _ ha (t-router-create-top-refuse w sc x)))
  (simp only [hc refuse])
  (rename_i sc x v) (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (require-root-open-refuse w _ _ ha (t-router-sealed-refuse w x v)))
  (simp only [hc refuse])
  (rename_i st x d dec v a) (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (require-root-open-refuse w _ _ ha (t-router-sub-refuse w st x d dec v a)))
  (simp only [hc refuse])
  (rename_i x d s v) (cases hc (world-released w))
  (simp only [hc] at ha) (simp only [hc]) (exact (require-root-open-refuse w _ _ ha (t-router-serve-refuse w x d s v)))
  (simp only [hc refuse])
  (exact (t-router-stage-refuse w _ _ _ ha))
  (exact (t-router-ev-refuse w _ _ ha)))

(a/theorem well-formed-cancel-losers [w0 :- World, w1 :- World]
  (=> (= (well-formed w1) true) (= (well-formed (cancel-losers w0 w1)) true))
  (intro h) (exact (well-formed-run-cascade w1 _ h)))

;; a non-host item is never shut
(a/theorem host-guarded-transition-non-host [w :- World, it :- Item]
  (=> (= (host-item it) false) (= (host-guarded-transition w it) (transition w it)))
  (intro h)
  (cases hs (host-item-refused w it))
  (simp only [host-guarded-transition hs])
  (simp [host-item-refused h] at hs))

(a/theorem well-formed-host-guarded-transition [w :- World, it :- Item]
  (=> (= (well-formed w) true) (= (well-formed (:world (host-guarded-transition w it))) true))
  (intro h)
  (cases hs (host-item-refused w it))
  (simp only [host-guarded-transition hs]) (exact (well-formed-transition w it h))
  (simp only [host-guarded-transition hs refuse]) (exact h))

(a/theorem host-guarded-transition-refuse [w :- World, it :- Item]
  (=> (= (:accepted (host-guarded-transition w it)) false) (= (:world (host-guarded-transition w it)) w))
  (intro ha)
  (cases hs (host-item-refused w it))
  (simp only [host-guarded-transition hs] at ha) (simp only [host-guarded-transition hs]) (exact (transition-refuse w it ha))
  (simp only [host-guarded-transition hs refuse]))

(a/theorem well-formed-raw [w :- World, it :- Item]
  (=> (= (well-formed w) true) (= (well-formed (:world (raw w it))) true))
  (intro h)
  (have h0 := (well-formed-host-guarded-transition w it h))
  (cases ha (:accepted (host-guarded-transition w it)))
  (simp only [raw then-cancel-losers ha]) (exact h0)
  (simp only [raw then-cancel-losers ha accept]) (exact (well-formed-cancel-losers w _ h0)))

(a/theorem raw-refuse [w :- World, it :- Item]
  (=> (= (:accepted (raw w it)) false) (= (:world (raw w it)) w))
  (intro ha)
  (cases h0 (:accepted (host-guarded-transition w it)))
  (simp only [raw then-cancel-losers h0]) (exact (host-guarded-transition-refuse w it h0))
  (simp [raw then-cancel-losers h0 accept] at ha))

;; Z#10 / L4: an invalid token is a refusal
(a/theorem transition-l4 [w :- World, it :- Item]
  (=> (= (raw-token-ok w it) false) (= (:accepted (transition w it)) false))
  (intro hg)
  (simp only [raw-token-ok] at hg)
  (cases it)
  (rename_i st kind v fresh) (cases hc (create-in-scope-refused w st))
  (simp only [transition hc]) (apply require-root-open-l4)
  (simp only [t1-create-source t1-create-stream t1-create-nonstream (run-tok-none w _ hg) refuse ite_self])
  (simp only [transition hc refuse])
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp only [transition in-cleanup opt-test t7-track (run-tok-none w _ hg) refuse])
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp only [item-token-ok] at hg) (simp only [transition t9-fire t9-fire-ok hg Bool.false_and refuse])
  (simp only [item-token-ok] at hg) (simp only [transition t15-resource-ack hg refuse])
  (simp only [transition arm-refused in-cleanup opt-test t17-arm (run-tok-none w _ hg) refuse Bool.or_false])
  (simp only [transition t-resource-fire act-due t18-resource-fire (res-tok-none w _ hg) refuse Bool.and_false])
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (cases hrs (world-released w))
  (simp only [transition create-refused in-cleanup hrs opt-test t3-create (run-tok-none w _ hg) refuse Bool.or_false Bool.or_true Bool.false_or ite_self])
  (simp only [transition create-refused in-cleanup hrs opt-test t3-create (run-tok-none w _ hg) refuse Bool.or_false Bool.or_true Bool.false_or ite_self])
  (simp [item-token-ok] at hg)
  (cases hrs (world-released w))
  (simp only [transition create-in-scope-refused in-cleanup cur-closed hrs opt-test spawn-local-refused t4-spawn (run-tok-none w _ hg) refuse Bool.or_false Bool.or_true Bool.false_or Bool.and_false ite_self])
  (simp only [transition create-in-scope-refused in-cleanup cur-closed hrs opt-test spawn-local-refused t4-spawn (run-tok-none w _ hg) refuse Bool.or_false Bool.or_true Bool.false_or Bool.and_false ite_self])
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (rename_i st ds m k fresh mine) (cases hc (await-refused w st ds m))
  (simp only [transition hc t6-await (run-tok-none w _ hg) refuse])
  (simp only [transition hc refuse])
  (simp [item-token-ok] at hg)
  (simp only [transition complete-refused fins-open opt-test t12-complete (run-tok-none w _ hg) refuse ite_self])
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp only [transition take-refused in-cleanup opt-test t-take (run-tok-none w _ hg) refuse Bool.false_and Bool.or_false])
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp only [transition t-open-scope (run-tok-none w _ hg) refuse])
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp only [transition t-finally-enter (run-tok-none w _ hg) refuse])
  (simp only [transition t-finally-exit (run-tok-none w _ hg) refuse])
  (simp [item-token-ok] at hg)
  (rename_i st l) (cases hc (create-refused w st))
  (simp only [transition hc]) (apply require-root-open-l4)
  (simp only [t-create-link (run-tok-none w _ hg) refuse])
  (simp only [transition hc refuse])
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp only [transition t-finally-leave (run-tok-none w _ hg) refuse])
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp only [transition t-reject (run-tok-none w _ hg) refuse])
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (rename_i st x) (cases hc (create-in-scope-refused w st))
  (simp only [transition hc]) (apply require-root-open-l4)
  (simp only [t-router-create (run-tok-none w _ hg) refuse])
  (simp only [transition hc refuse])
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (rename_i st x d dec v a) (cases h0 (Nat.beq st 0))
  (simp only [item-token-ok h0] at hg)
  (cases hrs (world-released w))
  (simp only [transition hrs]) (apply require-root-open-l4)
  (simp only [t-router-sub h0 (run-tok-none w _ hg) refuse])
  (simp only [transition hrs refuse])
  (simp [item-token-ok h0] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg)
  (simp [item-token-ok] at hg))

(a/theorem raw-l4 [w :- World, it :- Item]
  (=> (= (raw-token-ok w it) false) (= (:accepted (raw w it)) false))
  (intro hg)
  (have h0 := (transition-l4 w it hg))
  (have h1 (= (:accepted (host-guarded-transition w it)) false))
  (cases hs (host-item-refused w it))
  (simp only [host-guarded-transition hs]) (exact h0)
  (simp only [host-guarded-transition hs refuse])
  (simp only [raw then-cancel-losers h1]))

(a/theorem outcome-eta [o :- Outcome] (= o (Outcome.mk (:world o) (:accepted o)))
  (cases o) (rfl))

(a/theorem step-refuse [w :- World, it :- Item]
  (=> (= (:accepted (raw w it)) false) (= (world-step w it) (refuse w)))
  (intro ha)
  (have ho := (outcome-eta (raw w it)))
  (rw [(raw-refuse w it ha)] at ho)
  (rw [ha] at ho)
  (simp only [world-step then-rule-r ha refuse])
  (exact ho))

;; L4 for the step: an invalid token is a refusal and leaves the world unchanged
(a/theorem step-l4 [w :- World, it :- Item]
  (=> (= (raw-token-ok w it) false) (= (world-step w it) (refuse w)))
  (intro hg) (exact (step-refuse w it (raw-l4 w it hg))))

(a/theorem step-accepted [w :- World, it :- Item]
  (=> (= (:accepted (raw w it)) true) (= (:world (world-step w it)) (rule-r (:world (raw w it)))))
  (intro ha) (simp only [world-step then-rule-r ha accept]))



(a/theorem step-well-formed [w :- World, it :- Item]
  (=> (= (well-formed w) true) (= (rule-r-safe (:world (raw w it))) true)
      (= (well-formed (:world (world-step w it))) true))
  (intros h hs)
  (cases ha (:accepted (raw w it)))
  (have e1 := (step-refuse w it ha)) (simp only [e1 refuse]) (exact h)
  (have e2 := (step-accepted w it ha)) (rw [e2])
  (exact (well-formed-rule-r (:world (raw w it)) (well-formed-raw w it h) hs)))


;; I3 after the step: every row is live, storage, in a cleanup entry or admitted
(a/theorem step-i3 [w :- World, it :- Item]
  (=> (= (:accepted (raw w it)) true)
      (= (live-converged (normalize (rule-r-last-input (:world (raw w it))))) true)
      (= (live-converged (rule-r (:world (raw w it)))) true)
      (= (tbl-all (keep-fn (:world (world-step w it))) (all-ids (:world (world-step w it)))) true))
  (intros ha hc hc2)
  (rw [(step-accepted w it ha)])
  (exact (rule-r-i3-step (:world (raw w it)) hc hc2)))

;; the step's world is normalized (no non-done run, no non-idle computation outside live)
(a/theorem step-normalized [w :- World, it :- Item]
  (=> (= (:accepted (raw w it)) true)
      (= (live-converged (normalize (rule-r-last-input (:world (raw w it))))) true)
      (= (live-converged (rule-r (:world (raw w it)))) true)
      (= (normalized (normalize (rule-r-last-input (:world (raw w it))))) true)
      (= (normalized (:world (world-step w it))) true))
  (intros ha hc hc2 hn)
  (rw [(step-accepted w it ha)])
  (exact (rule-r-normalized (:world (raw w it)) hc hc2 hn)))

;; I4 after the step: every active or parked run is in live(W)
(a/theorem step-i4 [w :- World, it :- Item, r :- RunRow]
  (=> (= (:accepted (raw w it)) true)
      (= (live-converged (normalize (rule-r-last-input (:world (raw w it))))) true)
      (= (live-converged (rule-r (:world (raw w it)))) true)
      (= (normalized (normalize (rule-r-last-input (:world (raw w it))))) true)
      (List.Mem r (:runs (:world (world-step w it))))
      (= (run-alive r) true)
      (= (in-live (:world (world-step w it)) (:id r)) true))
  (intros ha hc hc2 hn hm hr)
  (exact (normalized-runs (:world (world-step w it)) r (step-normalized w it ha hc hc2 hn) hm hr)))

;; ---- P1 (spindel.retain/live-converged-all): the live worklist always converges, so the
;; step theorems hold without their live-converged hypotheses

;; I3 after every accepted step
(a/theorem step-i3-total [w :- World, it :- Item]
  (=> (= (:accepted (raw w it)) true)
      (= (tbl-all (keep-fn (:world (world-step w it))) (all-ids (:world (world-step w it)))) true))
  (intro ha)
  (exact (step-i3 w it ha (live-converged-all _) (live-converged-all _))))

(a/theorem step-normalized-total [w :- World, it :- Item]
  (=> (= (:accepted (raw w it)) true)
      (= (normalized (normalize (rule-r-last-input (:world (raw w it))))) true)
      (= (normalized (:world (world-step w it))) true))
  (intros ha hn)
  (exact (step-normalized w it ha (live-converged-all _) (live-converged-all _) hn)))

;; I4 after every accepted step whose normalization reports `normalized`
(a/theorem step-i4-total [w :- World, it :- Item, r :- RunRow]
  (=> (= (:accepted (raw w it)) true)
      (= (normalized (normalize (rule-r-last-input (:world (raw w it))))) true)
      (List.Mem r (:runs (:world (world-step w it))))
      (= (run-alive r) true)
      (= (in-live (:world (world-step w it)) (:id r)) true))
  (intros ha hn hm hr)
  (exact (step-i4 w it r ha (live-converged-all _) (live-converged-all _) hn hm hr)))

(a/theorem run-boundary-id [b :- LexicalBoundary, held :- Bool, index :- Nat, r :- RunRow]
  (= (run-id (run-boundary b held index r)) (run-id r)) (rfl))
