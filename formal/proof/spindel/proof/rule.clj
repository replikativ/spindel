(ns ^:ansatz/lean spindel.proof.rule
  "The theorems about spindel.rule, whose definitions stay in spindel.rule
  (which loads no proof)."
  (:require [ansatz.core :as a]
            [spindel.rule :refer :all]
            [spindel.state :refer :all]
            [spindel.proof.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.proof.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.proof.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.proof.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.proof.step :refer :all]))

(a/theorem resync-exact [es :- (List EdgeRow), cs :- (List CompRow)]
  (= (tbl-all (comp-exact es) (comps-resync es cs)) true)
  (induction cs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [comps-resync tbl-all])
  (simp [comps-resync tbl-all ih comp-exact comp-resync comp-set-pending Nat.beq_refl]))

(a/theorem resync-ids [es :- (List EdgeRow), cs :- (List CompRow)]
  (= (tbl-ids comp-id (comps-resync es cs)) (tbl-ids comp-id cs))
  (induction cs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [comps-resync tbl-ids])
  (simp [comps-resync tbl-ids ih comp-id comp-resync comp-set-pending]))

(a/theorem resync-has [es :- (List EdgeRow), cs :- (List CompRow), y :- Nat]
  (= (tbl-has comp-id y (comps-resync es cs)) (tbl-has comp-id y cs))
  (induction cs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [comps-resync tbl-has])
  (simp [comps-resync tbl-has ih comp-id comp-resync comp-set-pending]))

(a/theorem edge-ok-resync [es :- (List EdgeRow), cs :- (List CompRow), ts :- (List TaskRow),
                           xs :- (List SourceRow), as :- (List ActRow), rs :- (List ResRow), e :- EdgeRow]
  (= (edge-ok (comps-resync es cs) ts xs as rs e) (edge-ok cs ts xs as rs e))
  (simp only [edge-ok cred-ok deb-ok resync-has]))

(a/theorem drop-edges-ids-ok [w :- World, p :- (=> EdgeRow Bool)]
  (= (ids-ok (drop-edges w p)) (ids-ok (set-edges w (tbl-filter p (:edges w)))))
  (simp only [ids-ok ids-unique ids-below all-ids drop-edges set-comps set-edges resync-ids]))

(a/theorem well-formed-drop-edges [w :- World, p :- (=> EdgeRow Bool)]
  (=> (= (well-formed w) true) (= (well-formed (drop-edges w p)) true))
  (intro h)
  (have hs (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (exact (well-formed-parts w h))
  (have h1 (= (pending-exact (drop-edges w p)) true))
  (simp only [pending-exact pending-exact-in drop-edges set-comps set-edges])
  (exact (resync-exact (tbl-filter p (:edges w)) (:comps w)))
  (have h2 (= (edges-ref-ok (drop-edges w p)) true))
  (have hr (= (edges-ref-ok w) true)) (exact (And.left (And.right hs)))
  (simp only [edges-ref-ok edges-ref-ok-in] at hr)
  (simp only [edges-ref-ok edges-ref-ok-in drop-edges set-comps set-edges
              (tbl-all-congr EdgeRow (edge-ok (comps-resync (tbl-filter p (:edges w)) (:comps w)) (:tasks w) (:sources w) (:acts w) (:res w))
                (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w))
                (edge-ok-resync (tbl-filter p (:edges w)) (:comps w) (:tasks w) (:sources w) (:acts w) (:res w))
                (tbl-filter p (:edges w)))])
  (exact (tbl-all-filter EdgeRow (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w)) p (:edges w) hr))
  (have h3 (= (ids-ok (drop-edges w p)) true))
  (rw [drop-edges-ids-ok])
  (exact (edge-filter-ids-ok w p (And.right (And.right hs))))
  (exact (well-formed-intro (drop-edges w p) h1 h2 h3)))

;; after dropping every edge that names x, no edge names x
(a/theorem drop-edges-avoids [w :- World, x :- Nat]
  (= (unreferenced (drop-edges w (edge-avoids x)) x) true)
  (simp only [unreferenced drop-edges set-comps set-edges])
  (exact (tbl-all-filter-self EdgeRow (edge-avoids x) (:edges w))))

;; deleting a computation no edge names
(a/theorem well-formed-comp-del-unref [w :- World, x :- Nat]
  (=> (= (unreferenced w x) true) (= (well-formed w) true) (= (well-formed (comp-del w x)) true))
  (intros hu h)
  (have hs (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (exact (well-formed-parts w h))
  (exact (well-formed-intro (comp-del w x) (pending-exact-comp-del w x (And.left hs))
           (comp-del-edges-ref-ok w x hu (And.left (And.right hs)))
           (comp-del-ids-ok w x (And.right (And.right hs))))))

(a/theorem well-formed-scope-del [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (scope-del w x)) true))
  (intro h)
  (have hs (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (exact (well-formed-parts w h))
  (exact (well-formed-intro (scope-del w x) (Eq.trans (pending-exact-scope-del w x) (And.left hs))
           (Eq.trans (edges-ref-ok-scope-del w x) (And.left (And.right hs)))
           (scope-del-ids-ok w x (And.right (And.right hs))))))

(a/theorem ids-ok-cleanup-ins [w :- World, r :- CleanupRow] (= (ids-ok (cleanup-ins w r)) (ids-ok w)) (rfl))

(a/theorem well-formed-cleanup-ins [w :- World, r :- CleanupRow]
  (=> (= (well-formed w) true) (= (well-formed (cleanup-ins w r)) true))
  (intro h) (simp only [well-formed pending-exact-cleanup-ins edges-ref-ok-cleanup-ins ids-ok-cleanup-ins])
  (simp only [well-formed] at h) (exact h))
(a/theorem cancel-preserves-finalizer-boundary [r :- RunRow]
  (= (:finalizers (run-cancel-row r)) (:finalizers r)) (rfl))

(a/theorem boundary-prevents-retirement [r :- RunRow]
  (=> (= (fins-empty (:finalizers r)) false) (= (retirable r) false))
  (intro h) (simp only [retirable h Bool.false_and Bool.and_false]))

(a/theorem run-cancel-row-id [r :- RunRow] (= (run-id (run-cancel-row r)) (run-id r)) (rfl))
(a/theorem res-cancel-row-id [z :- ResRow] (= (resource-id (res-cancel-row z)) (resource-id z))
  (cases h (Nat.beq (:phase z) rp-armed)) (all_goals (simp [res-cancel-row resource-id h])))
(a/theorem comp-clear-run-id [c :- CompRow] (= (comp-id (comp-clear-run c)) (comp-id c)) (rfl))
(a/theorem comp-clear-run-pending [c :- CompRow] (= (:pending (comp-clear-run c)) (:pending c)) (rfl))
(a/theorem comp-make-idle-id [vs :- (List Valid), c :- CompRow] (= (comp-id (comp-make-idle vs c)) (comp-id c)) (rfl))
(a/theorem comp-make-idle-pending [vs :- (List Valid), c :- CompRow] (= (:pending (comp-make-idle vs c)) (:pending c)) (rfl))
(a/theorem comp-demote-row-id [b :- Nat, vs :- (List Valid), c :- CompRow] (= (comp-id (comp-demote-row b vs c)) (comp-id c)) (rfl))
(a/theorem comp-demote-row-pending [b :- Nat, vs :- (List Valid), c :- CompRow] (= (:pending (comp-demote-row b vs c)) (:pending c)) (rfl))
;; the two shapes
(a/theorem comp-demote-row-idle [b :- Nat, vs :- (List Valid), c :- CompRow]
  (=> (= (demote-idle b c) true) (= (comp-demote-row b vs c) (comp-make-idle vs c)))
  (intro h) (simp only [comp-demote-row comp-make-idle h Bool.not_true]))
(a/theorem comp-demote-row-tomb [b :- Nat, vs :- (List Valid), c :- CompRow]
  (=> (= (demote-idle b c) false) (= (comp-demote-row b vs c) (comp-tomb-row c)))
  (intro h) (simp only [comp-demote-row comp-tomb-row h Bool.not_false]))
;; Theorem (fork = snapshot, step 1.3): a computation inherited at the cut b (id < b) is demoted to idle
(a/theorem demote-idle-inherited [b :- Nat, c :- CompRow]
  (=> (= (Nat.blt (:id c) b) true) (= (demote-idle b c) true))
  (intro h) (simp only [demote-idle held h Bool.or_true]))
(a/theorem source-close-row-id [s :- SourceRow] (= (source-id (source-close-row s)) (source-id s)) (rfl))
(a/theorem source-detach-row-id [s :- SourceRow] (= (source-id (source-detach-row s)) (source-id s)) (rfl))
(a/theorem task-detach-row-id [t :- TaskRow] (= (task-id (task-detach-row t)) (task-id t)) (rfl))
(a/theorem task-cancel-result-id [t :- TaskRow] (= (task-id (task-cancel-result t)) (task-id t))
  (cases h (Nat.beq (:tag (:result t)) res-none)) (all_goals (simp [task-cancel-result task-id h])))


;; ---- well-formed for Parts C/D

(a/theorem well-formed-finalize-one [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (finalize-one w d)) true))
  (intro h) (exact (well-formed-drop-edges w (finalize-keeps (:acts w) d) h)))

(a/theorem well-formed-finalize-loop [fuel :- (List Nat)]
  (forall [w :- World, ds :- (List Nat)]
    (=> (= (well-formed w) true) (= (well-formed (:world (finalize-loop fuel w ds))) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w ds hw) (simp only [finalize-loop]) (exact hw)
  (intros w ds hw)
  (cases ds)
  (simp only [finalize-loop]) (exact hw)
  (rename_i d t)
  (simp only [finalize-loop])
  (exact (ih _ _ (well-formed-finalize-one w d hw))))

(a/theorem well-formed-t10-finalize-debtor [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (t10-finalize-debtor w d)) true))
  (intro h) (exact (well-formed-finalize-loop (finalize-fuel w) w _ h)))

(a/theorem well-formed-wake-closed [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (wake-closed w d)) true))
  (intro h)
  (simp only [wake-closed])
  (exact (well-formed-nat-fold (fire-edge (deb-result w d)) (well-formed-fire-edge (deb-result w d)) _ w h)))

(a/theorem well-formed-deliver-res [w :- World, x :- Nat, v :- Nat, res :- RunResult]
  (=> (= (well-formed w) true) (= (well-formed (deliver-res w x v res)) true))
  (intro h)
  (simp only [deliver-res])
  (exact (well-formed-t10-finalize-debtor _ x
           (well-formed-nat-fold (fire-edge res) (well-formed-fire-edge res) (waits-on x (:edges w)) _
             (well-formed-nat-fold (fire-edge res) (well-formed-fire-edge res) (edges-onto x (:edges w)) _
               (well-formed-source-upd w x (source-write v) (source-write-source-id v) h))))))

(a/theorem well-formed-realize-link [w :- World, x :- Nat, v :- Nat, fl :- Bool, n :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (realize-link w x v fl n)) true))
  (intro h)
  (simp only [realize-link])
  (exact (well-formed-deliver-res _ x v _ (well-formed-source-upd w x (link-done-row fl n) (link-done-row-id fl n) h))))

(a/theorem well-formed-end-link [w :- World, x :- Nat, fl :- Bool, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (end-link w x fl v)) true))
  (intro h)
  (cases hp (link-pending w x))
  (simp only [end-link hp]) (exact h)
  (simp only [end-link hp]) (exact (well-formed-realize-link w x _ fl 0 h)))

(a/theorem well-formed-end-stream [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (end-stream w x)) true))
  (intro h)
  (cases hf (source-find w x)) (case' [some s]) (case' [none])
  (simp only [end-stream hf]) (exact h)
  (cases hk (Nat.beq (:kind s) sk-stream))
  (simp only [end-stream hf hk]) (exact h)
  (simp only [end-stream hf hk]) (exact (well-formed-end-link w _ false 0 h)))

(a/theorem well-formed-close-source-ended [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (close-source-ended w x)) true))
  (intro h)
  (exact (well-formed-t10-finalize-debtor _ x (well-formed-wake-closed _ x (well-formed-source-upd w x source-close-row source-close-row-id h)))))

(a/theorem well-formed-close-source [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (close-source w x)) true))
  (intro h)
  (exact (well-formed-close-source-ended _ x (well-formed-end-stream w x h))))

(a/theorem well-formed-close-scope-id [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (close-scope-id w x)) true))
  (intro h) (exact (well-formed-scope-upd w x scope-close scope-close-scope-id h)))

(a/theorem well-formed-close-local [w :- World, sub :- (List Nat)]
  (=> (= (well-formed w) true) (= (well-formed (close-local w sub)) true))
  (intro h)
  (exact (well-formed-nat-fold close-source well-formed-close-source (tbl-scan source-id (source-owned-in sub) (:sources w)) _
           (well-formed-nat-fold close-scope-id well-formed-close-scope-id sub w h))))

(a/theorem well-formed-remove-if-empty [w :- World, sub :- (List Nat)]
  (=> (= (well-formed w) true) (= (well-formed (remove-if-empty w sub)) true))
  (intro h)
  (cases he (subtree-empty w sub))
  (simp only [remove-if-empty he]) (exact h)
  (simp only [remove-if-empty he]) (exact (well-formed-nat-fold scope-del well-formed-scope-del sub w h)))

(a/theorem well-formed-invalidate-id [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (invalidate-id w x)) true))
  (intro h)
  (cases hf (edge-find w x)) (case' [some e]) (case' [none])
  (simp only [invalidate-id hf]) (exact h)
  (cases hp (Nat.beq (:phase e) ph-armed))
  (simp only [invalidate-id hf hp]) (exact h)
  (simp only [invalidate-id hf hp]) (exact (well-formed-invalidate w e h)))

(a/theorem well-formed-fire-waits-cancelled [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (fire-waits-cancelled w d)) true))
  (intro h)
  (exact (well-formed-nat-fold (fire-edge res-cancelled) (well-formed-fire-edge res-cancelled) (waits-on d (:edges w)) w h)))

(a/theorem well-formed-fire-task-cancelled [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (fire-task-cancelled w d)) true))
  (intro h)
  (simp only [fire-task-cancelled])
  (exact (well-formed-t10-finalize-debtor _ d (well-formed-nat-fold (fire-edge res-cancelled) (well-formed-fire-edge res-cancelled) _ w h))))

(a/theorem well-formed-invalidate-dependents [w :- World, d :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (invalidate-dependents w d)) true))
  (intro h)
  (exact (well-formed-nat-fold invalidate-id well-formed-invalidate-id (tbl-scan edge-id (armed-dep-on d) (:edges w)) w h)))

(a/theorem well-formed-clear-rtask [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (clear-rtask w x)) true))
  (intro h)
  (simp only [clear-rtask])
  (exact (well-formed-source-upd w x (link-set-rtask 0) (link-set-rtask-id 0) h)))

(a/theorem well-formed-clear-rtasks [w :- World, k :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (clear-rtasks w k)) true))
  (intro h)
  (simp only [clear-rtasks])
  (exact (well-formed-nat-fold clear-rtask well-formed-clear-rtask _ w h)))

;; §4.3 the close obligation (spindel.rule): the tails closed, T realized, the pending replies aliased
(a/theorem well-formed-oblig-close [fl :- Bool, v :- Nat, w :- World, s :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (oblig-close fl v w s)) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some x]) (case' [none])
  (simp only [oblig-close hf]) (exact h)
  (cases ho (:open x))
  (simp only [oblig-close hf ho]) (exact h)
  (simp only [oblig-close hf ho]) (exact (well-formed-close-source _ s (well-formed-end-link w (:tail x) fl v h))))
(a/theorem source-handle-inc-id [s :- SourceRow] (= (source-id (source-handle-inc s)) (source-id s)) (rfl))
(a/theorem well-formed-alias-count [w :- World, t :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (alias-count w t)) true))
  (intro h)
  (cases hi (Bool.or (inherited w t) (:released w)))
  (simp only [alias-count hi]) (exact (well-formed-source-upd w t source-handle-inc source-handle-inc-id h))
  (simp only [alias-count hi]) (exact h))
(a/theorem well-formed-settle-reply [w :- World, d :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (settle-reply w d v)) true))
  (intro h)
  (cases hr (opt-test reply-open (source-find w d)))
  (simp only [settle-reply hr]) (exact h)
  (simp only [settle-reply hr]) (exact (well-formed-deliver-res w d v _ h)))
(a/theorem well-formed-oblig-reply [t :- Nat, w :- World, d :- Nat, a :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (oblig-reply t w d a)) true))
  (intro h) (simp only [oblig-reply]) (exact (well-formed-alias-count _ t (well-formed-settle-reply w d a h))))
(a/theorem well-formed-oblig-replies-of [t :- Nat, ds :- (List Nat)]
  (forall [w :- World, as :- (List Nat)] (=> (= (well-formed w) true) (= (well-formed (oblig-replies-of t w ds as)) true)))
  (induction ds)
  (case [nil] (intros w as h) (simp only [oblig-replies-of]) (exact h))
  (case [cons d dt ih]
    (intros w as h)
    (cases as)
    (case [nil] (simp only [oblig-replies-of]) (exact (ih _ _ (well-formed-oblig-reply t w d 0 h))))
    (case [cons a at] (simp only [oblig-replies-of]) (exact (ih _ _ (well-formed-oblig-reply t w d a h))))))
(a/theorem well-formed-oblig-tails [fl :- Bool, v :- Nat, w :- World, x :- RouterRow]
  (=> (= (well-formed w) true) (= (well-formed (oblig-tails fl v w x)) true))
  (intro h) (simp only [oblig-tails])
  (exact (well-formed-end-link _ (:t x) fl v
           (well-formed-nat-fold (oblig-close fl v) (well-formed-oblig-close fl v) (:streams x) _ (well-formed-oblig-close fl v w (:ctl x) h)))))
(a/theorem well-formed-oblig-replies [w :- World, x :- RouterRow]
  (=> (= (well-formed w) true) (= (well-formed (oblig-replies w x)) true))
  (intro h)
  (cases hw (:winding w))
  (simp only [oblig-replies hw]) (exact (well-formed-oblig-replies-of (:t x) (:pending x) w _ h))
  (simp only [oblig-replies hw]) (exact h))
(a/theorem well-formed-oblig-run [w :- World, x :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (oblig-run w x tag v)) true))
  (intro h) (simp only [oblig-run])
  (exact (well-formed-router-upd _ (:id x) (router-done-row tag) (well-formed-oblig-replies _ x (well-formed-oblig-tails _ v w x h)))))
(a/theorem well-formed-oblig-raise [w :- World, x :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (oblig-raise w x tag v)) true))
  (intro h)
  (cases hu (:unborn w))
  (case [false] (simp only [oblig-raise hu]) (exact (well-formed-oblig-run w x tag v h)))
  (case [true] (simp only [oblig-raise hu]) (exact (well-formed-set-owed w _ h))))
(a/theorem well-formed-oblig-worker [w :- World, k :- Nat, tag :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (oblig-worker w k tag v)) true))
  (intro h)
  (cases hf (router-of-worker k (:routers w))) (case' [some x]) (case' [none])
  (simp only [oblig-worker hf]) (exact h)
  (simp only [oblig-worker hf]) (exact (well-formed-oblig-raise w x tag v h)))

(a/theorem well-formed-debtor-side [w :- World, r :- RunRow]
  (=> (= (well-formed w) true) (= (well-formed (debtor-side w r)) true))
  (intro h)
  (cases hc (comp-find w (:of r))) (case' [some c]) (case' [none])
  (simp only [debtor-side hc])
  (exact (well-formed-oblig-worker _ (:of r) _ _ (well-formed-clear-rtasks _ (:of r) (well-formed-fire-task-cancelled _ (:of r) (well-formed-task-upd w (:of r) task-cancel-result task-cancel-result-id h)))))
  (cases he (Nat.beq (:epoch r) (:epoch c)))
  (simp only [debtor-side hc he]) (exact h)
  (simp only [debtor-side hc he])
  (exact (well-formed-invalidate-dependents _ (:of r) (well-formed-fire-waits-cancelled w (:of r) h))))

(a/theorem well-formed-cleanup-set [w :- World, rid :- Nat, rows :- (List Nat)]
  (=> (= (well-formed w) true) (= (well-formed (cleanup-set w rid rows)) true))
  (intro h)
  (exact (well-formed-cleanup-ins _ (CleanupRow.mk rid rows) (well-formed-cleanup-del w rid h))))

(a/theorem well-formed-cancel-acts [w :- World, rid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (cancel-acts w rid)) true))
  (intro h)
  (exact (well-formed-nat-fold drop-act well-formed-drop-act (tbl-scan act-id (act-of-run rid) (:acts w)) w h)))

(a/theorem well-formed-res-cancel [w :- World, z :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (res-cancel w z)) true))
  (intro h) (exact (well-formed-resource-upd w z res-cancel-row res-cancel-row-id h)))

(a/theorem well-formed-cancel-res [w :- World, r :- RunRow]
  (=> (= (well-formed w) true) (= (well-formed (cancel-res w r)) true))
  (intro h) (exact (well-formed-nat-fold res-cancel well-formed-res-cancel (:resources r) w h)))

(a/theorem well-formed-cancel-debtor [rep :- Bool, w :- World, r :- RunRow]
  (=> (= (well-formed w) true) (= (well-formed (cancel-debtor rep w r)) true))
  (intro h)
  (cases hc (Bool.and rep (comp-has w (:of r))))
  (simp only [cancel-debtor hc]) (exact (well-formed-debtor-side w r h))
  (simp only [cancel-debtor hc]) (exact h))

(a/theorem well-formed-cancel-run-local [w :- World, r :- RunRow, rep :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (cancel-run-local w r rep)) true))
  (intro h)
  (simp only [cancel-run-local])
  (exact (well-formed-cancel-debtor rep _ r
           (well-formed-cleanup-set _ (:id r) (cleanup-rows-of w r)
             (well-formed-cancel-res _ r
               (well-formed-cancel-acts _ (:id r)
                 (well-formed-run-upd w (:id r) run-cancel-row run-cancel-row-id h)))))))

(a/theorem task-clear-run-id [t :- TaskRow] (= (task-id (task-clear-run t)) (task-id t)) (rfl))
(a/theorem well-formed-clear-task-run [w :- World, r :- RunRow]
  (=> (= (well-formed w) true) (= (well-formed (clear-task-run w r)) true))
  (intro h)
  (cases hc (task-find w (:of r))) (case' [some t]) (case' [none])
  (simp only [clear-task-run hc]) (exact h)
  (cases hr (Nat.beq (:run t) (:id r)))
  (simp only [clear-task-run hc hr]) (exact h)
  (simp only [clear-task-run hc hr])
  (exact (well-formed-task-upd w (:of r) task-clear-run task-clear-run-id h)))

(a/theorem well-formed-clear-comp-run [w :- World, r :- RunRow]
  (=> (= (well-formed w) true) (= (well-formed (clear-comp-run w r)) true))
  (intro h)
  (cases hc (comp-find w (:of r))) (case' [some c]) (case' [none])
  (simp only [clear-comp-run hc]) (exact (well-formed-clear-task-run w r h))
  (cases hr (Nat.beq (:run c) (:id r)))
  (simp only [clear-comp-run hc hr]) (exact h)
  (simp only [clear-comp-run hc hr])
  (exact (well-formed-comp-upd w (:of r) comp-clear-run comp-clear-run-id comp-clear-run-pending h)))

(a/theorem well-formed-t13-retire-with-subtree [w :- World, r :- RunRow, sub :- (List Nat)]
  (=> (= (well-formed w) true) (= (well-formed (t13-retire-with-subtree w r sub)) true))
  (intro h)
  (simp only [t13-retire-with-subtree])
  (exact (well-formed-remove-if-empty _ sub
           (well-formed-cleanup-del _ (:id r) (well-formed-run-del _ (:id r) (well-formed-close-local _ sub (well-formed-clear-comp-run w r h)))))))

(a/theorem well-formed-retire-run [w :- World, r :- RunRow]
  (=> (= (well-formed w) true) (= (well-formed (retire-run w r)) true))
  (intro h) (exact (well-formed-t13-retire-with-subtree w r (scope-subtree w (:scope r)) h)))

(a/theorem well-formed-close-scope-local [w :- World, s :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (close-scope-local w s)) true))
  (intro h)
  (simp only [close-scope-local t16-close-with-subtree])
  (exact (well-formed-remove-if-empty _ (scope-subtree w s) (well-formed-close-local w (scope-subtree w s) h))))

(a/theorem well-formed-job-apply [w :- World, j :- Job]
  (=> (= (well-formed w) true) (= (well-formed (job-apply w j)) true))
  (intro h)
  (cases j)
  ;; jcancel
  (rename_i rid rep)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [job-apply hf]) (exact h)
  (cases ha (run-alive r))
  (simp only [job-apply hf ha]) (exact h)
  (simp only [job-apply hf ha]) (exact (well-formed-cancel-run-local w r rep h))
  ;; jretire
  (rename_i rid)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [job-apply hf]) (exact h)
  (cases ha (retirable r))
  (simp only [job-apply hf ha]) (exact h)
  (simp only [job-apply hf ha]) (exact (well-formed-retire-run w r h))
  ;; jclose
  (rename_i s)
  (cases hs (scope-has w s))
  (simp only [job-apply hs]) (exact h)
  (simp only [job-apply hs]) (exact (well-formed-close-scope-local w s h)))

(a/theorem well-formed-cascade [fuel :- (List Nat)]
  (forall [w :- World, js :- (List Job)]
    (=> (= (well-formed w) true) (= (well-formed (:world (cascade fuel w js))) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w js hw) (simp only [cascade]) (exact hw)
  (intros w js hw)
  (cases js)
  (simp only [cascade]) (exact hw)
  (rename_i j t)
  (simp only [cascade])
  (exact (ih (job-apply w j) (List.append Job t (job-next w j)) (well-formed-job-apply w j hw))))

(a/theorem well-formed-run-cascade [w :- World, js :- (List Job)]
  (=> (= (well-formed w) true) (= (well-formed (run-cascade w js)) true))
  (intro h) (exact (well-formed-cascade (cascade-fuel w js) w js h)))

(a/theorem well-formed-t14-cancel [w :- World, rid :- Nat, rep :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (:world (t14-cancel w rid rep))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t14-cancel hf refuse]) (exact h)
  (cases ha (run-alive r))
  (simp only [t14-cancel hf ha refuse]) (exact h)
  (simp only [t14-cancel hf ha accept]) (exact (well-formed-run-cascade w _ h)))

(a/theorem t14-cancel-refuse [w :- World, rid :- Nat, rep :- Bool]
  (=> (= (:accepted (t14-cancel w rid rep)) false) (= (:world (t14-cancel w rid rep)) w))
  (intro ha)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t14-cancel hf refuse])
  (cases hl (run-alive r))
  (simp only [t14-cancel hf hl refuse])
  (simp [t14-cancel hf hl accept] at ha))

(a/theorem well-formed-t16-close-scope [w :- World, s :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t16-close-scope w s))) true))
  (intro h)
  (cases hs (scope-has w s))
  (simp only [t16-close-scope hs refuse]) (exact h)
  (simp only [t16-close-scope hs accept]) (exact (well-formed-run-cascade w _ h)))

(a/theorem t16-close-scope-refuse [w :- World, s :- Nat]
  (=> (= (:accepted (t16-close-scope w s)) false) (= (:world (t16-close-scope w s)) w))
  (intro ha)
  (cases hs (scope-has w s))
  (simp only [t16-close-scope hs refuse])
  (simp [t16-close-scope hs accept] at ha))

(a/theorem well-formed-t15-resource-ack [w :- World, z :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t15-resource-ack w z))) true))
  (intro h)
  (cases hk (ack-tok-ok w z))
  (simp only [t15-resource-ack hk refuse]) (exact h)
  (cases hf (resource-find w z)) (case' [some zr]) (case' [none])
  (simp only [t15-resource-ack hk hf refuse]) (exact h)
  (simp only [t15-resource-ack hk hf accept t13-retire])
  (have hu (= (tbl-all (no-debtor z) (:edges w)) true))
  (simp only [ack-tok-ok Bool.and_eq_true] at hk) (exact (And.right hk))
  (exact (well-formed-run-cascade _ _ (well-formed-ack-raw w z (:owner zr) hu h))))

(a/theorem t15-resource-ack-refuse [w :- World, z :- Nat]
  (=> (= (:accepted (t15-resource-ack w z)) false) (= (:world (t15-resource-ack w z)) w))
  (intro ha)
  (cases hk (ack-tok-ok w z))
  (simp only [t15-resource-ack hk refuse])
  (cases hf (resource-find w z)) (case' [some zr]) (case' [none])
  (simp only [t15-resource-ack hk hf refuse])
  (simp [t15-resource-ack hk hf accept] at ha))

(a/theorem t15-resource-ack-l4 [w :- World, z :- Nat]
  (=> (= (ack-tok-ok w z) false) (= (t15-resource-ack w z) (refuse w)))
  (intro hk) (simp only [t15-resource-ack hk]))

;; Ordering can change the next edge id, so it matters that the sort only
;; permutes entries: every delivered version and its proof fields survive.
(a/theorem insert-valid-site-perm [v :- Valid, vs :- (List Valid)]
  (List.Perm (List.cons Valid v vs) (insert-valid-site v vs))
  (induction vs)
  (case [nil] (exact (List.Perm.refl _)))
  (case [cons h t ih]
    (cases le (Nat.ble (:at h) (:at v)))
    (case [true] (simp only [insert-valid-site le]) (exact (List.Perm.refl _)))
    (case [false] (simp only [insert-valid-site le])
      (exact (List.Perm.trans (List.Perm.swap h v t) (List.Perm.cons h ih))))))
(a/theorem sort-valid-sites-perm [vs :- (List Valid)]
  (List.Perm vs (sort-valid-sites vs))
  (induction vs)
  (case [nil] (exact (List.Perm.refl _)))
  (case [cons h t ih]
    (exact (List.Perm.trans (List.Perm.cons h ih) (insert-valid-site-perm h (sort-valid-sites t))))))
;; Theorem (fork = snapshot, step 1.3): an inherited computation is kept by the demotion (never removed)
(a/theorem demote-keep-inherited [w :- World, c :- CompRow]
  (=> (= (inherited w (:id c)) true) (= (demote-keep w c) true))
  (intro h) (simp only [inherited] at h) (simp only [demote-keep held h Bool.or_true Bool.true_or]))

(a/theorem well-formed-demote-finish [w :- World, cid :- Nat, vs :- (List Valid)]
  (=> (= (well-formed w) true) (= (well-formed (demote-finish w cid vs)) true))
  (intro h)
  (cases hf (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [demote-finish hf]) (exact h)
  (cases hk (demote-keep w c))
  (simp only [demote-finish hf hk])
  (exact (well-formed-comp-del-unref _ cid (drop-edges-avoids w cid) (well-formed-drop-edges w (edge-avoids cid) h)))
  (simp only [demote-finish hf hk])
  (exact (well-formed-comp-upd w cid (comp-demote-row (:base w) vs) (comp-demote-row-id (:base w) vs) (comp-demote-row-pending (:base w) vs) h)))

(a/theorem well-formed-demote-epoch [w :- World, cid :- Nat, b :- Bool]
  (=> (= (well-formed w) true) (= (well-formed (demote-epoch w cid b)) true))
  (intro h)
  (cases b)
  (simp only [demote-epoch]) (exact h)
  (simp only [demote-epoch]) (exact (well-formed-comp-upd w cid comp-inc-epoch comp-inc-epoch-comp-id comp-inc-epoch-pending h)))

(a/theorem well-formed-end-basis [w :- World, cid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (end-basis w cid)) true))
  (intro h)
  (cases hf (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [end-basis hf]) (exact h)
  (simp only [end-basis hf]) (exact (well-formed-nat-fold close-source well-formed-close-source _ w h)))

(a/theorem well-formed-demote [w :- World, cid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (demote w cid)) true))
  (intro h)
  (cases hf (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [demote hf]) (exact h)
  (cases hi (:idle c))
  (simp only [demote hf hi demote-edges])
  (exact (well-formed-demote-finish _ cid _ (well-formed-end-basis _ cid (well-formed-drop-edges _ (not-dep-of cid) (well-formed-demote-epoch _ cid _ (well-formed-run-cascade w _ h))))))
  (simp only [demote hf hi]) (exact h))

(a/theorem well-formed-detach-source [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (detach-source w x)) true))
  (intro h) (exact (well-formed-t10-finalize-debtor _ x (well-formed-wake-closed _ x (well-formed-source-upd w x source-detach-row source-detach-row-id h)))))
(a/theorem well-formed-detach-task [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (detach-task w x)) true))
  (intro h) (exact (well-formed-task-upd w x task-detach-row task-detach-row-id h)))
(a/theorem comp-detach-row-id [c :- CompRow] (= (comp-id (comp-detach-row c)) (comp-id c)) (rfl))
(a/theorem comp-detach-row-pending [c :- CompRow] (= (:pending (comp-detach-row c)) (:pending c)) (rfl))
(a/theorem well-formed-detach-comp [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (detach-comp w x)) true))
  (intro h) (exact (well-formed-comp-upd w x comp-detach-row comp-detach-row-id comp-detach-row-pending h)))
(a/theorem well-formed-detach [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (detach w)) true))
  (intro h)
  (exact (well-formed-nat-fold detach-comp well-formed-detach-comp (tbl-scan comp-id (comp-orphan w) (:comps w)) _
          (well-formed-nat-fold detach-task well-formed-detach-task (tbl-scan task-id (task-orphan w) (:tasks w)) _
           (well-formed-nat-fold detach-source well-formed-detach-source (tbl-scan source-id (source-orphan w) (:sources w)) w h)))))



(a/theorem well-formed-normalize-round [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (normalize-round w)) true))
  (intro h)
  (simp only [normalize-round normalize-round-with-live])
  (exact (well-formed-detach _ (well-formed-nat-fold demote well-formed-demote _ _ (well-formed-run-cascade w _ h)))))

(a/theorem well-formed-normalize-loop [fuel :- (List Nat)]
  (forall [w :- World] (=> (= (well-formed w) true) (= (well-formed (normalize-loop fuel w)) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w hw) (simp only [normalize-loop]) (exact hw)
  (intros w hw)
  (cases hn (normalized w))
  (simp only [normalize-loop hn]) (exact (ih (normalize-round w) (well-formed-normalize-round w hw)))
  (simp only [normalize-loop hn]) (exact hw))

(a/theorem well-formed-normalize [w :- World]
  (=> (= (well-formed w) true) (= (well-formed (normalize w)) true))
  (intro h) (exact (well-formed-normalize-loop (normalize-fuel (detach w)) (detach w) (well-formed-detach w h))))

(a/theorem tbl-all-keep [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), P :- (=> A Bool), Q :- (=> A Bool),
                         h :- (forall [r :- A] (=> (= (P r) true) (= (K (idf r)) true) (= (Q r) true))),
                         xs :- (List A)]
  (=> (= (tbl-all P xs) true) (= (tbl-all Q (tbl-keep K idf xs)) true))
  (induction xs)
  (case' [cons hd t ih])
  (case' [nil])
  (intro hp) (simp [tbl-keep tbl-all])
  (intro hp)
  (simp only [tbl-all Bool.and_eq_true] at hp)
  (cases hk (K (idf hd)))
  (simp only [tbl-keep hk]) (exact (ih (And.right hp)))
  (simp only [tbl-keep hk tbl-all Bool.and_eq_true])
  (exact (And.intro (h hd (And.left hp) hk) (ih (And.right hp)))))

(a/theorem tbl-all-keep2 [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), P :- (=> A Bool), R :- (=> A Bool),
                          Q :- (=> A Bool),
                          h :- (forall [r :- A] (=> (= (P r) true) (= (R r) true) (= (K (idf r)) true) (= (Q r) true))),
                          xs :- (List A)]
  (=> (= (tbl-all P xs) true) (= (tbl-all R xs) true) (= (tbl-all Q (tbl-keep K idf xs)) true))
  (induction xs)
  (case' [cons hd t ih])
  (case' [nil])
  (intros hp hr) (simp [tbl-keep tbl-all])
  (intros hp hr)
  (simp only [tbl-all Bool.and_eq_true] at hp)
  (simp only [tbl-all Bool.and_eq_true] at hr)
  (cases hk (K (idf hd)))
  (simp only [tbl-keep hk]) (exact (ih (And.right hp) (And.right hr)))
  (simp only [tbl-keep hk tbl-all Bool.and_eq_true])
  (exact (And.intro (h hd (And.left hp) (And.left hr) hk) (ih (And.right hp) (And.right hr)))))

(a/theorem tbl-all-keep-same [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), P :- (=> A Bool), xs :- (List A)]
  (=> (= (tbl-all P xs) true) (= (tbl-all P (tbl-keep K idf xs)) true))
  (induction xs)
  (case' [cons hd t ih])
  (case' [nil])
  (intro hp) (simp [tbl-keep tbl-all])
  (intro hp)
  (simp only [tbl-all Bool.and_eq_true] at hp)
  (cases hk (K (idf hd)))
  (simp only [tbl-keep hk]) (exact (ih (And.right hp)))
  (simp only [tbl-keep hk tbl-all Bool.and_eq_true])
  (exact (And.intro (And.left hp) (ih (And.right hp)))))

(a/theorem tbl-has-keep [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), y :- Nat, xs :- (List A)]
  (= (tbl-has idf y (tbl-keep K idf xs)) (Bool.and (K y) (tbl-has idf y xs)))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-has tbl-keep])
  (cases hb (Nat.beq (idf h) y))
  (case [false] (cases hk (K (idf h))) (all_goals (simp [tbl-has tbl-keep hb hk ih])))
  (case [true]
    (have he (= (idf h) y)) (exact (Nat.eq_of_beq_eq_true hb))
    (cases hk (K (idf h)))
    (case [false]
      (have hk2 (= (K y) false)) (rw [← he]) (exact hk)
      (simp [tbl-has tbl-keep hb hk hk2 ih]))
    (case [true]
      (have hk2 (= (K y) true)) (rw [← he]) (exact hk)
      (simp [tbl-has tbl-keep hb hk hk2]))))

(a/theorem marked-in-keep [K :- (=> Nat Bool), c :- Nat, es :- (List EdgeRow)]
  (=> (= (tbl-all (filter-keeps-marked K) es) true) (= (K c) true)
      (= (marked-in c (tbl-keep K edge-id es)) (marked-in c es)))
  (induction es)
  (case' [cons h t ih])
  (case' [nil])
  (intros hf hc) (simp [marked-in tbl-keep tbl-count])
  (intros hf hc)
  (simp only [tbl-all Bool.and_eq_true] at hf)
  (have ih2 (= (marked-in c (tbl-keep K edge-id t)) (marked-in c t))) (exact (ih (And.right hf) hc))
  (simp only [marked-in] at ih2)
  (simp only [marked-in])
  (cases hk (K (edge-id h)))
  (case [true] (simp only [tbl-keep hk tbl-count-cons ih2]))
  (case [false]
    (simp only [tbl-keep hk])
    (cases hm (marks c h))
    (case [false] (simp only [tbl-count-cons hm b2n ih2]))
    (case [true]
      (simp only [marks Bool.and_eq_true] at hm)
      (have hcr (= (:creditor h) c)) (exact (Nat.eq_of_beq_eq_true (And.left hm)))
      (have hf1 (= (filter-keeps-marked K h) true)) (exact (And.left hf))
      (simp only [edge-id] at hk)
      (simp [filter-keeps-marked hcr (And.right hm) hc hk] at hf1))))

(a/theorem kind-excl [e :- EdgeRow]
  (= (Bool.and (Nat.beq (:kind e) ek-dep) (host-cred e)) false)
  (cases hd (Nat.beq (:kind e) ek-dep))
  (simp)
  (have hk (= (:kind e) ek-dep)) (exact (Nat.eq_of_beq_eq_true hd))
  (simp [host-cred hk ek-dep ek-observe ek-wait]))

(a/theorem edge-ok-keep [cs :- (List CompRow), ts :- (List TaskRow), xs :- (List SourceRow),
                         as :- (List ActRow), rs :- (List ResRow), K :- (=> Nat Bool), e :- EdgeRow]
  (=> (= (edge-ok cs ts xs as rs e) true) (= (filter-keeps-ends K e) true) (= (K (edge-id e)) true)
      (= (edge-ok (tbl-keep K comp-id cs) (tbl-keep K task-id ts) (tbl-keep K source-id xs)
                  (tbl-keep K act-id as) (tbl-keep K resource-id rs) e) true))
  (intros h1 h2 h3)
  (simp only [edge-id] at h3)
  (simp only [filter-keeps-ends h3 Bool.not_true Bool.false_or Bool.and_eq_true] at h2)
  (have hx := (kind-excl e))
  (simp only [edge-ok cred-ok deb-ok tbl-has-keep (And.right h2) Bool.true_and])
  (simp only [edge-ok cred-ok deb-ok Bool.and_eq_true] at h1)
  (cases hd (Nat.beq (:kind e) ek-dep))
  (all_goals (cases ho (host-cred e)))
  (all_goals (cases hc (K (:creditor e))))
  (all_goals (simp_all)))

;; ---- ids under the filter: all-ids of the filtered world is all-ids filtered by K

(a/theorem ids-keep [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), xs :- (List A)]
  (= (tbl-ids idf (tbl-keep K idf xs)) (tbl-filter K (tbl-ids idf xs)))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-ids tbl-keep tbl-filter])
  (cases hk (K (idf h)))
  (all_goals (simp [tbl-ids tbl-keep tbl-filter hk ih])))

(a/theorem filter-nat-app [K :- (=> Nat Bool), xs :- (List Nat), ys :- (List Nat)]
  (= (tbl-filter K (nat-app xs ys)) (nat-app (tbl-filter K xs) (tbl-filter K ys)))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [nat-app tbl-filter])
  (cases hk (K h))
  (all_goals (simp [nat-app tbl-filter hk ih])))

(a/theorem all-ids-keep [w :- World, K :- (=> Nat Bool)]
  (= (all-ids (filter-world K w)) (tbl-filter K (all-ids w)))
  (simp only [all-ids fw-scopes fw-comps fw-tasks fw-runs fw-sources fw-edges fw-acts fw-res fw-pubs fw-forks
              ids-keep filter-nat-app]))

(a/theorem nat-mem-filter [K :- (=> Nat Bool), y :- Nat, xs :- (List Nat)]
  (=> (= (nat-mem y xs) false) (= (nat-mem y (tbl-filter K xs)) false))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hm) (simp [tbl-filter nat-mem])
  (intro hm)
  (cases hy (Nat.beq h y))
  (case [true] (simp [nat-mem hy] at hm))
  (case [false]
    (simp only [nat-mem hy] at hm)
    (cases hk (K h))
    (simp only [tbl-filter hk]) (exact (ih hm))
    (simp only [tbl-filter hk nat-mem hy]) (exact (ih hm))))

(a/theorem nodup-filter [K :- (=> Nat Bool), xs :- (List Nat)]
  (=> (= (nat-nodup xs) true) (= (nat-nodup (tbl-filter K xs)) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hn) (simp [tbl-filter nat-nodup])
  (intro hn)
  (simp only [nat-nodup Bool.and_eq_true] at hn)
  (cases hk (K h))
  (simp only [tbl-filter hk]) (exact (ih (And.right hn)))
  (simp only [tbl-filter hk nat-nodup Bool.and_eq_true])
  (have hm (= (nat-mem h t) false)) (exact (bnot-true _ (And.left hn)))
  (simp only [(nat-mem-filter K h t hm)])
  (exact (And.intro True.intro (ih (And.right hn)))))

(a/theorem ids-ok-keep [w :- World, K :- (=> Nat Bool)]
  (=> (= (ids-ok w) true) (= (ids-ok (filter-world K w)) true))
  (intro h)
  (simp only [ids-ok ids-unique ids-below Bool.and_eq_true] at h)
  (simp only [ids-ok ids-unique ids-below Bool.and_eq_true all-ids-keep fw-next-id])
  (exact (And.intro (nodup-filter K (all-ids w) (And.left h))
           (And.intro (And.left (And.right h))
             (tbl-all-filter Nat (id-in-range (:next-id w)) K (all-ids w) (And.right (And.right h)))))))

(a/theorem well-formed-filter-world [w :- World, K :- (=> Nat Bool)]
  (=> (= (well-formed w) true) (= (filter-safe-for K w) true) (= (well-formed (filter-world K w)) true))
  (intros h hs)
  (have hp (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (exact (well-formed-parts w h))
  (simp only [filter-safe-for Bool.and_eq_true] at hs)
  (have h1 (= (pending-exact (filter-world K w)) true))
  (have hin (forall [r :- CompRow]
              (=> (= (comp-exact (:edges w) r) true) (= (K (comp-id r)) true)
                  (= (comp-exact (tbl-keep K edge-id (:edges w)) r) true))))
  (intros r hr hk)
  (simp only [comp-id] at hk)
  (simp only [comp-exact (marked-in-keep K (:id r) (:edges w) (And.right hs) hk)])
  (exact hr)
  (have hpe (= (tbl-all (comp-exact (:edges w)) (:comps w)) true)) (exact (And.left hp))
  (simp only [pending-exact pending-exact-in fw-comps fw-edges])
  (exact (tbl-all-keep CompRow K comp-id (comp-exact (:edges w)) (comp-exact (tbl-keep K edge-id (:edges w)))
           hin (:comps w) hpe))
  (have h2 (= (edges-ref-ok (filter-world K w)) true))
  (have her (= (tbl-all (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w)) (:edges w)) true))
  (exact (And.left (And.right hp)))
  (simp only [edges-ref-ok edges-ref-ok-in fw-comps fw-tasks fw-sources fw-acts fw-edges])
  (exact (tbl-all-keep2 EdgeRow K edge-id (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w)) (filter-keeps-ends K)
           (edge-ok (tbl-keep K comp-id (:comps w)) (tbl-keep K task-id (:tasks w)) (tbl-keep K source-id (:sources w))
                    (tbl-keep K act-id (:acts w)) (tbl-keep K resource-id (:res w)))
           (edge-ok-keep (:comps w) (:tasks w) (:sources w) (:acts w) (:res w) K) (:edges w) her (And.left hs)))
  (exact (well-formed-intro (filter-world K w) h1 h2 (ids-ok-keep w K (And.right (And.right hp))))))

(a/theorem well-formed-rule-r-filter [w :- World]
  (=> (= (well-formed w) true) (= (filter-safe w) true) (= (well-formed (rule-r-filter w)) true))
  (intros h hs)
  (rw [rule-r-filter-eq])
  (exact (well-formed-filter-world w (keep-fn w) h hs)))

;; ===========================================================================
;; Part J. Theorems about Rule R and the step
;; ===========================================================================

;; ---- well-formed

(a/theorem well-formed-rule-r-round [w :- World]
  (=> (= (well-formed w) true) (= (filter-safe (normalize w)) true) (= (well-formed (rule-r-round w)) true))
  (intros h hs)
  (exact (well-formed-rule-r-filter (normalize w) (well-formed-normalize w h) hs)))

;; the loop's result is the last round's output
(a/theorem rule-r-loop-eq [fuel :- (List Nat)]
  (forall [w0 :- World] (= (rule-r-loop fuel (rule-r-round w0)) (rule-r-round (last-input-loop fuel w0))))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intro w0) (simp only [rule-r-loop last-input-loop])
  (intro w0)
  (cases ho (no-orphans (rule-r-round w0)))
  (simp only [rule-r-loop last-input-loop ho]) (exact (ih (rule-r-round w0)))
  (simp only [rule-r-loop last-input-loop ho]))

(a/theorem rule-r-eq [w :- World] (= (rule-r w) (rule-r-round (rule-r-last-input w)))
  (simp only [rule-r rule-r-last-input]) (exact (rule-r-loop-eq (rule-r-fuel w) w)))

(a/theorem well-formed-rule-r-loop [fuel :- (List Nat)]
  (forall [w0 :- World] (=> (= (well-formed w0) true) (= (rounds-safe-loop fuel w0) true)
                            (= (well-formed (rule-r-loop fuel (rule-r-round w0))) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w0 h hs) (simp only [rounds-safe-loop] at hs) (simp only [rule-r-loop]) (exact (well-formed-rule-r-round w0 h hs))
  (intros w0 h hs)
  (simp only [rounds-safe-loop Bool.and_eq_true] at hs)
  (have h1 := (well-formed-rule-r-round w0 h (And.left hs)))
  (cases ho (no-orphans (rule-r-round w0)))
  (simp only [ho] at hs) (simp only [rule-r-loop ho]) (exact (ih (rule-r-round w0) h1 (And.right hs)))
  (simp only [rule-r-loop ho]) (exact h1))

(a/theorem well-formed-rule-r [w :- World]
  (=> (= (well-formed w) true) (= (rule-r-safe w) true) (= (well-formed (rule-r w)) true))
  (intros h hs)
  (simp only [rule-r-safe] at hs) (simp only [rule-r])
  (exact (well-formed-rule-r-loop (rule-r-fuel w) w h hs)))

;; ---- soundness of the normalized flag (the §3.3 proof shape's replacement of the frame lemma)

(a/theorem tbl-all-mem [A :- Type, P :- (=> A Bool), x :- A, xs :- (List A)]
  (=> (= (tbl-all P xs) true) (List.Mem x xs) (= (P x) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intros hp hm) (cases hm)
  (intros hp hm)
  (simp only [tbl-all Bool.and_eq_true] at hp)
  (cases hm)
  (exact (And.left hp))
  (rename_i hm2)
  (exact (ih (And.right hp) hm2)))

;; normalized w: every run that is not done is in live(W) ...
(a/theorem normalized-runs [w :- World, r :- RunRow]
  (=> (= (normalized w) true) (List.Mem r (:runs w)) (= (run-alive r) true) (= (in-live w (:id r)) true))
  (intros hn hm ha)
  (simp only [normalized normalized-with Bool.and_eq_true] at hn)
  (have hp := (tbl-all-mem RunRow (run-normalized (live-list w)) r (:runs w) (And.left hn) hm))
  (simp only [run-normalized ha Bool.not_true Bool.false_or] at hp)
  (exact hp))

;; ... and every computation that is not idle is in live(W)
(a/theorem normalized-comps [w :- World, c :- CompRow]
  (=> (= (normalized w) true) (List.Mem c (:comps w)) (= (:idle c) false) (= (:tomb c) false) (= (in-live w (:id c)) true))
  (intros hn hm hi ht)
  (simp only [normalized normalized-with Bool.and_eq_true] at hn)
  (have hp := (tbl-all-mem CompRow (comp-normalized (live-list w)) c (:comps w) (And.right hn) hm))
  (simp only [comp-normalized hi ht Bool.false_or] at hp)
  (exact hp))

;; ---- the filter keeps the world normalized (live is stable under it)

(a/theorem rr-runs [w :- World] (= (:runs (rule-r-filter w)) (tbl-keep (keep-fn w) run-id (:runs w))) (rfl))
(a/theorem rr-comps [w :- World] (= (:comps (rule-r-filter w)) (tbl-keep (keep-fn w) comp-id (:comps w))) (rfl))

(a/theorem rule-r-filter-normalized [w :- World]
  (=> (= (live-converged w) true) (= (live-converged (rule-r-filter w)) true) (= (normalized w) true)
      (= (normalized (rule-r-filter w)) true))
  (intros hc hc2 hn)
  (simp only [normalized normalized-with Bool.and_eq_true] at hn)
  (have er (forall [r :- RunRow] (= (run-normalized (live-list (rule-r-filter w)) r) (run-normalized (live-list w) r))))
  (intro r)
  (have e (= (in-live (rule-r-filter w) (:id r)) (in-live w (:id r)))) (exact (rule-r-live w (:id r) hc hc2))
  (simp only [in-live] at e)
  (simp only [run-normalized e])
  (have ec (forall [c :- CompRow] (= (comp-normalized (live-list (rule-r-filter w)) c) (comp-normalized (live-list w) c))))
  (intro c)
  (have e (= (in-live (rule-r-filter w) (:id c)) (in-live w (:id c)))) (exact (rule-r-live w (:id c) hc hc2))
  (simp only [in-live] at e)
  (simp only [comp-normalized e])
  (simp only [normalized normalized-with Bool.and_eq_true rr-runs rr-comps])
  (rw [(tbl-all-congr RunRow (run-normalized (live-list (rule-r-filter w))) (run-normalized (live-list w)) er
         (tbl-keep (keep-fn w) run-id (:runs w)))])
  (rw [(tbl-all-congr CompRow (comp-normalized (live-list (rule-r-filter w))) (comp-normalized (live-list w)) ec
         (tbl-keep (keep-fn w) comp-id (:comps w)))])
  (exact (And.intro (tbl-all-keep-same RunRow (keep-fn w) run-id (run-normalized (live-list w)) (:runs w) (And.left hn))
                    (tbl-all-keep-same CompRow (keep-fn w) comp-id (comp-normalized (live-list w)) (:comps w) (And.right hn)))))

;; ---- Rule R: I3 and I4

(a/theorem rule-r-i3-step [w :- World]
  (=> (= (live-converged (normalize (rule-r-last-input w))) true) (= (live-converged (rule-r w)) true)
      (= (tbl-all (keep-fn (rule-r w)) (all-ids (rule-r w))) true))
  (intros hc hc2)
  (rw [rule-r-eq] at hc2) (rw [rule-r-eq])
  (exact (rule-r-i3 (normalize (rule-r-last-input w)) hc hc2)))

(a/theorem rule-r-normalized [w :- World]
  (=> (= (live-converged (normalize (rule-r-last-input w))) true) (= (live-converged (rule-r w)) true)
      (= (normalized (normalize (rule-r-last-input w))) true) (= (normalized (rule-r w)) true))
  (intros hc hc2 hn)
  (rw [rule-r-eq] at hc2) (rw [rule-r-eq])
  (exact (rule-r-filter-normalized (normalize (rule-r-last-input w)) hc hc2 hn)))

