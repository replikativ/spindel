(ns ^:ansatz/lean spindel.v2.local
  "Z#77 fork-local tasks: the closure invariants of `.internal/fork-local-design.md` §7 as executable predicates.

    loc1  LOC1, fork-local closure: every task owned by a fork-local scope is fork-local (`loc1-task`), and every run
          of a fork-local task has a fork-local run scope (`loc1-run`)
    loc2  LOC2: no fork marker is owned by a fork-local scope

  Theorem: `loc1-runs`, the run half of LOC1 holds in every world (a run of a fork-local task makes its own run scope
  fork-local, `scope-local` reading the scope itself first). The task half and LOC2 are invariants of the step (T4's
  inheritance, the detach guard, the refused `(fork)` effect). The fresh-task and detach admission cases
  of LOC1 and the marker-admission case of LOC2 have local theorems. Rule R's final table filter
  preserves both. The oracle evaluates both on every replayed world of the fork-local samples
  (oracle_test `fork-local-closure`)."
  (:require [ansatz.core :as a]
            [spindel.v2.state :refer :all]
            [spindel.v2.edits]
            [spindel.v2.reach]
            [spindel.v2.retain :refer :all]
            [spindel.v2.rule]
            [spindel.v2.engine :refer :all]
            [spindel.v2.inv]
            [spindel.v2.inv.acyclic]
            [spindel.v2.inv.copier]
            [spindel.v2.inv.i14]
            [spindel.v2.inv.rank]
            [spindel.v2.inv.rank-step]))

(a/load-init!)

(a/defn loc1-task [w :- World, t :- TaskRow] Bool (Bool.or (Bool.not (scope-local w (:owner t))) (:local t)))
(a/defn loc1-run [w :- World, r :- RunRow] Bool (Bool.or (Bool.not (run-of-local w r)) (scope-local w (:scope r))))
(a/defn loc1 [w :- World] Bool (Bool.and (tbl-all (loc1-task w) (:tasks w)) (tbl-all (loc1-run w) (:runs w))))
(a/defn loc2-fork [w :- World, f :- ForkRow] Bool (Bool.not (scope-local w (:owner f))))
(a/defn loc2 [w :- World] Bool (tbl-all (loc2-fork w) (:forks w)))

(a/theorem loc1-fresh-task-under-local [w :- World, owner :- Nat, inputs :- (List Nat), flag :- Bool]
  (=> (= (scope-local w owner) true)
      (= (task-find (spawn-rows w owner inputs (spawn-loc w owner flag)) (:next-id w))
         (Option.some TaskRow (new-task-row (:next-id w) owner (+ (:next-id w) 1) inputs true))))
  (intro h)
  (have local (= (spawn-loc w owner flag) true)) (simp only [spawn-loc h Bool.or_true])
  (rw [local])
  (change (= (tbl-find task-id (:next-id w)
               (List.cons TaskRow (new-task-row (:next-id w) owner (+ (:next-id w) 1) inputs true) (:tasks w)))
             (Option.some TaskRow (new-task-row (:next-id w) owner (+ (:next-id w) 1) inputs true))))
  (simp only [tbl-find new-task-row task-id Nat.beq_refl]))

(a/theorem loc1-unmarked-detach-refused [w :- World, k :- Nat, s :- Nat]
  (=> (= (scope-local w s) true) (= (task-local-id w k) false)
      (= (transition w (Item.detach k s)) (refuse w)))
  (intros hs hk)
  (simp only [transition detach-local-refused hs hk Bool.not_false Bool.and_self]))

(a/theorem loc2-t-own [w :- World, s :- Nat, m :- Nat]
  (=> (= (loc2 w) true) (= (loc2 (:world (t-own w s m))) true))
  (intro h)
  (cases hg (own-ok w s))
  (case [false] (simp only [t-own hg refuse]) (exact h))
  (case [true]
    (simp only [t-own hg accept])
    (change (= (Bool.and (Bool.not (scope-local w s)) (loc2 w)) true))
    (simp only [(own-ok-nonlocal w s hg) h Bool.not_false Bool.and_self])))

(a/theorem any-of-mem [A :- Type, p :- (=> A Bool), x :- A, xs :- (List A)]
  (=> (List.Mem x xs) (= (p x) true) (= (tbl-any p xs) true))
  (induction xs)
  (case [nil] (intros m hp) (cases m))
  (case [cons h t ih]
    (intros m hp)
    (cases m)
    (case [head] (simp only [tbl-any hp Bool.true_or]))
    (case [tail m2] (simp only [tbl-any (ih m2 hp) Bool.or_true]))))
;; Theorem (LOC1, run half): every run of a fork-local task has a fork-local run scope, in every world
(a/theorem loc1-runs [w :- World] (= (tbl-all (loc1-run w) (:runs w)) true)
  (apply (all-of-mem RunRow (loc1-run w) (:runs w)))
  (intros r m)
  (cases hl (run-of-local w r))
  (case [false] (simp only [loc1-run hl Bool.not_false Bool.true_or]))
  (case [true]
    (have hr (= (run-scope-of-local w (:scope r) r) true))
    (simp only [run-scope-of-local Nat.beq_refl Bool.true_and]) (exact hl)
    (have hs (= (local-run-scope w (:scope r)) true))
    (simp only [local-run-scope]) (exact (any-of-mem RunRow (run-scope-of-local w (:scope r)) r (:runs w) m hr))
    (simp only [loc1-run scope-local tbl-any hs Bool.true_or Bool.or_true])))

;; Filtering rows can lose a witness of locality but cannot create one.
(a/theorem local-any-witness [p :- (=> Nat Bool), xs :- (List Nat)]
  (=> (= (tbl-any p xs) true)
      (Exists (fn [x :- Nat] (And (List.Mem x xs) (= (p x) true)))))
  (induction xs)
  (case [nil] (intro h) (simp [tbl-any] at h))
  (case [cons x xs ih]
    (intro h)
    (simp only [tbl-any Bool.or_eq_true] at h)
    (cases h)
    (case [inl hx]
      (apply (Exists.intro x))
      (apply And.intro)
      (exact (List.Mem.head xs))
      (exact hx))
    (case [inr ht]
      (have w := (ih ht))
      (cases w)
      (case [intro y hy]
        (apply (Exists.intro y))
        (apply And.intro)
        (exact (List.Mem.tail x (And.left hy)))
        (exact (And.right hy))))))

(a/theorem scope-local-back [w :- World, w2 :- World, s :- Nat]
  (=> (forall [x :- Nat, y :- Nat] (=> (List.Mem y (scope-up w2 x)) (List.Mem y (scope-up w x))))
      (forall [x :- Nat] (=> (= (local-run-scope w2 x) true) (= (local-run-scope w x) true)))
      (= (scope-local w2 s) true) (= (scope-local w s) true))
  (intros parents runs h)
  (simp only [scope-local tbl-any Bool.or_eq_true] at h)
  (simp only [scope-local tbl-any Bool.or_eq_true])
  (cases h)
  (case [inl hs] (exact (Or.inl (runs s hs))))
  (case [inr ha]
    (have witness := (local-any-witness (local-run-scope w2) (scope-ancestors w2 s) ha))
    (cases witness)
    (case [intro x hx]
      (have path := (Iff.mp (cy-anc-iff w2 s x)
                    (Iff.mpr (reach-mem-iff x (scope-ancestors w2 s)) (And.left hx))))
      (have old := (cy-reach-sub (scope-up w) (scope-up w2) (scope-up w s) (scope-up w2 s) x
                   (parents s) parents path))
      (exact (Or.inr (any-of-mem Nat (local-run-scope w) x (scope-ancestors w s)
                       (Iff.mp (reach-mem-iff x (scope-ancestors w s)) (Iff.mpr (cy-anc-iff w s x) old))
                       (runs x (And.right hx))))))))

(a/theorem task-local-id-filter-back [w :- World, K :- (=> Nat Bool), x :- Nat]
  (=> (= (task-local-id (filter-world K w) x) true) (= (task-local-id w x) true))
  (intro h)
  (change (= (opt-test task-is-local (tbl-find task-id x (tbl-keep K task-id (:tasks w)))) true) at h)
  (cases hk (K x))
  (case [false] (simp [(keep-find-out TaskRow K task-id x (:tasks w) hk) opt-test] at h))
  (case [true]
    (rw [(keep-find-in TaskRow K task-id x (:tasks w) hk)] at h)
    (exact h)))

(a/theorem scope-local-filter-back [w :- World, K :- (=> Nat Bool), s :- Nat]
  (=> (= (scope-local (filter-world K w) s) true) (= (scope-local w s) true))
  (intro local)
  (apply (scope-local-back w (filter-world K w) s))
  (intros x y h)
  (rw [(cy-up (filter-world K w) x)] at h)
  (rw [(cy-up w x)])
  (exact (cy-par-keep K x y (:scopes w) h))
  (intros x h)
  (change (= (tbl-any (run-scope-of-local (filter-world K w) x) (tbl-keep K run-id (:runs w))) true) at h)
  (apply (tbl-any-mono RunRow (run-scope-of-local (filter-world K w) x) (run-scope-of-local w x) _ (:runs w)
           (tbl-any-keep RunRow (run-scope-of-local (filter-world K w) x) K run-id (:runs w) h)))
  (intros r hr)
  (simp only [run-scope-of-local Bool.and_eq_true] at hr)
  (simp only [run-scope-of-local (And.left hr) (task-local-id-filter-back w K (:of r) (And.right hr)) Bool.and_self])
  (exact local))

(a/theorem loc1-filter-world [w :- World, K :- (=> Nat Bool)]
  (=> (= (loc1 w) true) (= (loc1 (filter-world K w)) true))
  (intro h)
  (simp only [loc1 Bool.and_eq_true] at h)
  (simp only [loc1 Bool.and_eq_true])
  (apply And.intro)
  (change (= (tbl-all (loc1-task (filter-world K w)) (tbl-keep K task-id (:tasks w))) true))
  (apply (tbl-all-keep-same TaskRow K task-id (loc1-task (filter-world K w)) (:tasks w)))
  (apply (tbl-all-mono TaskRow (loc1-task w) (loc1-task (filter-world K w)) _ (:tasks w) (And.left h)))
  (intros t ht)
  (cases hs (scope-local (filter-world K w) (:owner t)))
  (case [false] (simp only [loc1-task hs Bool.not_false Bool.true_or]))
  (case [true]
    (have old := (scope-local-filter-back w K (:owner t) hs))
    (simp only [loc1-task old Bool.not_true Bool.false_or] at ht)
    (simp only [loc1-task hs Bool.not_true Bool.false_or ht]))
  (exact (loc1-runs (filter-world K w))))

(a/theorem loc2-filter-world [w :- World, K :- (=> Nat Bool)]
  (=> (= (loc2 w) true) (= (loc2 (filter-world K w)) true))
  (intro h)
  (change (= (tbl-all (loc2-fork (filter-world K w)) (tbl-keep K fork-id (:forks w))) true))
  (apply (tbl-all-keep-same ForkRow K fork-id (loc2-fork (filter-world K w)) (:forks w)))
  (apply (tbl-all-mono ForkRow (loc2-fork w) (loc2-fork (filter-world K w)) _ (:forks w) h))
  (intros f hf)
  (cases hs (scope-local (filter-world K w) (:owner f)))
  (case [false] (simp only [loc2-fork hs Bool.not_false]))
  (case [true]
    (have old := (scope-local-filter-back w K (:owner f) hs))
    (simp [loc2-fork old] at hf)))

(a/theorem scope-local-scope-del-back [w :- World, removed :- Nat, s :- Nat]
  (=> (= (scope-local (scope-del w removed) s) true) (= (scope-local w s) true))
  (intro h)
  (apply (scope-local-back w (scope-del w removed) s))
  (intros x y parent)
  (rw [(cy-up (scope-del w removed) x)] at parent)
  (rw [(cy-up w x)])
  (exact (cy-par-del removed x y (:scopes w) parent))
  (intros x local) (exact local)
  (exact h))

(a/theorem loc1-loc2-scope-del [w :- World, removed :- Nat]
  (=> (= (loc1 w) true) (= (loc2 w) true)
      (And (= (loc1 (scope-del w removed)) true) (= (loc2 (scope-del w removed)) true)))
  (intros h1 h2)
  (apply And.intro)
  (simp only [loc1 Bool.and_eq_true] at h1)
  (simp only [loc1 Bool.and_eq_true])
  (apply And.intro)
  (apply (tbl-all-mono TaskRow (loc1-task w) (loc1-task (scope-del w removed)) _ (:tasks w) (And.left h1)))
  (intros t ht)
  (cases local (scope-local (scope-del w removed) (:owner t)))
  (case [false] (simp only [loc1-task local Bool.not_false Bool.true_or]))
  (case [true]
    (have old := (scope-local-scope-del-back w removed (:owner t) local))
    (simp only [loc1-task old Bool.not_true Bool.false_or] at ht)
    (simp only [loc1-task local Bool.not_true Bool.false_or ht]))
  (exact (loc1-runs (scope-del w removed)))
  (apply (tbl-all-mono ForkRow (loc2-fork w) (loc2-fork (scope-del w removed)) _ (:forks w) h2))
  (intros f hf)
  (cases local (scope-local (scope-del w removed) (:owner f)))
  (case [false] (simp only [loc2-fork local Bool.not_false]))
  (case [true]
    (have old := (scope-local-scope-del-back w removed (:owner f) local))
    (simp [loc2-fork old] at hf)))

(a/theorem loc1-loc2-delete-scopes [ids :- (List Nat)]
  (forall [w :- World]
    (=> (= (loc1 w) true) (= (loc2 w) true)
        (And (= (loc1 (nat-fold scope-del w ids)) true) (= (loc2 (nat-fold scope-del w ids)) true))))
  (induction ids)
  (case [nil] (intros w h1 h2) (exact (And.intro h1 h2)))
  (case [cons id ids ih]
    (intros w h1 h2)
    (have del := (loc1-loc2-scope-del w id h1 h2))
    (simp only [nat-fold])
    (exact (ih (scope-del w id) (And.left del) (And.right del)))))

(a/theorem loc1-loc2-remove-if-empty [w :- World, sub :- (List Nat)]
  (=> (= (loc1 w) true) (= (loc2 w) true)
      (And (= (loc1 (remove-if-empty w sub)) true) (= (loc2 (remove-if-empty w sub)) true)))
  (intros h1 h2)
  (cases empty (subtree-empty w sub))
  (case [false] (simp only [remove-if-empty empty]) (exact (And.intro h1 h2)))
  (case [true] (simp only [remove-if-empty empty]) (exact (loc1-loc2-delete-scopes sub w h1 h2))))

(a/theorem t6-private-resource-refused [w :- World, st :- Nat, ds :- (List Nat), d :- Nat,
                                        mode :- Nat, k :- Nat, fresh :- Nat, mine :- (List Nat)]
  (=> (List.Mem d ds) (= (resource-has w d) true)
      (= (transition w (Item.await st ds mode k fresh mine)) (refuse w)))
  (intros hd hz)
  (have kind (= (public-await-kind-refused w d) true))
  (simp only [public-await-kind-refused hz Bool.or_true])
  (have refused (= (await-kind-refused w ds) true))
  (exact (any-of-mem Nat (public-await-kind-refused w) d ds hd kind))
  (simp only [transition await-refused refused Bool.or_true]))

(a/theorem local-task-at-id [w :- World, t :- TaskRow]
  (=> (= (well-formed w) true) (List.Mem t (:tasks w)) (= (:local t) true)
      (= (task-local-id w (:id t)) true))
  (intros hw hm hl)
  (cases hf (task-find w (:id t)))
  (case [none]
    (have exists (= (tbl-has task-id (:id t) (:tasks w)) true))
    (exact (has-of-mem TaskRow task-id t (:tasks w) hm))
    (have absent := (tbl-find-none-has TaskRow task-id (:id t) (:tasks w) hf))
    (rw [absent] at exists) (cases exists))
  (case [some q]
    (have local := (uniq-all TaskRow task-id task-is-local t (:tasks w) (tasks-nodup w hw) hm hl))
    (have mq := (tbl-find-mem TaskRow task-id (:id t) q (:tasks w) hf))
    (have key := (tbl-find-id TaskRow task-id (:id t) q (:tasks w) hf))
    (have found := (tbl-all-mem TaskRow (same-id-then task-id (:id t) task-is-local) q (:tasks w) local mq))
    (simp only [same-id-then key Nat.beq_refl Bool.not_true Bool.false_or] at found)
    (simp only [task-local-id hf opt-test]) (exact found)))

;; Once the local runs are gone, I10 supplies the result part of retire-quiet.
(a/theorem retire-quiet-results [w :- World, t :- TaskRow]
  (=> (= (well-formed w) true) (= (inv-i10-task w) true)
      (= (tbl-any (run-of-local w) (:runs w)) false)
      (List.Mem t (:tasks w)) (= (:local t) true)
      (= (Nat.beq (:tag (:result t)) res-none) false))
  (intros hw hi gone hm hl)
  (cases hnone (Nat.beq (:tag (:result t)) res-none))
  (case [false] (rfl))
  (case [true]
    (simp only [inv-i10-task Bool.and_eq_true] at hi)
    (have required := (tbl-all-mem TaskRow (task-has-run w) t (:tasks w) (And.right hi) hm))
    (cases hr (run-find w (:run t)))
    (case [none] (simp only [task-has-run hnone hr Bool.not_true Bool.false_or] at required) (cases required))
    (case [some r]
      (simp only [task-has-run hnone hr Bool.not_true Bool.false_or Bool.and_eq_true] at required)
      (have of := (Nat.eq_of_beq_eq_true (And.left required)))
      (have yes (= (run-of-local w r) true))
      (simp only [run-of-local of]) (exact (local-task-at-id w t hw hm hl))
      (have mr := (tbl-find-mem RunRow run-id (:run t) r (:runs w) hr))
      (have present := (any-of-mem RunRow (run-of-local w) r (:runs w) mr yes))
      (rw [gone] at present) (cases present))))

;; A T28 acknowledgement removes its resource once no edge points to it.
(a/theorem retire-ack-edges [rid :- Nat, w :- World, z :- Nat]
  (= (:edges (ack-if rid w z)) (:edges w))
  (cases h (tbl-all (no-debtor z) (:edges w)))
  (all_goals (simp only [ack-if h]))
  (all_goals (rfl)))

(a/theorem retire-ack-removes [rid :- Nat, w :- World, z :- Nat]
  (=> (= (tbl-all (no-debtor z) (:edges w)) true)
      (= (resource-has (ack-if rid w z) z) false))
  (intro h)
  (simp only [ack-if h])
  (exact (has-del-self ResRow resource-id z (:res w))))

(a/theorem retire-ack-keeps-absent [rid :- Nat, w :- World, z :- Nat, x :- Nat]
  (=> (= (resource-has w x) false) (= (resource-has (ack-if rid w z) x) false))
  (intro h)
  (cases hu (tbl-all (no-debtor z) (:edges w)))
  (case [false] (simp only [ack-if hu]) (exact h))
  (case [true]
    (cases hx (Nat.beq z x))
    (case [true] (rw [(Eq.symm (Nat.eq_of_beq_eq_true hx))]) (exact (retire-ack-removes rid w z hu)))
    (case [false]
      (simp only [ack-if hu])
      (exact (Eq.trans (tbl-has-del-ne ResRow resource-id z x (:res w) hx) h)))))

(a/theorem retire-acks-keep-absent [rid :- Nat, x :- Nat, zs :- (List Nat)]
  (forall [w :- World]
    (=> (= (resource-has w x) false) (= (resource-has (nat-fold (ack-if rid) w zs) x) false)))
  (induction zs)
  (case [nil] (intros w h) (exact h))
  (case [cons z zs ih]
    (intros w h)
    (simp only [nat-fold])
    (exact (ih (ack-if rid w z) (retire-ack-keeps-absent rid w z x h)))))

(a/theorem retire-acks-remove-listed [rid :- Nat, x :- Nat, zs :- (List Nat)]
  (forall [w :- World]
    (=> (List.Mem x zs) (= (tbl-all (no-debtor x) (:edges w)) true)
        (= (resource-has (nat-fold (ack-if rid) w zs) x) false)))
  (induction zs)
  (case [nil] (intros w hm h) (cases hm))
  (case [cons z zs ih]
    (intros w hm h)
    (simp only [nat-fold])
    (cases hm)
    (case [head] (exact (retire-acks-keep-absent rid x zs _ (retire-ack-removes rid w x h))))
    (case [tail hm2]
      (have next (= (tbl-all (no-debtor x) (:edges (ack-if rid w z))) true))
      (rw [(retire-ack-edges rid w z)]) (exact h)
      (exact (ih (ack-if rid w z) hm2 next)))))

(a/theorem retire-pre-removes-resource [w :- World, r :- RunRow, x :- Nat]
  (=> (List.Mem x (:resources r))
      (= (tbl-all (no-debtor x) (:edges (cancel-acts w (:id r)))) true)
      (= (resource-has (retire-pre w r) x) false))
  (intros hm h)
  (exact (retire-acks-remove-listed (:id r) x (:resources r) (cancel-acts w (:id r)) hm h)))

(a/theorem cancel-fold-keeps-unselected-creditors [ids :- (List Nat), e :- EdgeRow]
  (forall [w :- World]
    (=> (List.Mem e (:edges (nat-fold drop-act w ids)))
        (And (List.Mem e (:edges w)) (= (reach-mem (:creditor e) ids) false))))
  (induction ids)
  (case [nil] (intros w he) (exact (And.intro he (rfl))))
  (case [cons id ids ih]
    (intros w he)
    (simp only [nat-fold] at he)
    (have tail := (ih (drop-act w id) he))
    (have filtered (List.Mem e (tbl-filter (cred-ne id) (:edges w))))
    (exact (And.left tail))
    (have head := (mem-filter14 EdgeRow (cred-ne id) e (:edges w) filtered))
    (have hne := (bnot-true (Nat.beq (:creditor e) id) (And.right head)))
    (apply (And.intro (And.left head)))
    (simp only [reach-mem hne (And.right tail) Bool.or_self])))

;; Every edge on a private resource must be credited to an activation of the
;; owning run. Cancelling those activations erases all such edges.
(a/defn resource-waiters-owned [w :- World, rid :- Nat, x :- Nat] Prop
  (forall [e :- EdgeRow]
    (=> (List.Mem e (:edges w)) (= (:debtor e) x)
        (Exists (fn [a :- ActRow]
          (And (List.Mem a (:acts w)) (And (= (:run a) rid) (= (:id a) (:creditor e)))))))))

(a/theorem cancel-acts-erases-owned-resource-edges [w :- World, rid :- Nat, x :- Nat]
  (=> (resource-waiters-owned w rid x)
      (= (tbl-all (no-debtor x) (:edges (cancel-acts w rid))) true))
  (intro owned)
  (apply (all-of-mem EdgeRow (no-debtor x) (:edges (cancel-acts w rid))))
  (intros e he)
  (cases same (Nat.beq (:debtor e) x))
  (case [false] (simp only [no-debtor same Bool.not_false]))
  (case [true]
    (have retained := (cancel-fold-keeps-unselected-creditors (tbl-scan act-id (act-of-run rid) (:acts w)) e w he))
    (have witness := (owned e (And.left retained) (Nat.eq_of_beq_eq_true same)))
    (cases witness)
    (case [intro a ha]
      (have ar (= (act-of-run rid a) true))
      (simp only [act-of-run (And.left (And.right ha)) Nat.beq_refl])
      (have credit (= (reach-mem (:id a) (tbl-scan act-id (act-of-run rid) (:acts w))) true))
      (exact (scan-mem ActRow act-id (act-of-run rid) a (:acts w) (And.left ha) ar))
      (rw [(And.right (And.right ha))] at credit)
      (rw [(And.right retained)] at credit)
      (cases credit))))

(a/theorem retire-pre-removes-owned-resource [w :- World, r :- RunRow, x :- Nat]
  (=> (List.Mem x (:resources r)) (resource-waiters-owned w (:id r) x)
      (= (resource-has (retire-pre w r) x) false))
  (intros hm owned)
  (exact (retire-pre-removes-resource w r x hm (cancel-acts-erases-owned-resource-edges w (:id r) x owned))))
