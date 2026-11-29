(ns ^:ansatz/lean spindel.v2.local
  "Z#77 fork-local tasks: the closure invariants of `.internal/fork-local-design.md` §7 as executable predicates.

    loc1  LOC1, fork-local closure: every task owned by a fork-local scope is fork-local (`loc1-task`), and every run
          of a fork-local task has a fork-local run scope (`loc1-run`)
    loc2  LOC2: no fork marker is owned by a fork-local scope

  Theorem: `loc1-runs`, the run half of LOC1 holds in every world (a run of a fork-local task makes its own run scope
  fork-local, `scope-local` reading the scope itself first). The task half and LOC2 are invariants of the step (T4's
  inheritance, the detach guard, the refused `(fork)` effect). The fresh-task and detach cases
  of LOC1 and the marker-admission case of LOC2 have local theorems.
  Preservation through every other
  item is the open part of the Z#77 model stage (notes/history/PLAN.md); the oracle evaluates both on every replayed world of
  the fork-local samples (oracle_test `fork-local-closure`)."
  (:require [ansatz.core :as a]
            [spindel.v2.state :refer :all]
            [spindel.v2.edits]
            [spindel.v2.retain :refer :all]
            [spindel.v2.engine :refer :all]
            [spindel.v2.inv]
            [spindel.v2.inv.copier]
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
