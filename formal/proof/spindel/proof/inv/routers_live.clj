(ns ^:ansatz/lean spindel.proof.inv.routers-live
  "The part routers-live (§4.3 routers: a registered obligation's worker has a live run, or it is owed),
  through the step on the generic tree (spindel.proof.pres.tree), kernel-checked (Init only).

  Theorems:
    step-routers-live               acts-parked w, routers-live w, routers-ok w, rule-r-safe raw -> routers-live (world-step w it)
    routers-live-workers-distinct   routers-live-rest w -> workers-distinct w (s2: running routers of distinct IDs
                                    have distinct workers; with routers-ok's distinct IDs a worker names one router)
    routers-live-rest-set-unborn    marking a world unborn keeps routers-live-rest (layer 2's `inst-world`)

  The step goes through the exempt form `routers-live-x P QL O L` (spindel.inv.routers-live): the generic tree
  restates the base proof over it, the table's own proofs (`:over`) break and repair a row where a worker's run
  ends before its obligation is raised, and Rule R keeps every run that is not done and the task it runs.
  The part's predicate and its exempt form are in spindel.inv.routers-live."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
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
            [spindel.proof.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.proof.engine :refer :all]
            [spindel.inv.rank :refer :all]
            [spindel.proof.inv.rank :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.proof.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.proof.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.proof.inv :refer :all]
            [spindel.proof.pres.part :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.proof.inv.copier :refer :all]
            [spindel.inv.i1-owners :refer :all]
            [spindel.proof.inv.i1-owners :refer :all]
            [spindel.inv.i1-runs :refer :all]
            [spindel.proof.inv.i1-runs :refer :all]
            [spindel.completion.quiet :refer :all]
            [spindel.proof.completion.quiet :refer :all]
            [spindel.inv.routers-live :refer :all]
            [spindel.proof.pres.tree :as tree]))

;; ---------------------------------------------------------------------------
;; 1. The part. `routers-live-rest` (spindel.inv.routers-live): every running router's worker is ID + 4 and
;;    is a task with a live run, or the world is unborn and the router's ID is owed; every other router names
;;    worker 0. Its exempt form `routers-live-x P QL O L` (with routers-ok) is read through the view `rl-view`;
;;    the part at commit is `routers-live-x [] [] []`.
;; ---------------------------------------------------------------------------

(a/theorem routers-live-x-rest-frame [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, w2 :- World]
  (=> (= (rl-view w2) (rl-view w)) (= (routers-live-x-rest P QL O L w2) (routers-live-x-rest P QL O L w)))
  (intro e) (simp only [routers-live-x-rest e]))
(a/theorem routers-live-x-well-formed [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World]
  (=> (= (routers-live-x P QL O L w) true) (= (well-formed w) true))
  (intro h) (simp only [routers-live-x Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem routers-live-x-rest-of [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x-rest P QL O L w) true))
  (intro h) (simp only [routers-live-x Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem routers-live-x-intro [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World]
  (=> (= (well-formed w) true) (= (routers-live-x-rest P QL O L w) true) (= (routers-live-x P QL O L w) true))
  (intros h1 h2) (simp only [routers-live-x h1 h2 Bool.and_self]))
(a/theorem routers-live-x-parts [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World]
  (=> (= (routers-live-x P QL O L w) true) (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (routers-live-x-well-formed P QL O L w h))))
;; a view-keeping edit
(a/theorem routers-live-x-view [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, w2 :- World]
  (=> (= (rl-view w2) (rl-view w)) (= (well-formed w2) true) (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L w2) true))
  (intros e h2 h)
  (exact (routers-live-x-intro P QL O L w2 h2 (Eq.trans (routers-live-x-rest-frame P QL O L w w2 e) (routers-live-x-rest-of P QL O L w h)))))

;; ---------------------------------------------------------------------------
;; 2. The view under the row edits that keep its keys
;; ---------------------------------------------------------------------------

(a/theorem task-lks-upd [x :- Nat, f :- (=> TaskRow TaskRow), hk :- (forall [t :- TaskRow] (= (task-lk (f t)) (task-lk t))),
                         ts :- (List TaskRow)]
  (= (task-lks (tbl-upd task-id x f ts)) (task-lks ts))
  (induction ts)
  (case [nil] (simp only [tbl-upd task-lks]))
  (case [cons h t ih]
    (cases hx (Nat.beq (task-id h) x))
    (case [false] (simp only [tbl-upd hx task-lks ih]))
    (case [true] (simp only [tbl-upd hx task-lks ih (hk h)]))))
(a/theorem router-lks-upd [x :- Nat, f :- (=> RouterRow RouterRow), hk :- (forall [y :- RouterRow] (= (router-lk (f y)) (router-lk y))),
                           xs :- (List RouterRow)]
  (= (router-lks (tbl-upd router-id x f xs)) (router-lks xs))
  (induction xs)
  (case [nil] (simp only [tbl-upd router-lks]))
  (case [cons h t ih]
    (cases hx (Nat.beq (router-id h) x))
    (case [false] (simp only [tbl-upd hx router-lks ih]))
    (case [true] (simp only [tbl-upd hx router-lks ih (hk h)]))))

(a/theorem routers-live-x-run-upd [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- Nat, f :- (=> RunRow RunRow),
                                   hf :- (forall [r :- RunRow] (= (run-id (f r)) (run-id r))),
                                   hk :- (forall [r :- RunRow] (= (run-key (f r)) (run-key r)))]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (run-upd w x f)) true))
  (intro h)
  (have e (= (rl-view (run-upd w x f)) (rl-view w)))
  (simp only [rl-view run-upd set-runs (run-keys-upd x f hk (:runs w))])
  (exact (routers-live-x-view P QL O L w _ e (well-formed-run-upd w x f hf (routers-live-x-well-formed P QL O L w h)) h)))
(a/theorem routers-live-x-task-upd [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- Nat, f :- (=> TaskRow TaskRow),
                                    hf :- (forall [t :- TaskRow] (= (task-id (f t)) (task-id t))),
                                    hk :- (forall [t :- TaskRow] (= (task-lk (f t)) (task-lk t)))]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (task-upd w x f)) true))
  (intro h)
  (have e (= (rl-view (task-upd w x f)) (rl-view w)))
  (simp only [rl-view task-upd set-tasks (task-lks-upd x f hk (:tasks w))])
  (exact (routers-live-x-view P QL O L w _ e (well-formed-task-upd w x f hf (routers-live-x-well-formed P QL O L w h)) h)))
(a/theorem routers-live-x-router-upd [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- Nat, f :- (=> RouterRow RouterRow),
                                      hk :- (forall [y :- RouterRow] (= (router-lk (f y)) (router-lk y)))]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (router-upd w x f)) true))
  (intro h)
  (have e (= (rl-view (router-upd w x f)) (rl-view w)))
  (simp only [rl-view router-upd set-routers (router-lks-upd x f hk (:routers w))])
  (exact (routers-live-x-view P QL O L w _ e (well-formed-router-upd w x f (routers-live-x-well-formed P QL O L w h)) h)))

;; ---------------------------------------------------------------------------
;; 3. The view grows: more tasks, more live runs, a larger allocator keep the part (same routers, unborn, owed)
;; ---------------------------------------------------------------------------

(a/theorem bimp-and [a :- Bool, b :- Bool, c :- Bool, d :- Bool]
  (=> (=> (= a true) (= c true)) (=> (= b true) (= d true)) (= (Bool.and a b) true) (= (Bool.and c d) true))
  (intros f g h) (simp only [Bool.and_eq_true] at h) (simp only [Bool.and_eq_true]) (exact (And.intro (f (And.left h)) (g (And.right h)))))
(a/theorem bimp-or [a :- Bool, b :- Bool, c :- Bool, d :- Bool]
  (=> (=> (= a true) (= c true)) (=> (= b true) (= d true)) (= (Bool.or a b) true) (= (Bool.or c d) true))
  (intros f g h) (simp only [Bool.or_eq_true] at h) (simp only [Bool.or_eq_true])
  (cases h) (case [inl p] (exact (Or.inl (f p)))) (case [inr p] (exact (Or.inr (g p)))))
(a/theorem bimp-id [a :- Bool] (=> (= a true) (= a true)) (intro h) (exact h))

(a/theorem xk-live-x-mono [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, v2 :- RLView, x :- RouterLK]
  (=> (= (:unborn v2) (:unborn v)) (= (:owed v2) (:owed v))
      (forall [k :- Nat] (=> (= (v-task v k) true) (= (v-task v2 k) true)))
      (forall [k :- Nat] (=> (= (v-live v k) true) (= (v-live v2 k) true)))
      (forall [k :- Nat] (=> (= (v-local v k) true) (= (v-local v2 k) true)))
      (= (xk-live-x P QL O L v x) true) (= (xk-live-x P QL O L v2 x) true))
  (intros eu eo ht hl hc h)
  (cases hs (Nat.beq (:state x) rs-running))
  (case [false] (simp only [xk-live-x xk-live xk-ex hs Bool.false_and Bool.or_false] at h) (simp only [xk-live-x xk-live xk-ex hs Bool.false_and Bool.or_false]) (exact h))
  (case [true]
    (simp only [xk-live-x xk-live xk-ex hs Bool.true_and] at h) (simp only [xk-live-x xk-live xk-ex hs Bool.true_and eu eo])
    (exact (bimp-or _ _ _ _
             (bimp-and _ _ _ _ (bimp-id _) (bimp-or _ _ _ _ (bimp-and _ _ _ _ (ht _) (hl _)) (bimp-id _)))
             (bimp-and _ _ _ _ (bimp-id _) (bimp-or _ _ _ _ (bimp-and _ _ _ _ (bimp-id _) (ht _)) (bimp-or _ _ _ _ (bimp-and _ _ _ _ (bimp-id _) (hc _)) (bimp-id _))))
             h))))

(a/theorem xk-below-mono [n :- Nat, m :- Nat, x :- RouterLK] (=> (<= n m) (= (xk-below n x) true) (= (xk-below m x) true))
  (intros le h) (simp only [xk-below Nat.blt_eq] at h) (simp only [xk-below Nat.blt_eq]) (omega))

(a/theorem rl-ok-mono [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, v2 :- RLView]
  (=> (= (:xs v2) (:xs v)) (<= (:n v) (:n v2)) (= (:unborn v2) (:unborn v)) (= (:owed v2) (:owed v))
      (forall [k :- Nat] (=> (= (v-task v k) true) (= (v-task v2 k) true)))
      (forall [k :- Nat] (=> (= (v-live v k) true) (= (v-live v2 k) true)))
      (forall [k :- Nat] (=> (= (v-local v k) true) (= (v-local v2 k) true)))
      (= (rl-ok P QL O L v) true) (= (rl-ok P QL O L v2) true))
  (intros ex le eu eo ht hl hc h)
  (simp only [rl-ok Bool.and_eq_true] at h) (simp only [rl-ok Bool.and_eq_true ex])
  (exact (And.intro (tbl-all-mono RouterLK (xk-below (:n v)) (xk-below (:n v2)) (fn [y :- RouterLK, q :- (= (xk-below (:n v) y) true)] (xk-below-mono _ _ y le q)) _ (And.left h))
           (And.intro (And.left (And.right h))
             (tbl-all-mono RouterLK (xk-live-x P QL O L v) (xk-live-x P QL O L v2)
               (fn [y :- RouterLK, q :- (= (xk-live-x P QL O L v y) true)] (xk-live-x-mono P QL O L v v2 y eu eo ht hl hc q)) _ (And.right (And.right h)))))))

;; the same view but its allocator
(a/defn rl-view-n [v :- RLView, n :- Nat] RLView (RLView.mk (:rks v) (:tks v) (:xs v) (:unborn v) (:owed v) n))
(a/theorem rl-ok-grow [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, n :- Nat]
  (=> (<= (:n v) n) (= (rl-ok P QL O L v) true) (= (rl-ok P QL O L (rl-view-n v n)) true))
  (intros le h)
  (exact (rl-ok-mono P QL O L v (rl-view-n v n) (rfl) le (rfl) (rfl)
           (fn [k :- Nat, q :- (= (v-task v k) true)] q) (fn [k :- Nat, q :- (= (v-live v k) true)] q)
           (fn [k :- Nat, q :- (= (v-local v k) true)] q) h)))
(a/theorem routers-live-x-rest-bump [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World]
  (=> (= (routers-live-x-rest P QL O L w) true) (= (routers-live-x-rest P QL O L (bump w)) true))
  (intro h)
  (have e (= (rl-view (bump w)) (rl-view-n (rl-view w) (+ (:next-id w) 1)))) (rfl)
  (simp only [routers-live-x-rest e])
  (exact (rl-ok-grow P QL O L (rl-view w) _ (Nat.le_succ (:next-id w)) h)))

;; ---------------------------------------------------------------------------
;; 4. The view's readings are the rows' (task-has, task-local-id, worker-live, router-live)
;; ---------------------------------------------------------------------------

(a/theorem has-task-lks [k :- Nat, ts :- (List TaskRow)] (= (tbl-has task-lk-id k (task-lks ts)) (tbl-has task-id k ts))
  (induction ts)
  (case [nil] (simp only [task-lks tbl-has]))
  (case [cons h t ih] (simp only [task-lks tbl-has task-lk-id task-lk task-id ih])))
(a/theorem local-task-lks [k :- Nat, ts :- (List TaskRow)]
  (= (opt-test task-lk-local (tbl-find task-lk-id k (task-lks ts))) (opt-test task-is-local (tbl-find task-id k ts)))
  (induction ts)
  (case [nil] (simp only [task-lks tbl-find opt-test]))
  (case [cons h t ih]
    (cases hx (Nat.beq (task-id h) k))
    (case [true]
      (have hx2 (= (Nat.beq (task-lk-id (task-lk h)) k) true)) (exact hx)
      (simp only [task-lks tbl-find hx hx2]))
    (case [false]
      (have hx2 (= (Nat.beq (task-lk-id (task-lk h)) k) false)) (exact hx)
      (simp only [task-lks tbl-find hx hx2 ih]))))
(a/theorem v-task-view [w :- World, k :- Nat] (= (v-task (rl-view w) k) (task-has w k))
  (simp only [v-task rl-view task-has has-task-lks]))
(a/theorem v-local-view [w :- World, k :- Nat] (= (v-local (rl-view w) k) (task-local-id w k))
  (simp only [v-local rl-view task-local-id task-find local-task-lks]))
(a/theorem v-live-view [w :- World, k :- Nat] (= (v-live (rl-view w) k) (worker-live w k))
  (simp only [v-live rl-view worker-live any-run-keys]))
(a/theorem xk-live-view [w :- World, x :- RouterRow] (= (xk-live (rl-view w) (router-lk x)) (router-live w x))
  (simp only [xk-live router-live router-lk v-task-view v-live-view]))

;; a task-local worker is a task; a task's ID is below the allocator
(a/theorem v-local-task [v :- RLView, k :- Nat] (=> (= (v-local v k) true) (= (v-task v k) true))
  (intro h)
  (simp only [v-local] at h) (simp only [v-task])
  (cases hf (tbl-find task-lk-id k (:tks v)))
  (case [none] (simp [hf opt-test] at h))
  (case [some t] (exact (tbl-find-has TaskLK task-lk-id k t _ hf))))
(a/theorem task-below [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (task-has w x) true) (< x (:next-id w)))
  (intros h hc)
  (have hb := (ids-below-of w h))
  (simp only [all-ids tbl-all-nat-app Bool.and_eq_true] at hb)
  (have hm (= (nat-mem x (tbl-ids task-id (:tasks w))) true)) (rw [nat-mem-ids]) (exact hc)
  (have r := (all-nat-mem (id-in-range (:next-id w)) x _ (And.left (And.right (And.right hb))) hm))
  (simp only [id-in-range Bool.and_eq_true Nat.blt_eq] at r)
  (exact (And.right r)))

;; ---- the fresh inserts
(a/theorem tbl-has-cons-of [A :- Type, idf :- (=> A Nat), k :- Nat, a :- A, xs :- (List A)]
  (=> (= (tbl-has idf k xs) true) (= (tbl-has idf k (List.cons A a xs)) true))
  (intro h) (cases hx (Nat.beq (idf a) k)) (all_goals (simp only [tbl-has hx h])))
(a/theorem tbl-any-cons-of [A :- Type, p :- (=> A Bool), a :- A, xs :- (List A)]
  (=> (= (tbl-any p xs) true) (= (tbl-any p (List.cons A a xs)) true))
  (intro h) (simp only [tbl-any h Bool.or_true]))
(a/theorem tbl-find-cons-other [A :- Type, idf :- (=> A Nat), k :- Nat, a :- A, xs :- (List A)]
  (=> (= (Nat.beq (idf a) k) false) (= (tbl-find idf k (List.cons A a xs)) (tbl-find idf k xs)))
  (intro h) (simp only [tbl-find h]))
(a/theorem routers-live-x-rest-task-ins [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, r :- TaskRow]
  (=> (= (task-id r) (:next-id w)) (= (well-formed w) true) (= (routers-live-x-rest P QL O L w) true)
      (= (routers-live-x-rest P QL O L (bump (task-ins w r))) true))
  (intros hr hs h)
  (simp only [routers-live-x-rest] at h) (simp only [routers-live-x-rest])
  (apply (rl-ok-mono P QL O L (rl-view w) (rl-view (bump (task-ins w r))) (rfl) (Nat.le_succ (:next-id w)) (rfl) (rfl)))
  (intros k q) (exact (tbl-has-cons-of TaskLK task-lk-id k (task-lk r) _ q))
  (intros k q) (exact q)
  (intros k q)
  (have ht := (v-local-task _ k q))
  (rw [v-task-view] at ht)
  (have lt := (task-below w k hs ht))
  (have hx (= (Nat.beq (task-lk-id (task-lk r)) k) false))
  (have e (= (task-lk-id (task-lk r)) (:next-id w))) (exact hr)
  (rw [e]) (apply beq-false-of-ne) (omega)
  (have ef := (tbl-find-cons-other TaskLK task-lk-id k (task-lk r) (task-lks (:tasks w)) hx))
  (simp only [v-local rl-view bump task-ins set-next-id set-tasks tbl-ins task-lks ef])
  (exact q)
  (exact h))
(a/theorem routers-live-x-rest-run-ins [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, r :- RunRow]
  (=> (= (routers-live-x-rest P QL O L w) true) (= (routers-live-x-rest P QL O L (bump (run-ins w r))) true))
  (intro h)
  (simp only [routers-live-x-rest] at h) (simp only [routers-live-x-rest])
  (apply (rl-ok-mono P QL O L (rl-view w) (rl-view (bump (run-ins w r))) (rfl) (Nat.le_succ (:next-id w)) (rfl) (rfl)))
  (intros k q) (exact q)
  (intros k q) (exact (tbl-any-cons-of RunKey (rk-live-of k) (run-key r) _ q))
  (intros k q) (exact q)
  (exact h))

;; ---- a run made alive (resume, park): more witnesses
(a/theorem routers-live-x-run-upd-up [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- Nat, f :- (=> RunRow RunRow),
                                      hf :- (forall [r :- RunRow] (= (run-id (f r)) (run-id r))),
                                      hk :- (forall [r :- RunRow] (= (run-key (f r)) (RunKey.mk (:id r) (:of r) true)))]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (run-upd w x f)) true))
  (intro h)
  (have hc (forall [r :- RunRow] (= (run-key (f r)) (run-key-up (run-key r))))) (intro r) (exact (hk r))
  (have e (= (run-keys (:runs (run-upd w x f))) (tbl-upd run-key-id x run-key-up (run-keys (:runs w)))))
  (exact (run-keys-upd-g x f run-key-up hc (:runs w)))
  (have hr (= (routers-live-x-rest P QL O L (run-upd w x f)) true))
  (simp only [routers-live-x-rest])
  (apply (rl-ok-mono P QL O L (rl-view w) (rl-view (run-upd w x f)) (rfl) (Nat.le_refl (:next-id w)) (rfl) (rfl)))
  (intros k q) (exact q)
  (intros k q)
  (simp only [v-live rl-view e])
  (apply (any-upd-mono RunKey run-key-id x run-key-up (rk-live-of k) _ (run-keys (:runs w)) q))
  (intros a qa) (simp only [rk-live-of Bool.and_eq_true] at qa) (simp only [rk-live-of run-key-up (And.right qa) Bool.and_self])
  (intros k q) (exact q)
  (exact (routers-live-x-rest-of P QL O L w h))
  (exact (routers-live-x-intro P QL O L _ (well-formed-run-upd w x f hf (routers-live-x-well-formed P QL O L w h)) hr)))

;; ---------------------------------------------------------------------------
;; 5. The bundle on the generic tree: its view, its cells
;; ---------------------------------------------------------------------------

(def GRL (mk-bundle 'routers-live-x '[P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool] "routers-live-x-"
           {'well-formed-run-upd ['(fn [r :- RunRow] (Eq.refl (run-key r))) 4]
            'well-formed-task-upd ['(fn [t :- TaskRow] (Eq.refl (task-lk t))) 4]
            'well-formed-router-upd ['(fn [y :- RouterRow] (Eq.refl (router-lk y))) 3]}))
(swap! (:renames GRL) assoc 'well-formed-parts 'routers-live-x-parts)
(defpart GRL
  :reads '[runs tasks routers unborn owed next-id]
  :cells (into {'well-formed-run-upd 'routers-live-x-run-upd              ; keeps the run key
                'well-formed-task-upd 'routers-live-x-task-upd            ; keeps the task's ID and locality
                'well-formed-router-upd 'routers-live-x-router-upd        ; keeps the router's ID, state and worker
                'well-formed-bump '(routers-live-x-rest-bump P QL O L w R)   ; routers-ok only gains room
                'well-formed-task-ins-fresh '(routers-live-x-rest-task-ins P QL O L w r h0 (routers-live-x-well-formed P QL O L w h1) R)
                'well-formed-run-ins-fresh '(routers-live-x-rest-run-ins P QL O L w r R)
                'well-formed-insert-edge-fresh '(routers-live-x-rest-bump P QL O L (insert-edge w (edge-set-id (:next-id w) e)) (Eq.trans (rfl) R))}
               (for [o '[well-formed-source-ins-fresh well-formed-fork-ins-fresh well-formed-resource-ins-fresh well-formed-scope-ins-fresh
                         well-formed-comp-ins-fresh well-formed-act-ins-fresh]]      ; a row the part does not read, and bump
                 [o (list 'routers-live-x-rest-bump 'P 'QL 'O 'L (list (symbol (str/replace (subs (name o) 12) "-fresh" "")) 'w 'r)
                          (list 'Eq.trans '(rfl) 'R))])))

;; ---------------------------------------------------------------------------
;; 6. The table: where the part's own proof replaces the generic one, and the facts it takes
;; ---------------------------------------------------------------------------

(tree/part! GRL
  :sites '{[well-formed-run-upd run-wake]      (routers-live-x-run-upd P QL O L w x run-wake hf run-wake-run-key h0)   ; resume: key kept
           [well-formed-run-upd run-park-row]  (routers-live-x-run-upd-up P QL O L w x run-park-row hf               ; park: alive goes up
                                                 (fn [r :- RunRow] (Eq.refl (RunKey.mk (:id r) (:of r) true))) h0)
           [well-formed-run-upd run-tick-park] (routers-live-x-run-upd-up P QL O L w x run-tick-park hf              ; take, parked: same
                                                 (fn [r :- RunRow] (Eq.refl (RunKey.mk (:id r) (:of r) true))) h0)}
  :over '{well-formed-oblig-run          routers-live-x-oblig-run-hand          ; R's row: not running, worker 0
          well-formed-oblig-raise        routers-live-x-oblig-raise-hand        ; unborn: owed only grows
          well-formed-cancel-run-local   routers-live-x-cancel-run-local-hand   ; T14 local: break at the run's cancel, repair at debtor-side
          well-formed-retire-run         routers-live-x-retire-run-hand         ; T13: the dead run goes
          well-formed-t12-complete       routers-live-x-t12-complete-hand       ; T12: break at complete-raw, repair at oblig-done
          well-formed-t28-retire-local   routers-live-x-t28-retire-local-hand   ; T28: the local runs retire, oblig-locals repairs
          well-formed-act-owed           routers-live-x-act-owed-hand           ; activation: the owed obligations run
          well-formed-router-rows        routers-live-x-router-rows-hand        ; a new router: break at its row, repair at its worker's run
          well-formed-t-router-sealed    routers-live-x-t-router-sealed-hand    ; a sealed router: not running, worker 0
          ;; the other callers of router-upd: their row functions keep the router key (a cell with an extra argument
          ;; is not dispatched per row function)
          well-formed-drop-router-handle routers-live-x-drop-router-handle-hand
          well-formed-sub-enqueue        routers-live-x-sub-enqueue-hand
          well-formed-t-router-serve     routers-live-x-t-router-serve-hand
          well-formed-t-router-stage     routers-live-x-t-router-stage-hand
          well-formed-zero-handles       routers-live-x-zero-handles-hand
          well-formed-inherit-zero       routers-live-x-inherit-zero-hand}
  :ctx '{well-formed-oblig-run          [(= (Nat.beq tag rs-running) false)]
         well-formed-oblig-raise        [(= (Nat.beq tag rs-running) false)]
         well-formed-cancel-run-local   [(List.Mem r (:runs w))]
         well-formed-retire-run         [(List.Mem r (:runs w)) (= (run-alive r) false)]}
  :pass '{well-formed-oblig-done    {well-formed-oblig-raise [(done-tag-stops x res)]}
          well-formed-debtor-side   {well-formed-oblig-worker [cancelled-stops]}
          well-formed-oblig-local   {well-formed-oblig-raise [cancelled-stops]}
          well-formed-oblig-running {well-formed-oblig-run [cancelled-stops]}
          well-formed-job-apply     {well-formed-cancel-run-local [(tbl-find-mem RunRow run-id rid r (:runs w) hf)]
                                     well-formed-retire-run [(tbl-find-mem RunRow run-id rid r (:runs w) hf) (retirable-dead r ha)]}})

;; the obligation's tails and replies: sources, deliveries and wakes (they keep the run and task keys and the routers)
(tree/restate! GRL '[well-formed-oblig-tails well-formed-oblig-replies])

;; ---------------------------------------------------------------------------
;; 7. The obligation: R's row takes a tag that is not running and worker 0
;; ---------------------------------------------------------------------------

(a/theorem router-lks-upd-g [x :- Nat, f :- (=> RouterRow RouterRow), g :- (=> RouterLK RouterLK),
                             hc :- (forall [y :- RouterRow] (= (router-lk (f y)) (g (router-lk y)))), xs :- (List RouterRow)]
  (= (router-lks (tbl-upd router-id x f xs)) (tbl-upd router-lk-id x g (router-lks xs)))
  (induction xs)
  (case [nil] (simp only [tbl-upd router-lks]))
  (case [cons h t ih]
    (cases hx (Nat.beq (router-id h) x))
    (case [false]
      (have hx2 (= (Nat.beq (router-lk-id (router-lk h)) x) false)) (exact hx)
      (simp only [tbl-upd hx router-lks hx2 ih]))
    (case [true]
      (have hx2 (= (Nat.beq (router-lk-id (router-lk h)) x) true)) (exact hx)
      (simp only [tbl-upd hx router-lks hx2 ih (hc h)]))))

(a/defn lk-done [tag :- Nat, k :- RouterLK] RouterLK (RouterLK.mk (:id k) tag 0))
(a/theorem xk-live-done [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, tag :- Nat, r :- RouterLK]
  (=> (= (Nat.beq tag rs-running) false) (= (xk-live-x P QL O L v (lk-done tag r)) true))
  (intro ht) (simp only [xk-live-x xk-live lk-done ht Nat.beq_refl Bool.true_or]))
(a/theorem rl-ok-done [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, x :- Nat, tag :- Nat]
  (=> (= (Nat.beq tag rs-running) false) (= (rl-ok P QL O L v) true)
      (= (rl-ok P QL O L (RLView.mk (:rks v) (:tks v) (tbl-upd router-lk-id x (lk-done tag) (:xs v)) (:unborn v) (:owed v) (:n v))) true))
  (intros ht h)
  (simp only [rl-ok Bool.and_eq_true] at h)
  (have hid (forall [k :- RouterLK] (= (router-lk-id (lk-done tag k)) (router-lk-id k)))) (intro k) (rfl)
  (simp only [rl-ok Bool.and_eq_true (tbl-ids-upd RouterLK router-lk-id x (lk-done tag) hid (:xs v))])
  (refine' (And.intro _ (And.intro (And.left (And.right h)) _)))
  (exact (tbl-all-upd RouterLK router-lk-id x (lk-done tag) (xk-below (:n v)) (xk-below (:n v))
           (fn [r :- RouterLK, q :- (= (xk-below (:n v) r) true), e :- (= (Nat.beq (router-lk-id r) x) true)] q)
           (fn [r :- RouterLK, q :- (= (xk-below (:n v) r) true), e :- (= (Nat.beq (router-lk-id r) x) false)] q) _ (And.left h)))
  (exact (tbl-all-upd RouterLK router-lk-id x (lk-done tag) (xk-live-x P QL O L v) (xk-live-x P QL O L (RLView.mk (:rks v) (:tks v) (tbl-upd router-lk-id x (lk-done tag) (:xs v)) (:unborn v) (:owed v) (:n v)))
           (fn [r :- RouterLK, q :- (= (xk-live-x P QL O L v r) true), e :- (= (Nat.beq (router-lk-id r) x) true)]
             (xk-live-done P QL O L _ tag r ht))
           (fn [r :- RouterLK, q :- (= (xk-live-x P QL O L v r) true), e :- (= (Nat.beq (router-lk-id r) x) false)] q) _ (And.right (And.right h)))))

(a/theorem routers-live-x-router-done [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- Nat, tag :- Nat]
  (=> (= (Nat.beq tag rs-running) false) (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (router-upd w x (router-done-row tag))) true))
  (intros ht h)
  (have hc (forall [y :- RouterRow] (= (router-lk (router-done-row tag y)) (lk-done tag (router-lk y))))) (intro y) (rfl)
  (have e (= (rl-view (router-upd w x (router-done-row tag)))
             (RLView.mk (:rks (rl-view w)) (:tks (rl-view w)) (tbl-upd router-lk-id x (lk-done tag) (:xs (rl-view w))) (:unborn (rl-view w)) (:owed (rl-view w)) (:n (rl-view w)))))
  (simp only [rl-view router-upd set-routers (router-lks-upd-g x (router-done-row tag) (lk-done tag) hc (:routers w))])
  (have hr (= (routers-live-x-rest P QL O L (router-upd w x (router-done-row tag))) true))
  (simp only [routers-live-x-rest e])
  (exact (rl-ok-done P QL O L (rl-view w) x tag ht (routers-live-x-rest-of P QL O L w h)))
  (exact (routers-live-x-intro P QL O L _ (well-formed-router-upd w x (router-done-row tag) (routers-live-x-well-formed P QL O L w h)) hr)))

(a/theorem routers-live-x-oblig-run-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (Nat.beq tag rs-running) false) (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (oblig-run w x tag v)) true))
  (intros ht h)
  (simp only [oblig-run])
  (exact (routers-live-x-router-done P QL O L _ (:id x) tag ht
           (routers-live-x-oblig-replies P QL O L _ x (routers-live-x-oblig-tails P QL O L _ v w x h)))))

;; unborn: the ID joins `owed` (owe-ins keeps every member)
(a/theorem owe-ins-keeps [x :- Nat, y :- Nat, xs :- (List Nat)] (=> (= (nat-mem y xs) true) (= (nat-mem y (owe-ins x xs)) true))
  (induction xs)
  (case [nil] (intro h) (simp [nat-mem] at h))
  (case [cons h t ih]
    (intro hm)
    (cases e1 (Nat.beq x h))
    (case [true] (simp only [owe-ins e1]) (exact hm))
    (case [false]
      (cases e2 (Nat.blt x h))
      (case [true] (simp only [owe-ins e1 e2]) (exact (nat-mem-cons-of y x _ hm)))
      (case [false]
        (simp only [owe-ins e1 e2])
        (cases e3 (Nat.beq h y))
        (case [true] (simp only [nat-mem e3]))
        (case [false] (simp only [nat-mem e3] at hm) (simp only [nat-mem e3 (ih hm)]))))))
(a/theorem xk-live-x-owed [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, os :- (List Nat), x :- RouterLK]
  (=> (forall [y :- Nat] (=> (= (nat-mem y (:owed v)) true) (= (nat-mem y os) true)))
      (= (xk-live-x P QL O L v x) true)
      (= (xk-live-x P QL O L (RLView.mk (:rks v) (:tks v) (:xs v) (:unborn v) os (:n v)) x) true))
  (intros hk h)
  (cases hs (Nat.beq (:state x) rs-running))
  (case [false] (simp only [xk-live-x xk-live xk-ex hs Bool.false_and Bool.or_false] at h) (simp only [xk-live-x xk-live xk-ex hs Bool.false_and Bool.or_false]) (exact h))
  (case [true]
    (simp only [xk-live-x xk-live xk-ex hs Bool.true_and] at h) (simp only [xk-live-x xk-live xk-ex hs Bool.true_and v-task v-live v-local])
    (exact (bimp-or _ _ _ _
             (bimp-and _ _ _ _ (bimp-id _) (bimp-or _ _ _ _ (bimp-id _) (bimp-and _ _ _ _ (bimp-id _) (hk _))))
             (bimp-id _) h))))
(a/theorem routers-live-x-oblig-raise-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (Nat.beq tag rs-running) false) (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (oblig-raise w x tag v)) true))
  (intros ht h)
  (cases hu (:unborn w))
  (case [false] (simp only [oblig-raise hu]) (exact (routers-live-x-oblig-run-hand P QL O L w x tag v ht h)))
  (case [true]
    (simp only [oblig-raise hu])
    (have hr (= (routers-live-x-rest P QL O L (set-owed w (owe-ins (:id x) (:owed w)))) true))
    (have q := (routers-live-x-rest-of P QL O L w h))
    (simp only [routers-live-x-rest rl-ok Bool.and_eq_true] at q)
    (simp only [routers-live-x-rest rl-ok Bool.and_eq_true])
    (refine' (And.intro (And.left q) (And.intro (And.left (And.right q)) _)))
    (exact (tbl-all-mono RouterLK (xk-live-x P QL O L (rl-view w)) _
             (fn [y :- RouterLK, qy :- (= (xk-live-x P QL O L (rl-view w) y) true)]
               (xk-live-x-owed P QL O L (rl-view w) (owe-ins (:id x) (:owed w)) y (fn [z :- Nat, m :- (= (nat-mem z (:owed w)) true)] (owe-ins-keeps (:id x) z (:owed w) m)) qy))
             _ (And.right (And.right q))))
    (exact (routers-live-x-intro P QL O L _ (well-formed-set-owed w _ (routers-live-x-well-formed P QL O L w h)) hr))))

;; ---------------------------------------------------------------------------
;; 8. A row read in two cases: stopped (worker 0, whatever the exemptions), running (the s3 equation and
;;    the witnesses); the Boolean steps of the breaks and the repairs (closed by cases)
;; ---------------------------------------------------------------------------

(a/theorem xk-stop [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, x :- RouterLK]
  (=> (= (Nat.beq (:state x) rs-running) false) (= (xk-live-x P QL O L v x) (Nat.beq (:worker x) 0)))
  (intro hs) (simp only [xk-live-x xk-live xk-ex hs Bool.false_and Bool.or_false]))
(a/theorem xk-go [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, x :- RouterLK]
  (=> (= (Nat.beq (:state x) rs-running) true)
      (= (xk-live-x P QL O L v x)
         (Bool.or (Bool.and (Nat.beq (:worker x) (+ (:id x) 4))
                            (Bool.or (Bool.and (v-task v (:worker x)) (v-live v (:worker x))) (Bool.and (:unborn v) (nat-mem (:id x) (:owed v)))))
                  (Bool.and (Nat.beq (:worker x) (+ (:id x) 4))
                            (Bool.or (Bool.and (nat-mem (:worker x) P) (v-task v (:worker x)))
                                     (Bool.or (Bool.and (Bool.or L (nat-mem (:id x) QL)) (v-local v (:worker x))) (nat-mem (:id x) O)))))))
  (intro hs) (simp only [xk-live-x xk-live xk-ex hs Bool.true_and]))
(a/theorem xk-live-go [v :- RLView, x :- RouterLK]
  (=> (= (Nat.beq (:state x) rs-running) true)
      (= (xk-live v x)
         (Bool.and (Nat.beq (:worker x) (+ (:id x) 4))
                   (Bool.or (Bool.and (v-task v (:worker x)) (v-live v (:worker x))) (Bool.and (:unborn v) (nat-mem (:id x) (:owed v)))))))
  (intro hs) (simp only [xk-live hs]))
(a/theorem bimpl-app [h :- Bool, g :- Bool] (=> (= (Bool.or (Bool.not h) g) true) (= h true) (= g true))
  (intros i hh) (simp only [hh Bool.not_true Bool.false_or] at i) (exact i))

;; Boolean steps: (c, h) -> g, closed by cases
(a/theorem bimpl2-app [c :- Bool, h :- Bool, g :- Bool] (=> (= (Bool.or (Bool.not c) (Bool.or (Bool.not h) g)) true) (= c true) (= h true) (= g true))
  (intros i hc hh) (simp only [hc hh Bool.not_true Bool.false_or] at i) (exact i))
;; the run of worker k ends: its routers' witness may go, the worker joins P
(a/theorem taut-kill [a :- Bool, t :- Bool, v :- Bool, v2 :- Bool, u :- Bool, mp :- Bool, kb :- Bool, r :- Bool]
  (= (Bool.or (Bool.not (Bool.or kb (Bool.or (Bool.not v) v2)))
       (Bool.or (Bool.not (Bool.or (Bool.and a (Bool.or (Bool.and t v) u)) (Bool.and a (Bool.or (Bool.and mp t) r))))
                (Bool.or (Bool.and a (Bool.or (Bool.and t v2) u)) (Bool.and a (Bool.or (Bool.and (Bool.or kb mp) t) r)))))
     true)
  (cases a) (all_goals (cases t)) (all_goals (cases v)) (all_goals (cases v2)) (all_goals (cases u)) (all_goals (cases mp))
  (all_goals (cases kb)) (all_goals (cases r)) (all_goals (rfl)))
;; a drop of the worker k from P: the row is live, or it is not k's, or it lacks the task
(a/theorem taut-drop-p [l :- Bool, a :- Bool, kb :- Bool, mp :- Bool, t :- Bool, r :- Bool]
  (= (Bool.or (Bool.not (Bool.or (Bool.not kb) (Bool.or l (Bool.not t))))
       (Bool.or (Bool.not (Bool.or l (Bool.and a (Bool.or (Bool.and (Bool.or kb mp) t) r))))
                (Bool.or l (Bool.and a (Bool.or (Bool.and mp t) r)))))
     true)
  (cases l) (all_goals (cases a)) (all_goals (cases kb)) (all_goals (cases mp)) (all_goals (cases t)) (all_goals (cases r)) (all_goals (rfl)))
;; a drop of the worker k from P into L: k is fork-local
(a/theorem taut-drop-pl [l :- Bool, a :- Bool, kb :- Bool, mp :- Bool, t :- Bool, mq :- Bool, loc :- Bool, mo :- Bool]
  (= (Bool.or (Bool.not (Bool.or (Bool.not kb) loc))
       (Bool.or (Bool.not (Bool.or l (Bool.and a (Bool.or (Bool.and (Bool.or kb mp) t) (Bool.or (Bool.and (Bool.or true mq) loc) mo)))))
                (Bool.or l (Bool.and a (Bool.or (Bool.and mp t) (Bool.or (Bool.and (Bool.or true mq) loc) mo))))))
     true)
  (cases l) (all_goals (cases a)) (all_goals (cases kb)) (all_goals (cases mp)) (all_goals (cases t)) (all_goals (cases mq))
  (all_goals (cases loc)) (all_goals (cases mo)) (all_goals (rfl)))
;; a drop of the ID j from QL
(a/theorem taut-drop-q [l :- Bool, a :- Bool, s :- Bool, lf :- Bool, jb :- Bool, mq :- Bool, loc :- Bool, mo :- Bool]
  (= (Bool.or (Bool.not (Bool.or (Bool.not (Bool.and jb loc)) l))
       (Bool.or (Bool.not (Bool.or l (Bool.and a (Bool.or s (Bool.or (Bool.and (Bool.or lf (Bool.or jb mq)) loc) mo)))))
                (Bool.or l (Bool.and a (Bool.or s (Bool.or (Bool.and (Bool.or lf mq) loc) mo))))))
     true)
  (cases l) (all_goals (cases a)) (all_goals (cases s)) (all_goals (cases lf)) (all_goals (cases jb)) (all_goals (cases mq))
  (all_goals (cases loc)) (all_goals (cases mo)) (all_goals (rfl)))
;; a drop of the ID j from O
(a/theorem taut-drop-o [l :- Bool, a :- Bool, s :- Bool, q :- Bool, jb :- Bool, mo :- Bool]
  (= (Bool.or (Bool.not (Bool.or (Bool.not jb) l))
       (Bool.or (Bool.not (Bool.or l (Bool.and a (Bool.or s (Bool.or q (Bool.or jb mo))))))
                (Bool.or l (Bool.and a (Bool.or s (Bool.or q mo))))))
     true)
  (cases l) (all_goals (cases a)) (all_goals (cases s)) (all_goals (cases q)) (all_goals (cases jb)) (all_goals (cases mo)) (all_goals (rfl)))
(a/theorem taut-s3 [a :- Bool, x :- Bool, y :- Bool]
  (=> (= (Bool.or (Bool.and a x) (Bool.and a y)) true) (= a true))
  (intro h) (cases a) (case [true] (rfl)) (case [false] (simp at h)))

;; s3: a running row's worker is its ID + 4, in every exempt form
(a/theorem xk-s3 [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, x :- RouterLK]
  (=> (= (Nat.beq (:state x) rs-running) true) (= (xk-live-x P QL O L v x) true) (= (:worker x) (+ (:id x) 4)))
  (intros hs h) (rw [(xk-go P QL O L v x hs)] at h) (exact (Nat.eq_of_beq_eq_true (taut-s3 _ _ _ h))))

;; ---- the repairs' conditions on the rows
(a/defn id-clear [j :- Nat, v :- RLView, x :- RouterLK] Bool
  (Bool.or (Bool.not (Bool.and (Nat.beq (:state x) rs-running) (Nat.beq j (:id x)))) (xk-live v x)))
(a/defn p-clear [k :- Nat, v :- RLView, x :- RouterLK] Bool
  (Bool.or (Bool.not (Bool.and (Nat.beq (:state x) rs-running) (Nat.beq k (:worker x))))
           (Bool.or (xk-live v x) (Bool.not (v-task v (:worker x))))))
(a/defn q-clear [j :- Nat, v :- RLView, x :- RouterLK] Bool
  (Bool.or (Bool.not (Bool.and (Nat.beq (:state x) rs-running) (Bool.and (Nat.beq j (:id x)) (v-local v (:worker x))))) (xk-live v x)))

(a/theorem rl-ok-drop [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool,
                       P2 :- (List Nat), Q2 :- (List Nat), O2 :- (List Nat), L2 :- Bool, v :- RLView, c :- (=> RouterLK Bool),
                       hr :- (forall [y :- RouterLK] (=> (= (xk-live-x P2 Q2 O2 L2 v y) true) (= (c y) true) (= (xk-live-x P QL O L v y) true)))]
  (=> (= (rl-ok P2 Q2 O2 L2 v) true) (= (tbl-all c (:xs v)) true) (= (rl-ok P QL O L v) true))
  (intros h hc)
  (simp only [rl-ok Bool.and_eq_true] at h) (simp only [rl-ok Bool.and_eq_true])
  (exact (And.intro (And.left h) (And.intro (And.left (And.right h))
           (tbl-all-mono2 RouterLK (xk-live-x P2 Q2 O2 L2 v) c (xk-live-x P QL O L v) hr _ (And.right (And.right h)) hc)))))

(a/theorem band-intro [x :- Bool, y :- Bool] (=> (= x true) (= y true) (= (Bool.and x y) true))
  (intros hx hy) (simp only [hx hy Bool.and_self]))

;; ---- the per-row steps of the drops (running rows; a stopped row is read the same in every form)
(a/theorem row-drop-p [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, k :- Nat, v :- RLView, y :- RouterLK]
  (=> (= (xk-live-x (List.cons Nat k P) QL O L v y) true) (= (p-clear k v y) true) (= (xk-live-x P QL O L v y) true))
  (intros h c)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (rw [(xk-stop _ _ _ _ v y hs)] at h) (rw [(xk-stop _ _ _ _ v y hs)]) (exact h))
  (case [true]
    (rw [(xk-go _ _ _ _ v y hs) nat-mem-cons-or] at h) (rw [(xk-go _ _ _ _ v y hs)])
    (simp only [p-clear hs Bool.true_and] at c) (rw [(xk-live-go v y hs)] at c)
    (exact (bimpl2-app _ _ _ (taut-drop-p _ _ _ _ _ _) c h))))
(a/theorem row-drop-pl [P :- (List Nat), QL :- (List Nat), O :- (List Nat), k :- Nat, v :- RLView, y :- RouterLK]
  (=> (= (xk-live-x (List.cons Nat k P) QL O true v y) true)
      (= (Bool.or (Bool.not (Nat.beq k (:worker y))) (v-local v (:worker y))) true)
      (= (xk-live-x P QL O true v y) true))
  (intros h c)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (rw [(xk-stop _ _ _ _ v y hs)] at h) (rw [(xk-stop _ _ _ _ v y hs)]) (exact h))
  (case [true]
    (rw [(xk-go _ _ _ _ v y hs) nat-mem-cons-or] at h) (rw [(xk-go _ _ _ _ v y hs)])
    (exact (bimpl2-app _ _ _ (taut-drop-pl _ _ _ _ _ _ _ _) c h))))
(a/theorem row-drop-q [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, j :- Nat, v :- RLView, y :- RouterLK]
  (=> (= (xk-live-x P (List.cons Nat j QL) O L v y) true) (= (q-clear j v y) true) (= (xk-live-x P QL O L v y) true))
  (intros h c)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (rw [(xk-stop _ _ _ _ v y hs)] at h) (rw [(xk-stop _ _ _ _ v y hs)]) (exact h))
  (case [true]
    (rw [(xk-go _ _ _ _ v y hs) nat-mem-cons-or] at h) (rw [(xk-go _ _ _ _ v y hs)])
    (simp only [q-clear hs Bool.true_and] at c) (rw [(xk-live-go v y hs)] at c)
    (exact (bimpl2-app _ _ _ (taut-drop-q _ _ _ _ _ _ _ _) c h))))
(a/theorem row-drop-o [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, j :- Nat, v :- RLView, y :- RouterLK]
  (=> (= (xk-live-x P QL (List.cons Nat j O) L v y) true) (= (id-clear j v y) true) (= (xk-live-x P QL O L v y) true))
  (intros h c)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (rw [(xk-stop _ _ _ _ v y hs)] at h) (rw [(xk-stop _ _ _ _ v y hs)]) (exact h))
  (case [true]
    (rw [(xk-go _ _ _ _ v y hs) nat-mem-cons-or] at h) (rw [(xk-go _ _ _ _ v y hs)])
    (simp only [id-clear hs Bool.true_and] at c) (rw [(xk-live-go v y hs)] at c)
    (exact (bimpl2-app _ _ _ (taut-drop-o _ _ _ _ _ _) c h))))

;; ---- the kill: the run of worker k ends; rows of another worker keep their witness
(a/theorem row-kill [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, k :- Nat, v :- RLView, v2 :- RLView, y :- RouterLK]
  (=> (= (:tks v2) (:tks v)) (= (:unborn v2) (:unborn v)) (= (:owed v2) (:owed v))
      (forall [j :- Nat] (=> (= (Nat.beq k j) false) (= (v-live v j) true) (= (v-live v2 j) true)))
      (= (xk-live-x P QL O L v y) true) (= (xk-live-x (List.cons Nat k P) QL O L v2 y) true))
  (intros et eu eo hl h)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (rw [(xk-stop _ _ _ _ v y hs)] at h) (rw [(xk-stop _ _ _ _ v2 y hs)]) (exact h))
  (case [true]
    (rw [(xk-go _ _ _ _ v y hs)] at h) (rw [(xk-go _ _ _ _ v2 y hs) nat-mem-cons-or])
    (have e1 (= (v-task v2 (:worker y)) (v-task v (:worker y)))) (simp only [v-task et])
    (have e2 (= (v-local v2 (:worker y)) (v-local v (:worker y)))) (simp only [v-local et])
    (rw [e1 e2 eu eo])
    (have c (= (Bool.or (Nat.beq k (:worker y)) (Bool.or (Bool.not (v-live v (:worker y))) (v-live v2 (:worker y)))) true))
    (cases kb (Nat.beq k (:worker y)))
    (case [true] (simp only [Bool.true_or]))
    (case [false]
      (cases hv (v-live v (:worker y)))
      (case [false] (simp only [Bool.false_or Bool.not_false Bool.true_or]))
      (case [true] (simp only [Bool.false_or Bool.not_true (hl _ kb hv) Bool.or_true])))
    (exact (bimpl2-app _ _ _ (taut-kill _ _ _ _ _ _ _ _) c h))))

(a/theorem rl-ok-kill [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, k :- Nat, v :- RLView, v2 :- RLView]
  (=> (= (:xs v2) (:xs v)) (= (:n v2) (:n v)) (= (:tks v2) (:tks v)) (= (:unborn v2) (:unborn v)) (= (:owed v2) (:owed v))
      (forall [j :- Nat] (=> (= (Nat.beq k j) false) (= (v-live v j) true) (= (v-live v2 j) true)))
      (= (rl-ok P QL O L v) true) (= (rl-ok (List.cons Nat k P) QL O L v2) true))
  (intros ex en et eu eo hl h)
  (simp only [rl-ok Bool.and_eq_true] at h) (simp only [rl-ok Bool.and_eq_true ex en])
  (exact (And.intro (And.left h) (And.intro (And.left (And.right h))
           (tbl-all-mono RouterLK (xk-live-x P QL O L v) (xk-live-x (List.cons Nat k P) QL O L v2)
             (fn [y :- RouterLK, q :- (= (xk-live-x P QL O L v y) true)] (row-kill P QL O L k v v2 y et eu eo hl q)) _ (And.right (And.right h)))))))

(a/theorem any-upd-keep [A :- Type, idf :- (=> A Nat), x :- Nat, g :- (=> A A), p :- (=> A Bool), q :- (=> A Bool),
                         hoff :- (forall [a :- A] (=> (= (p a) true) (= (q a) true) (= (Nat.beq (idf a) x) false))), xs :- (List A)]
  (=> (= (tbl-any p xs) true) (= (tbl-all q xs) true) (= (tbl-any p (tbl-upd idf x g xs)) true))
  (intros h1 h2)
  (have b := (any-and-all A p q xs h1 h2))
  (have b2 := (any-upd-off A idf x g (both p q)
                (fn [a :- A, qa :- (= (both p q a) true)] (hoff a (both-left A p q a qa) (both-right A p q a qa))) xs b))
  (exact (tbl-any-mono A (both p q) p (fn [a :- A, qa :- (= (both p q a) true)] (both-left A p q a qa)) _ b2)))

(a/theorem live-off-of [k :- Nat, x :- Nat, j :- Nat, a :- RunKey]
  (=> (= (Nat.beq k j) false) (= (rk-live-of j a) true) (= (of-at x k a) true) (= (Nat.beq (run-key-id a) x) false))
  (intros hk hl ho)
  (simp only [rk-live-of Bool.and_eq_true] at hl)
  (cases e (Nat.beq (:id a) x))
  (case [false] (rfl))
  (case [true]
    (simp only [of-at e Bool.not_true Bool.false_or] at ho)
    (have e1 := (Nat.eq_of_beq_eq_true ho)) (have e2 := (Nat.eq_of_beq_eq_true (And.right hl)))
    (have e3 (= (Nat.beq k j) true)) (rw [← e1 ← e2]) (exact (Nat.beq_refl _))
    (rw [e3] at hk) (exact hk)))

(a/theorem routers-live-x-kill [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, r :- RunRow, f :- (=> RunRow RunRow),
                                hf :- (forall [q :- RunRow] (= (run-id (f q)) (run-id q))),
                                hk :- (forall [q :- RunRow] (= (run-key (f q)) (run-key-down (run-key q))))]
  (=> (List.Mem r (:runs w)) (= (routers-live-x P QL O L w) true)
      (= (routers-live-x (List.cons Nat (:of r) P) QL O L (run-upd w (:id r) f)) true))
  (intros hm h)
  (have hs := (routers-live-x-well-formed P QL O L w h))
  (have ho := (of-at-runs w r hs hm))
  (have e (= (run-keys (:runs (run-upd w (:id r) f))) (tbl-upd run-key-id (:id r) run-key-down (run-keys (:runs w)))))
  (exact (run-keys-upd-g (:id r) f run-key-down hk (:runs w)))
  (have hr (= (routers-live-x-rest (List.cons Nat (:of r) P) QL O L (run-upd w (:id r) f)) true))
  (simp only [routers-live-x-rest])
  (apply (rl-ok-kill P QL O L (:of r) (rl-view w) (rl-view (run-upd w (:id r) f)) (rfl) (rfl) (rfl) (rfl) (rfl)))
  (intros j hj q)
  (simp only [v-live rl-view e])
  (simp only [v-live rl-view] at q)
  (exact (any-upd-keep RunKey run-key-id (:id r) run-key-down (rk-live-of j) (of-at (:id r) (:of r))
           (fn [a :- RunKey, p1 :- (= (rk-live-of j a) true), p2 :- (= (of-at (:id r) (:of r) a) true)] (live-off-of (:of r) (:id r) j a hj p1 p2))
           _ q ho))
  (exact (routers-live-x-rest-of P QL O L w h))
  (exact (routers-live-x-intro _ QL O L _ (well-formed-run-upd w (:id r) f hf hs) hr)))

;; ---------------------------------------------------------------------------
;; 9. The repairs: an exemption is dropped once its rows are clear
;; ---------------------------------------------------------------------------

(a/theorem routers-live-x-drop [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool,
                                P2 :- (List Nat), Q2 :- (List Nat), O2 :- (List Nat), L2 :- Bool, w :- World, c :- (=> RouterLK Bool),
                                hr :- (forall [y :- RouterLK] (=> (= (xk-live-x P2 Q2 O2 L2 (rl-view w) y) true) (= (c y) true) (= (xk-live-x P QL O L (rl-view w) y) true)))]
  (=> (= (routers-live-x P2 Q2 O2 L2 w) true) (= (tbl-all c (router-lks (:routers w))) true) (= (routers-live-x P QL O L w) true))
  (intros h hc)
  (have r := (rl-ok-drop P QL O L P2 Q2 O2 L2 (rl-view w) c hr (routers-live-x-rest-of P2 Q2 O2 L2 w h) hc))
  (exact (routers-live-x-intro P QL O L w (routers-live-x-well-formed P2 Q2 O2 L2 w h) r)))

;; a row update to a stopped row clears every row of that ID
(a/theorem all-upd-clear [j :- Nat, tag :- Nat, v :- RLView, xs :- (List RouterLK)]
  (=> (= (Nat.beq tag rs-running) false) (= (tbl-all (id-clear j v) (tbl-upd router-lk-id j (lk-done tag) xs)) true))
  (intro ht)
  (induction xs)
  (case [nil] (simp only [tbl-upd tbl-all]))
  (case [cons h t ih]
    (cases hx (Nat.beq (router-lk-id h) j))
    (case [true] (simp only [tbl-upd hx tbl-all ih id-clear lk-done ht Bool.false_and Bool.not_false Bool.true_or Bool.and_self]))
    (case [false]
      (have hx2 (= (Nat.beq j (:id h)) false)) (exact (beq-symm-false _ _ hx))
      (simp only [tbl-upd hx tbl-all ih id-clear hx2 Bool.and_false Bool.not_false Bool.true_or Bool.and_self]))))
(a/theorem oblig-run-clear [w :- World, x :- RouterRow, tag :- Nat, v :- Nat, V :- RLView]
  (=> (= (Nat.beq tag rs-running) false) (= (tbl-all (id-clear (:id x) V) (router-lks (:routers (oblig-run w x tag v)))) true))
  (intro ht)
  (have hc (forall [y :- RouterRow] (= (router-lk (router-done-row tag y)) (lk-done tag (router-lk y))))) (intro y) (rfl)
  (simp only [oblig-run router-upd set-routers (router-lks-upd-g (:id x) (router-done-row tag) (lk-done tag) hc _)])
  (exact (all-upd-clear (:id x) tag V _ ht)))

(a/theorem owe-ins-has [x :- Nat, xs :- (List Nat)] (= (nat-mem x (owe-ins x xs)) true)
  (induction xs)
  (case [nil] (simp only [owe-ins nat-mem Nat.beq_refl]))
  (case [cons h t ih]
    (cases e1 (Nat.beq x h))
    (case [true] (have e := (Nat.eq_of_beq_eq_true e1)) (simp only [owe-ins e1]) (rw [e]) (simp only [nat-mem Nat.beq_refl]))
    (case [false]
      (cases e2 (Nat.blt x h))
      (case [true] (simp only [owe-ins e1 e2 nat-mem Nat.beq_refl]))
      (case [false] (simp only [owe-ins e1 e2]) (exact (nat-mem-cons-of x h _ ih))))))

;; unborn, the ID owed: its running rows are live
(a/theorem row-owed-clear [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, j :- Nat, v :- RLView, y :- RouterLK]
  (=> (= (:unborn v) true) (= (nat-mem j (:owed v)) true) (= (xk-live-x P QL O L v y) true) (= (id-clear j v y) true))
  (intros hu ho h)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (simp only [id-clear hs Bool.false_and Bool.not_false Bool.true_or]))
  (case [true]
    (cases jb (Nat.beq j (:id y)))
    (case [false] (simp only [id-clear hs jb Bool.and_false Bool.not_false Bool.true_or]))
    (case [true]
      (have e := (Nat.eq_of_beq_eq_true jb))
      (have a3 := (xk-s3 P QL O L v y hs h))
      (have a4 (= (Nat.beq (:worker y) (+ (:id y) 4)) true)) (rw [a3]) (exact (Nat.beq_refl _))
      (have m (= (nat-mem (:id y) (:owed v)) true)) (rw [← e]) (exact ho)
      (simp only [id-clear hs jb (xk-live-go v y hs) a4 hu m Bool.and_self Bool.or_true]))))

(a/theorem routers-live-x-owed-of [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World]
  (=> (= (routers-live-x P QL O L w) true) (= (tbl-all (xk-live-x P QL O L (rl-view w)) (router-lks (:routers w))) true))
  (intro h)
  (have r := (routers-live-x-rest-of P QL O L w h))
  (simp only [routers-live-x-rest rl-ok Bool.and_eq_true] at r)
  (exact (And.right (And.right r))))

(a/theorem oblig-raise-clear [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (Nat.beq tag rs-running) false) (= (routers-live-x P QL O L (oblig-raise w x tag v)) true)
      (= (tbl-all (id-clear (:id x) (rl-view (oblig-raise w x tag v))) (router-lks (:routers (oblig-raise w x tag v)))) true))
  (intros ht h)
  (cases hu (:unborn w))
  (case [false] (simp only [oblig-raise hu]) (exact (oblig-run-clear w x tag v _ ht)))
  (case [true]
    (have g := (routers-live-x-owed-of P QL O L _ h))
    (simp only [oblig-raise hu] at g) (simp only [oblig-raise hu])
    (have hu2 (= (:unborn (rl-view (set-owed w (owe-ins (:id x) (:owed w))))) true)) (simp only [rl-view set-owed hu])
    (have ho2 (= (nat-mem (:id x) (:owed (rl-view (set-owed w (owe-ins (:id x) (:owed w)))))) true))
    (simp only [rl-view set-owed]) (exact (owe-ins-has (:id x) (:owed w)))
    (exact (tbl-all-mono RouterLK _ _ (fn [y :- RouterLK, q :- (= (xk-live-x P QL O L (rl-view (set-owed w (owe-ins (:id x) (:owed w)))) y) true)]
                                         (row-owed-clear P QL O L (:id x) _ y hu2 ho2 q)) _ g))))

;; ---- the worker k's exemption: dropped by its obligation (by ID: the worker is ID + 4), or when it has no running router
(a/theorem row-p-clear-of-id [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, j :- Nat, v :- RLView, y :- RouterLK]
  (=> (= (xk-live-x P QL O L v y) true) (= (id-clear j v y) true) (= (p-clear (+ j 4) v y) true))
  (intros h c)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (simp only [p-clear hs Bool.false_and Bool.not_false Bool.true_or]))
  (case [true]
    (cases kb (Nat.beq (+ j 4) (:worker y)))
    (case [false] (simp only [p-clear hs kb Bool.and_false Bool.not_false Bool.true_or]))
    (case [true]
      (have a3 := (xk-s3 P QL O L v y hs h))
      (have ek := (Nat.eq_of_beq_eq_true kb))
      (have jb (= (Nat.beq j (:id y)) true)) (have ej (= j (:id y))) (omega) (rw [ej]) (exact (Nat.beq_refl _))
      (simp only [id-clear hs jb Bool.true_and Bool.not_true Bool.false_or] at c)
      (simp only [p-clear hs kb c Bool.true_or Bool.or_true]))))
(a/theorem p-clear-of-id [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, j :- Nat, v :- RLView, xs :- (List RouterLK)]
  (=> (= (tbl-all (xk-live-x P QL O L v) xs) true) (= (tbl-all (id-clear j v) xs) true) (= (tbl-all (p-clear (+ j 4) v) xs) true))
  (intros h c) (exact (tbl-all-mono2 RouterLK _ _ _ (row-p-clear-of-id P QL O L j v) xs h c)))
(a/theorem q-clear-of-id [j :- Nat, v :- RLView, xs :- (List RouterLK)]
  (=> (= (tbl-all (id-clear j v) xs) true) (= (tbl-all (q-clear j v) xs) true))
  (intro c)
  (apply (tbl-all-mono RouterLK (id-clear j v) (q-clear j v) _ xs c))
  (intros y q)
  (cases hs (Nat.beq (:state y) rs-running)) (all_goals (cases jb (Nat.beq j (:id y))))
  (all_goals (simp only [id-clear hs jb Bool.false_and Bool.true_and Bool.not_false Bool.not_true Bool.true_or Bool.false_or] at q))
  (all_goals (simp only [q-clear hs jb Bool.false_and Bool.true_and Bool.not_false Bool.true_or q Bool.or_true])))

(a/theorem all-router-lks [p :- (=> RouterLK Bool), xs :- (List RouterRow)]
  (= (tbl-all p (router-lks xs)) (tbl-all (fn [y :- RouterRow] (p (router-lk y))) xs))
  (induction xs)
  (case [nil] (simp only [router-lks tbl-all]))
  (case [cons h t ih] (simp only [router-lks tbl-all ih])))

(a/theorem worker-none-clear [k :- Nat, v :- RLView, xs :- (List RouterRow)]
  (=> (= (router-of-worker k xs) (Option.none RouterRow)) (= (tbl-all (p-clear k v) (router-lks xs)) true))
  (induction xs)
  (case [nil] (intro hn) (simp only [router-lks tbl-all]))
  (case [cons h t ih]
    (intro hn)
    (cases hi (router-is-worker k h))
    (case [true] (simp [router-of-worker hi] at hn))
    (case [false]
      (simp only [router-of-worker hi] at hn)
      (have g (= (p-clear k v (router-lk h)) true))
      (cases hs (Nat.beq (:state h) rs-running))
      (case [false] (simp only [p-clear router-lk hs Bool.false_and Bool.not_false Bool.true_or]))
      (case [true]
        (have hw (= (Nat.beq k (:worker h)) false))
        (simp only [router-is-worker hs Bool.true_and] at hi) (rw [beq-comm]) (exact hi)
        (simp only [p-clear router-lk hs hw Bool.and_false Bool.not_false Bool.true_or]))
      (simp only [router-lks tbl-all g (ih hn) Bool.and_self]))))

(a/theorem worker-some [k :- Nat, x :- RouterRow, xs :- (List RouterRow)]
  (=> (= (router-of-worker k xs) (Option.some RouterRow x)) (And (List.Mem x xs) (= (router-is-worker k x) true)))
  (induction xs)
  (case [nil] (intro hn) (simp [router-of-worker] at hn))
  (case [cons h t ih]
    (intro hn)
    (cases hi (router-is-worker k h))
    (case [false] (simp only [router-of-worker hi] at hn) (have p := (ih hn)) (exact (And.intro (List.Mem.tail h (And.left p)) (And.right p))))
    (case [true] (simp only [router-of-worker hi] at hn) (have e := (Option.some.inj hn)) (rw [← e])
      (exact (And.intro (List.Mem.head t) hi)))))

;; the obligation raised for router x, the worker k = x's: k leaves P
(a/theorem oblig-raise-drop-p [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, k :- Nat, x :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (Nat.beq tag rs-running) false) (List.Mem x (:routers w)) (= (router-is-worker k x) true)
      (= (routers-live-x (List.cons Nat k P) QL O L w) true) (= (routers-live-x P QL O L (oblig-raise w x tag v)) true))
  (intros ht hm hi h)
  (simp only [router-is-worker Bool.and_eq_true] at hi)
  (have g0 := (routers-live-x-owed-of _ QL O L w h))
  (rw [all-router-lks] at g0)
  (have gx := (tbl-all-mem RouterRow _ x _ g0 hm))
  (have a3 := (xk-s3 _ QL O L (rl-view w) (router-lk x) (And.left hi) gx))
  (have ek (= k (+ (:id x) 4))) (have e1 := (Nat.eq_of_beq_eq_true (And.right hi))) (simp only [router-lk] at a3) (omega)
  (have h1 := (routers-live-x-oblig-raise-hand _ QL O L w x tag v ht h))
  (have c1 := (oblig-raise-clear _ QL O L w x tag v ht h1))
  (have c2 := (p-clear-of-id _ QL O L (:id x) _ _ (routers-live-x-owed-of _ QL O L _ h1) c1))
  (rw [← ek] at c2)
  (exact (routers-live-x-drop P QL O L (List.cons Nat k P) QL O L _ (p-clear k (rl-view (oblig-raise w x tag v)))
           (row-drop-p P QL O L k (rl-view (oblig-raise w x tag v))) h1 c2)))
(a/theorem drop-p-none [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, k :- Nat]
  (=> (= (router-of-worker k (:routers w)) (Option.none RouterRow)) (= (routers-live-x (List.cons Nat k P) QL O L w) true)
      (= (routers-live-x P QL O L w) true))
  (intros hn h)
  (exact (routers-live-x-drop P QL O L (List.cons Nat k P) QL O L w (p-clear k (rl-view w)) (row-drop-p P QL O L k (rl-view w)) h
           (worker-none-clear k (rl-view w) _ hn))))
(a/theorem oblig-worker-drop [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, k :- Nat, tag :- Nat, v :- Nat]
  (=> (= (Nat.beq tag rs-running) false) (= (routers-live-x (List.cons Nat k P) QL O L w) true)
      (= (routers-live-x P QL O L (oblig-worker w k tag v)) true))
  (intros ht h)
  (cases hf (router-of-worker k (:routers w)))
  (case [none] (simp only [oblig-worker hf]) (exact (drop-p-none P QL O L w k hf h)))
  (case [some x]
    (have p := (worker-some k x _ hf))
    (simp only [oblig-worker hf])
    (exact (oblig-raise-drop-p P QL O L w k x tag v ht (And.left p) (And.right p) h))))
(a/theorem oblig-done-drop [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, k :- Nat, res :- RunResult]
  (=> (= (routers-live-x (List.cons Nat k P) QL O L w) true) (= (routers-live-x P QL O L (oblig-done w k res)) true))
  (intro h)
  (cases hf (router-of-worker k (:routers w)))
  (case [none] (simp only [oblig-done hf]) (exact (drop-p-none P QL O L w k hf h)))
  (case [some x]
    (have p := (worker-some k x _ hf))
    (simp only [oblig-done hf])
    (exact (oblig-raise-drop-p P QL O L w k x (done-tag x res) (done-val x res) (done-tag-stops x res) (And.left p) (And.right p) h))))

;; a worker that is not a task: nothing to drop
(a/theorem drop-p-nontask [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, k :- Nat]
  (=> (= (task-has w k) false) (= (routers-live-x (List.cons Nat k P) QL O L w) true) (= (routers-live-x P QL O L w) true))
  (intros hk h)
  (have c (= (tbl-all (p-clear k (rl-view w)) (router-lks (:routers w))) true))
  (apply all-of-mem) (intros y hm)
  (cases kb (Nat.beq k (:worker y)))
  (case [false] (simp only [p-clear kb Bool.and_false Bool.not_false Bool.true_or]))
  (case [true]
    (have e := (Nat.eq_of_beq_eq_true kb))
    (have t (= (v-task (rl-view w) (:worker y)) false)) (rw [← e v-task-view]) (exact hk)
    (simp only [p-clear t Bool.not_false Bool.or_true]))
  (exact (routers-live-x-drop P QL O L (List.cons Nat k P) QL O L w (p-clear k (rl-view w)) (row-drop-p P QL O L k (rl-view w)) h c)))
;; a fork-local worker under L: into L
(a/theorem drop-p-local [P :- (List Nat), QL :- (List Nat), O :- (List Nat), w :- World, k :- Nat]
  (=> (= (task-local-id w k) true) (= (routers-live-x (List.cons Nat k P) QL O true w) true) (= (routers-live-x P QL O true w) true))
  (intros hk h)
  (have c (= (tbl-all (fn [y :- RouterLK] (Bool.or (Bool.not (Nat.beq k (:worker y))) (v-local (rl-view w) (:worker y)))) (router-lks (:routers w))) true))
  (apply all-of-mem) (intros y hm)
  (cases kb (Nat.beq k (:worker y)))
  (case [false] (simp only [Bool.not_false Bool.true_or]))
  (case [true]
    (have e := (Nat.eq_of_beq_eq_true kb))
    (have t (= (v-local (rl-view w) (:worker y)) true)) (rw [← e v-local-view]) (exact hk)
    (simp only [t Bool.or_true]))
  (exact (routers-live-x-drop P QL O true (List.cons Nat k P) QL O true w _ (row-drop-pl P QL O k (rl-view w)) h c)))

;; ---------------------------------------------------------------------------
;; 10. T14's local part: the run's end breaks its worker's routers (P), the debtor side raises the obligation
;; ---------------------------------------------------------------------------

(tree/restate! GRL '[well-formed-cleanup-set well-formed-cancel-res well-formed-cancel-acts well-formed-fire-task-cancelled
                     well-formed-clear-rtasks well-formed-invalidate-dependents well-formed-fire-waits-cancelled])

(a/theorem task-lk-cancel [t :- TaskRow] (= (task-lk (task-cancel-result t)) (task-lk t))
  (cases e (Nat.beq (:tag (:result t)) res-none)) (all_goals (simp only [task-cancel-result e task-lk])))
(a/theorem comp-task-false [w :- World, k :- Nat]
  (=> (= (well-formed w) true) (= (comp-has w k) true) (= (task-has w k) false))
  (intros h hc) (simp only [task-has]) (rw [← nat-mem-ids]) (exact (comp-not-task w k h hc)))

(a/theorem routers-live-x-cancel-run-local-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, r :- RunRow, rep :- Bool]
  (=> (List.Mem r (:runs w)) (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (cancel-run-local w r rep)) true))
  (intros hm h)
  (have k1 := (routers-live-x-kill P QL O L w r run-cancel-row run-cancel-row-id (fn [q :- RunRow] (Eq.refl (run-key-down (run-key q)))) hm h))
  (have k2 (= (routers-live-x (List.cons Nat (:of r) P) QL O L (cancel-mid w r)) true))
  (simp only [cancel-mid])
  (exact (routers-live-x-cleanup-set _ QL O L _ (:id r) (cleanup-rows-of w r)
           (routers-live-x-cancel-res _ QL O L _ r (routers-live-x-cancel-acts _ QL O L _ (:id r) k1))))
  (have hs := (routers-live-x-well-formed _ QL O L _ k2))
  (have e (= (cancel-run-local w r rep) (cancel-debtor rep (cancel-mid w r) r))) (rfl)
  (rw [e])
  (cases hc (Bool.and rep (comp-has (cancel-mid w r) (:of r))))
  (case [true]
    (simp only [cancel-debtor hc])
    (simp only [Bool.and_eq_true] at hc)
    (exact (drop-p-nontask P QL O L _ (:of r) (comp-task-false _ (:of r) hs (And.right hc)) k2)))
  (case [false]
    (simp only [cancel-debtor hc])
    (cases hf (comp-find (cancel-mid w r) (:of r)))
    (case [none]
      (simp only [debtor-side hf])
      (exact (oblig-worker-drop P QL O L _ (:of r) rs-cancelled cancelled-code cancelled-stops
               (routers-live-x-clear-rtasks _ QL O L _ (:of r) (routers-live-x-fire-task-cancelled _ QL O L _ (:of r)
                 (routers-live-x-task-upd _ QL O L _ (:of r) task-cancel-result task-cancel-result-id task-lk-cancel k2))))))
    (case [some c]
      (have g := (drop-p-nontask P QL O L _ (:of r) (comp-task-false _ (:of r) hs (tbl-find-has CompRow comp-id (:of r) c _ hf)) k2))
      (cases he (Nat.beq (:epoch r) (:epoch c)))
      (case [false] (simp only [debtor-side hf he]) (exact g))
      (case [true]
        (simp only [debtor-side hf he])
        (exact (routers-live-x-invalidate-dependents P QL O L _ (:of r) (routers-live-x-fire-waits-cancelled P QL O L _ (:of r) g)))))))

;; ---------------------------------------------------------------------------
;; 11. T13: the dead run goes (no witness is lost: a witness is alive)
;; ---------------------------------------------------------------------------

(tree/restate! GRL '[well-formed-clear-comp-run well-formed-close-local well-formed-cleanup-del well-formed-remove-if-empty])

(a/theorem any-del-keep2 [A :- Type, idf :- (=> A Nat), x :- Nat, p :- (=> A Bool), q :- (=> A Bool),
                         hoff :- (forall [a :- A] (=> (= (p a) true) (= (q a) true) (= (Nat.beq (idf a) x) false))), xs :- (List A)]
  (=> (= (tbl-any p xs) true) (= (tbl-all q xs) true) (= (tbl-any p (tbl-del idf x xs)) true))
  (induction xs)
  (case [nil] (intros h1 h2) (simp [tbl-any] at h1))
  (case [cons h t ih]
    (intros h1 h2)
    (simp only [tbl-all Bool.and_eq_true] at h2)
    (cases hp (p h))
    (case [true]
      (have hx := (hoff h hp (And.left h2)))
      (simp only [tbl-del hx tbl-any hp Bool.true_or]))
    (case [false]
      (simp only [tbl-any hp Bool.false_or] at h1)
      (have g := (ih h1 (And.right h2)))
      (cases hx (Nat.beq (idf h) x))
      (case [true] (simp only [tbl-del hx]) (exact g))
      (case [false] (simp only [tbl-del hx tbl-any g Bool.or_true])))))

(a/theorem live-off-dead [k :- Nat, x :- Nat, a :- RunKey]
  (=> (= (rk-live-of k a) true) (= (dead-at x a) true) (= (Nat.beq (run-key-id a) x) false))
  (intros hl hd)
  (simp only [rk-live-of Bool.and_eq_true] at hl)
  (cases e (Nat.beq (:id a) x))
  (case [false] (rfl))
  (case [true] (simp [dead-at e (And.left hl)] at hd)))
(a/theorem routers-live-x-run-del-dead [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- Nat]
  (=> (= (tbl-all (dead-at x) (run-keys (:runs w))) true) (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (run-del w x)) true))
  (intros hd h)
  (have hr (= (routers-live-x-rest P QL O L (run-del w x)) true))
  (simp only [routers-live-x-rest])
  (apply (rl-ok-mono P QL O L (rl-view w) (rl-view (run-del w x)) (rfl) (Nat.le_refl (:next-id w)) (rfl) (rfl)))
  (intros k q) (exact q)
  (intros k q)
  (simp only [v-live rl-view run-del set-runs run-keys-del])
  (simp only [v-live rl-view] at q)
  (exact (any-del-keep2 RunKey run-key-id x (rk-live-of k) (dead-at x)
           (fn [a :- RunKey, p1 :- (= (rk-live-of k a) true), p2 :- (= (dead-at x a) true)] (live-off-dead k x a p1 p2)) _ q hd))
  (intros k q) (exact q)
  (exact (routers-live-x-rest-of P QL O L w h))
  (exact (routers-live-x-intro P QL O L _ (well-formed-run-del w x (routers-live-x-well-formed P QL O L w h)) hr)))

(a/theorem runs-clear-comp-run [w :- World, r :- RunRow] (= (:runs (clear-comp-run w r)) (:runs w))
  (cases hc (comp-find w (:of r)))
  (case [some c]
    (cases hr (Nat.beq (:run c) (:id r)))
    (all_goals (simp only [clear-comp-run hc hr comp-upd set-comps])))
  (case [none]
    (cases hk (task-find w (:of r)))
    (case [none] (simp only [clear-comp-run hc clear-task-run hk]))
    (case [some t]
      (cases hr (Nat.beq (:run t) (:id r)))
      (all_goals (simp only [clear-comp-run hc clear-task-run hk hr task-upd set-tasks])))))

(a/theorem routers-live-x-retire-run-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, r :- RunRow]
  (=> (List.Mem r (:runs w)) (= (run-alive r) false) (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (retire-run w r)) true))
  (intros hm ha h)
  (have hs := (routers-live-x-well-formed P QL O L w h))
  (have h2 := (routers-live-x-close-local P QL O L _ (scope-subtree w (:scope r)) (routers-live-x-clear-comp-run P QL O L w r h)))
  (have e1 := (congrArg (fn [q :- I10TaskView] (:rks q)) (i10-task-view-close-local (clear-comp-run w r) (scope-subtree w (:scope r)))))
  (have hd (= (tbl-all (dead-at (:id r)) (run-keys (:runs (close-local (clear-comp-run w r) (scope-subtree w (:scope r)))))) true))
  (simp only [i10-task-view] at e1)
  (rw [e1 runs-clear-comp-run]) (exact (dead-at-runs w r hs hm ha))
  (simp only [retire-run t13-retire-with-subtree])
  (exact (routers-live-x-remove-if-empty P QL O L _ (scope-subtree w (:scope r))
           (routers-live-x-cleanup-del P QL O L _ (:id r) (routers-live-x-run-del-dead P QL O L _ (:id r) hd h2)))))

;; ---------------------------------------------------------------------------
;; 12. T12: the run completes (worker into P), the cascade, then `oblig-done` raises the obligation
;; ---------------------------------------------------------------------------

(tree/restate! GRL '[well-formed-complete-body well-formed-retire-after well-formed-run-cascade well-formed-finalize-if-final])

(a/theorem complete-raw-after [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (= (routers-live-x P QL O L (run-upd w (:id r) run-complete-row)) true) (= (routers-live-x P QL O L (complete-raw w r res chg)) true))
  (intro h)
  (simp only [complete-raw])
  (exact (routers-live-x-finalize-if-final P QL O L _ (:of r)
           (routers-live-x-run-cascade P QL O L _ _ (routers-live-x-retire-after P QL O L _ (:id r) (routers-live-x-complete-body P QL O L _ r res chg h))))))

(a/theorem routers-live-x-t12-complete-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, st :- Nat, tag :- Nat, v :- Nat, chg :- Bool]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (:world (t12-complete w st tag v chg))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t12-complete ht refuse]) (exact h))
  (case [some r]
    (cases hn (run-normal r))
    (case [false] (simp only [t12-complete ht hn refuse]) (exact h))
    (case [true]
      (simp only [t12-complete ht hn accept])
      (have k := (routers-live-x-kill P QL O L w r run-complete-row run-complete-row-id (fn [q :- RunRow] (Eq.refl (run-key-down (run-key q))))
                   (And.left (tok-facts w st r ht)) h))
      (exact (oblig-done-drop P QL O L _ (:of r) _ (complete-raw-after _ QL O L w r _ chg k))))))

;; ---------------------------------------------------------------------------
;; 13. T28: under L the local runs retire (their workers' routers are exempt while fork-local); the router IDs
;;     go to QL, and `oblig-locals` visits them, dropping each
;; ---------------------------------------------------------------------------

(tree/restate! GRL '[well-formed-retire-pre])

(a/theorem local-run-upd [w :- World, x :- Nat, f :- (=> RunRow RunRow), k :- Nat]
  (= (task-local-id (run-upd w x f) k) (task-local-id w k))
  (simp only [task-local-id task-find run-upd set-runs]))

(a/theorem retire-one-l [P :- (List Nat), QL :- (List Nat), O :- (List Nat), v :- Nat, w :- World, rid :- Nat]
  (=> (= (routers-live-x P QL O true w) true) (= (routers-live-x P QL O true (retire-one v w rid)) true))
  (intro h)
  (cases hf (run-find w rid))
  (case [none] (simp only [retire-one hf]) (exact h))
  (case [some r]
    (have h1 := (routers-live-x-retire-pre P QL O true w r h))
    (cases hf1 (run-find (retire-pre w r) rid))
    (case [none] (simp only [retire-one hf hf1]) (exact h1))
    (case [some r1]
      (cases hc (Bool.and (run-alive r1) (run-of-local (retire-pre w r) r1)))
      (case [false] (simp only [retire-one hf hf1 hc t13-retire]) (exact (routers-live-x-run-cascade P QL O true _ _ h1)))
      (case [true]
        (simp only [retire-one hf hf1 hc])
        (simp only [Bool.and_eq_true run-of-local] at hc)
        (have k := (routers-live-x-kill P QL O true _ r1 run-complete-row run-complete-row-id (fn [q :- RunRow] (Eq.refl (run-key-down (run-key q))))
                     (retire-r1-mem w r r1 rid hf1) h1))
        (have loc (= (task-local-id (run-upd (retire-pre w r) (:id r1) run-complete-row) (:of r1)) true))
        (rw [local-run-upd]) (exact (And.right hc))
        (exact (complete-raw-after P QL O true _ r1 _ false (drop-p-local P QL O _ (:of r1) loc k)))))))

(a/theorem retire-fold-l [P :- (List Nat), QL :- (List Nat), O :- (List Nat), v :- Nat, ids :- (List Nat)]
  (forall [w :- World] (=> (= (routers-live-x P QL O true w) true) (= (routers-live-x P QL O true (nat-fold (retire-one v) w ids)) true)))
  (induction ids)
  (case [nil] (intros w h) (simp only [nat-fold]) (exact h))
  (case [cons y t ih] (intros w h) (simp only [nat-fold]) (exact (ih _ (retire-one-l P QL O v w y h)))))

;; the flag: monotone
(a/theorem taut-l [l :- Bool, a :- Bool, s :- Bool, l1 :- Bool, l2 :- Bool, mq :- Bool, loc :- Bool, mo :- Bool]
  (= (Bool.or (Bool.not (Bool.or (Bool.not l1) l2))
       (Bool.or (Bool.not (Bool.or l (Bool.and a (Bool.or s (Bool.or (Bool.and (Bool.or l1 mq) loc) mo)))))
                (Bool.or l (Bool.and a (Bool.or s (Bool.or (Bool.and (Bool.or l2 mq) loc) mo))))))
     true)
  (cases l) (all_goals (cases a)) (all_goals (cases s)) (all_goals (cases l1)) (all_goals (cases l2)) (all_goals (cases mq))
  (all_goals (cases loc)) (all_goals (cases mo)) (all_goals (rfl)))
(a/theorem routers-live-x-l-mono [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L1 :- Bool, L2 :- Bool, w :- World]
  (=> (= (Bool.or (Bool.not L1) L2) true) (= (routers-live-x P QL O L1 w) true) (= (routers-live-x P QL O L2 w) true))
  (intros hl h)
  (apply (routers-live-x-drop P QL O L2 P QL O L1 w (fn [y :- RouterLK] true) _ h))
  (apply all-of-mem) (intros y hm) (rfl)
  (intros y q c)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (rw [(xk-stop _ _ _ _ _ y hs)] at q) (rw [(xk-stop _ _ _ _ _ y hs)]) (exact q))
  (case [true]
    (rw [(xk-go _ _ _ _ _ y hs)] at q) (rw [(xk-go _ _ _ _ _ y hs)])
    (exact (bimpl2-app _ _ _ (taut-l _ _ _ _ _ _ _ _) hl q))))

;; L into QL: every router's ID
(a/theorem row-l-to-q [P :- (List Nat), QL :- (List Nat), O :- (List Nat), ids :- (List Nat), v :- RLView, y :- RouterLK]
  (=> (= (xk-live-x P QL O true v y) true) (= (nat-mem (:id y) ids) true) (= (xk-live-x P (nat-app ids QL) O false v y) true))
  (intros h m)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (rw [(xk-stop _ _ _ _ _ y hs)] at h) (rw [(xk-stop _ _ _ _ _ y hs)]) (exact h))
  (case [true]
    (rw [(xk-go _ _ _ _ _ y hs)] at h) (rw [(xk-go _ _ _ _ _ y hs) nat-mem-app m])
    (simp only [Bool.true_or Bool.false_or] at h) (simp only [Bool.true_or Bool.false_or]) (exact h)))
(a/theorem routers-live-x-l-to-q [P :- (List Nat), QL :- (List Nat), O :- (List Nat), w :- World]
  (=> (= (routers-live-x P QL O true w) true) (= (routers-live-x P (nat-app (tbl-ids router-id (:routers w)) QL) O false w) true))
  (intro h)
  (apply (routers-live-x-drop P (nat-app (tbl-ids router-id (:routers w)) QL) O false P QL O true w
           (fn [y :- RouterLK] (nat-mem (:id y) (tbl-ids router-id (:routers w)))) _ h))
  (rw [all-router-lks])
  (apply all-of-mem) (intros y hm)
  (have m := (mem-ids-has RouterRow router-id y _ hm))
  (simp only [router-lk]) (exact m)
  (intros y q c) (exact (row-l-to-q P QL O _ _ y q c)))

;; oblig-local y: the ID y leaves QL
(a/theorem ids-router-lks [xs :- (List RouterRow)] (= (tbl-ids router-lk-id (router-lks xs)) (tbl-ids router-id xs))
  (induction xs)
  (case [nil] (simp only [router-lks tbl-ids]))
  (case [cons h t ih] (simp only [router-lks tbl-ids ih router-lk router-lk-id router-id])))
(a/theorem find-none-clear [y :- Nat, V :- RLView, xs :- (List RouterRow)]
  (=> (= (tbl-find router-id y xs) (Option.none RouterRow)) (= (tbl-all (q-clear y V) (router-lks xs)) true))
  (induction xs)
  (case [nil] (intro hn) (simp only [router-lks tbl-all]))
  (case [cons h t ih]
    (intro hn)
    (cases hx (Nat.beq (router-id h) y))
    (case [true] (simp [tbl-find hx] at hn))
    (case [false]
      (simp only [tbl-find hx] at hn)
      (have hx2 (= (Nat.beq y (:id h)) false)) (exact (beq-symm-false _ _ hx))
      (simp only [router-lks tbl-all (ih hn) q-clear router-lk hx2 Bool.false_and Bool.and_false Bool.not_false Bool.true_or Bool.and_self]))))
(a/theorem oblig-local-drop [P :- (List Nat), QL :- (List Nat), O :- (List Nat), w :- World, y :- Nat]
  (=> (= (routers-live-x P (List.cons Nat y QL) O false w) true) (= (routers-live-x P QL O false (oblig-local w y)) true))
  (intro h)
  (cases hf (router-find w y))
  (case [none]
    (simp only [oblig-local hf])
    (exact (routers-live-x-drop P QL O false P (List.cons Nat y QL) O false w _ (row-drop-q P QL O false y (rl-view w)) h
             (find-none-clear y (rl-view w) _ hf))))
  (case [some rx]
    (have ey := (tbl-find-id RouterRow router-id y rx _ hf))
    (cases hl (local-worker w rx))
    (case [true]
      (simp only [oblig-local hf hl])
      (have h1 := (routers-live-x-oblig-raise-hand P _ O false w rx rs-cancelled cancelled-code cancelled-stops h))
      (have c1 := (q-clear-of-id _ _ _ (oblig-raise-clear P _ O false w rx rs-cancelled cancelled-code cancelled-stops h1)))
      (have ey2 (= (:id rx) y)) (exact ey)
      (rw [ey2] at c1)
      (exact (routers-live-x-drop P QL O false P (List.cons Nat y QL) O false _ _ (row-drop-q P QL O false y _) h1 c1)))
    (case [false]
      (simp only [oblig-local hf])
      (simp only [hl])
      (have r0 := (routers-live-x-rest-of _ _ O false w h))
      (simp only [routers-live-x-rest rl-ok Bool.and_eq_true rl-view ids-router-lks] at r0)
      (have p0 (= (q-clear y (rl-view w) (router-lk rx)) true))
      (cases hs (Nat.beq (:state rx) rs-running))
      (case [false] (simp only [q-clear router-lk hs Bool.false_and Bool.not_false Bool.true_or]))
      (case [true]
        (simp only [local-worker hs Bool.true_and] at hl)
        (have lv (= (v-local (rl-view w) (:worker rx)) false)) (rw [v-local-view]) (exact hl)
        (simp only [q-clear router-lk hs lv Bool.and_false Bool.not_false Bool.true_or]))
      (have u := (uniq-all RouterRow router-id (fn [z :- RouterRow] (q-clear y (rl-view w) (router-lk z))) rx (:routers w)
                   (And.left (And.right r0)) (tbl-find-mem RouterRow router-id y rx _ hf) p0))
      (have c (= (tbl-all (q-clear y (rl-view w)) (router-lks (:routers w))) true))
      (rw [all-router-lks])
      (apply (tbl-all-mono RouterRow _ _ _ _ u))
      (intros z q)
      (cases hz (Nat.beq (router-id z) y))
      (case [true] (rw [ey] at q) (simp only [same-id-then hz Bool.not_true Bool.false_or] at q) (exact q))
      (case [false]
        (have hz2 (= (Nat.beq y (:id (router-lk z))) false)) (simp only [router-lk]) (exact (beq-symm-false _ _ hz))
        (simp only [q-clear hz2 Bool.false_and Bool.and_false Bool.not_false Bool.true_or]))
      (exact (routers-live-x-drop P QL O false P (List.cons Nat y QL) O false w _ (row-drop-q P QL O false y (rl-view w)) h c)))))
(a/theorem oblig-locals-q [P :- (List Nat), QL :- (List Nat), O :- (List Nat), ys :- (List Nat)]
  (forall [w :- World] (=> (= (routers-live-x P (nat-app ys QL) O false w) true) (= (routers-live-x P QL O false (nat-fold oblig-local w ys)) true)))
  (induction ys)
  (case [nil] (intros w h) (simp only [nat-fold]) (simp only [nat-app] at h) (exact h))
  (case [cons y t ih] (intros w h) (simp only [nat-fold]) (simp only [nat-app] at h) (exact (ih _ (oblig-local-drop P _ O w y h)))))

(a/theorem routers-live-x-t28-retire-local-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, v :- Nat]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (:world (t28-retire-local w v))) true))
  (intro h)
  (cases ha (tbl-any (run-of-local w) (:runs w)))
  (case [false] (simp only [t28-retire-local ha refuse]) (exact h))
  (case [true]
    (simp only [t28-retire-local ha accept oblig-locals])
    (have h1 := (routers-live-x-l-mono P QL O L true w (Bool.or_true _) h))
    (have h2 := (retire-fold-l P QL O v (local-order w) w h1))
    (have h3 := (oblig-locals-q P QL O _ _ (routers-live-x-l-to-q P QL O _ h2)))
    (exact (routers-live-x-l-mono P QL O false L _ (Eq.refl true) h3))))

;; ---------------------------------------------------------------------------
;; 14. The activation: `unborn` and `owed` cleared, the owed IDs into O; each owed obligation runs and drops its ID
;; ---------------------------------------------------------------------------

(a/theorem rl-ok-map [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool,
                      P2 :- (List Nat), QL2 :- (List Nat), O2 :- (List Nat), L2 :- Bool, v :- RLView, v2 :- RLView,
                      hr :- (forall [y :- RouterLK] (=> (= (xk-live-x P QL O L v y) true) (= (xk-live-x P2 QL2 O2 L2 v2 y) true)))]
  (=> (= (:xs v2) (:xs v)) (= (:n v2) (:n v)) (= (rl-ok P QL O L v) true) (= (rl-ok P2 QL2 O2 L2 v2) true))
  (intros ex en h)
  (simp only [rl-ok Bool.and_eq_true] at h) (simp only [rl-ok Bool.and_eq_true ex en])
  (exact (And.intro (And.left h) (And.intro (And.left (And.right h)) (tbl-all-mono RouterLK _ _ hr _ (And.right (And.right h)))))))

(a/theorem taut-owed [a :- Bool, tl :- Bool, u :- Bool, mw :- Bool, s :- Bool, q :- Bool, mo :- Bool, u2 :- Bool, m2 :- Bool]
  (= (Bool.or (Bool.not (Bool.or (Bool.and a (Bool.or tl (Bool.and u mw))) (Bool.and a (Bool.or s (Bool.or q mo)))))
              (Bool.or (Bool.and a (Bool.or tl (Bool.and u2 m2))) (Bool.and a (Bool.or s (Bool.or q (Bool.or mw mo))))))
     true)
  (cases a) (all_goals (cases tl)) (all_goals (cases u)) (all_goals (cases mw)) (all_goals (cases s)) (all_goals (cases q))
  (all_goals (cases mo)) (all_goals (cases u2)) (all_goals (cases m2)) (all_goals (rfl)))
(a/theorem row-owed-o [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, v2 :- RLView, y :- RouterLK]
  (=> (= (:rks v2) (:rks v)) (= (:tks v2) (:tks v))
      (= (xk-live-x P QL O L v y) true) (= (xk-live-x P QL (nat-app (:owed v) O) L v2 y) true))
  (intros er et h)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (rw [(xk-stop _ _ _ _ _ y hs)] at h) (rw [(xk-stop _ _ _ _ _ y hs)]) (exact h))
  (case [true]
    (rw [(xk-go _ _ _ _ _ y hs)] at h) (rw [(xk-go _ _ _ _ _ y hs) nat-mem-app])
    (have e1 (= (v-task v2 (:worker y)) (v-task v (:worker y)))) (simp only [v-task et])
    (have e2 (= (v-live v2 (:worker y)) (v-live v (:worker y)))) (simp only [v-live er])
    (have e3 (= (v-local v2 (:worker y)) (v-local v (:worker y)))) (simp only [v-local et])
    (rw [e1 e2 e3])
    (exact (bimpl-app _ _ (taut-owed _ _ _ _ _ _ _ _ _) h))))
(a/theorem routers-live-x-owed-conv [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World]
  (=> (= (routers-live-x P QL O L w) true)
      (= (routers-live-x P QL (nat-app (:owed w) O) L (set-owed (set-unborn w false) (List.nil Nat))) true))
  (intro h)
  (have hs := (routers-live-x-well-formed P QL O L w h))
  (apply (routers-live-x-intro _ _ _ _ _ (well-formed-set-owed _ _ (well-formed-set-unborn w false hs))))
  (simp only [routers-live-x-rest])
  (have hr (forall [y :- RouterLK] (=> (= (xk-live-x P QL O L (rl-view w) y) true)
                                      (= (xk-live-x P QL (nat-app (:owed w) O) L (rl-view (set-owed (set-unborn w false) (List.nil Nat))) y) true))))
  (intros y q) (exact (row-owed-o P QL O L (rl-view w) (rl-view (set-owed (set-unborn w false) (List.nil Nat))) y (rfl) (rfl) q))
  (exact (rl-ok-map P QL O L P QL (nat-app (:owed w) O) L (rl-view w) (rl-view (set-owed (set-unborn w false) (List.nil Nat))) hr (rfl) (rfl)
           (routers-live-x-rest-of P QL O L w h))))

(a/theorem running-none-clear [y :- Nat, V :- RLView, xs :- (List RouterRow)]
  (=> (= (router-running-of y xs) (Option.none RouterRow)) (= (tbl-all (id-clear y V) (router-lks xs)) true))
  (induction xs)
  (case [nil] (intro hn) (simp only [router-lks tbl-all]))
  (case [cons h t ih]
    (intro hn)
    (cases hi (router-is-running y h))
    (case [true] (simp [router-running-of hi] at hn))
    (case [false]
      (simp only [router-running-of hi] at hn)
      (have g (= (id-clear y V (router-lk h)) true))
      (cases hs (Nat.beq (:state h) rs-running))
      (case [false] (simp only [id-clear router-lk hs Bool.false_and Bool.not_false Bool.true_or]))
      (case [true]
        (simp only [router-is-running hs Bool.true_and] at hi)
        (have hw (= (Nat.beq y (:id h)) false)) (exact (beq-symm-false _ _ hi))
        (simp only [id-clear router-lk hs hw Bool.and_false Bool.not_false Bool.true_or]))
      (simp only [router-lks tbl-all g (ih hn) Bool.and_self]))))
(a/theorem oblig-running-drop [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, y :- Nat]
  (=> (= (routers-live-x P QL (List.cons Nat y O) L w) true) (= (routers-live-x P QL O L (oblig-running w y)) true))
  (intro h)
  (cases hf (router-running-of y (:routers w)))
  (case [none]
    (simp only [oblig-running hf])
    (exact (routers-live-x-drop P QL O L P QL (List.cons Nat y O) L w _ (row-drop-o P QL O L y (rl-view w)) h
             (running-none-clear y (rl-view w) _ hf))))
  (case [some rx]
    (have ey := (Nat.eq_of_beq_eq_true (running-of-some y rx _ hf)))
    (simp only [oblig-running hf])
    (have h1 := (routers-live-x-oblig-run-hand P QL _ L w rx rs-cancelled cancelled-code cancelled-stops h))
    (have c := (oblig-run-clear w rx rs-cancelled cancelled-code (rl-view (oblig-run w rx rs-cancelled cancelled-code)) cancelled-stops))
    (rw [ey] at c)
    (exact (routers-live-x-drop P QL O L P QL (List.cons Nat y O) L _ _ (row-drop-o P QL O L y _) h1 c))))
(a/theorem owed-fold [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, ys :- (List Nat)]
  (forall [w :- World] (=> (= (routers-live-x P QL (nat-app ys O) L w) true) (= (routers-live-x P QL O L (nat-fold oblig-running w ys)) true)))
  (induction ys)
  (case [nil] (intros w h) (simp only [nat-fold]) (simp only [nat-app] at h) (exact h))
  (case [cons y t ih] (intros w h) (simp only [nat-fold]) (simp only [nat-app] at h) (exact (ih _ (oblig-running-drop P QL _ L w y h)))))
(a/theorem routers-live-x-act-owed-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (act-owed w)) true))
  (intro h)
  (simp only [act-owed])
  (exact (owed-fold P QL O L (:owed w) _ (routers-live-x-owed-conv P QL O L w h))))

;; ---------------------------------------------------------------------------
;; 15. A new router: its row goes in running with worker ID + 4, exempt by its ID in O; its worker task and
;;     run follow (`spawn-rows`), and the ID leaves O. A sealed router: stopped, worker 0.
;; ---------------------------------------------------------------------------

(a/theorem row-o-mono [P :- (List Nat), QL :- (List Nat), O :- (List Nat), O2 :- (List Nat), L :- Bool, v :- RLView, y :- RouterLK,
                       hO :- (forall [z :- Nat] (=> (= (nat-mem z O) true) (= (nat-mem z O2) true)))]
  (=> (= (xk-live-x P QL O L v y) true) (= (xk-live-x P QL O2 L v y) true))
  (intro h)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (rw [(xk-stop _ _ _ _ _ y hs)] at h) (rw [(xk-stop _ _ _ _ _ y hs)]) (exact h))
  (case [true]
    (rw [(xk-go _ _ _ _ _ y hs)] at h) (rw [(xk-go _ _ _ _ _ y hs)])
    (exact (bimp-or _ _ _ _ (bimp-id _) (bimp-and _ _ _ _ (bimp-id _) (bimp-or _ _ _ _ (bimp-id _) (bimp-or _ _ _ _ (bimp-id _) (hO _)))) h))))

(a/theorem lks-below-not-mem [n :- Nat, xs :- (List RouterRow)]
  (=> (= (tbl-all (xk-below n) (router-lks xs)) true) (= (nat-mem n (tbl-ids router-lk-id (router-lks xs))) false))
  (intro h)
  (rw [ids-router-lks]) (rw [all-router-lks] at h)
  (apply below-not-mem)
  (apply (tbl-all-mono RouterRow _ _ _ _ h))
  (intros y q) (simp only [router-below]) (simp only [xk-below router-lk] at q) (exact q))

;; a fresh router row (ID next-id, inserted after `bump`)
(a/theorem routers-live-x-router-ins-fresh [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool,
                                            P2 :- (List Nat), QL2 :- (List Nat), O2 :- (List Nat), L2 :- Bool, w :- World, r :- RouterRow,
                                            hr :- (forall [y :- RouterLK] (=> (= (xk-live-x P QL O L (rl-view w) y) true)
                                                                              (= (xk-live-x P2 QL2 O2 L2 (rl-view (router-ins (bump w) r)) y) true)))]
  (=> (= (:id r) (:next-id w)) (= (xk-live-x P2 QL2 O2 L2 (rl-view (router-ins (bump w) r)) (router-lk r)) true)
      (= (routers-live-x P QL O L w) true) (= (routers-live-x P2 QL2 O2 L2 (router-ins (bump w) r)) true))
  (intros er hn h)
  (have hs := (routers-live-x-well-formed P QL O L w h))
  (have r0 := (routers-live-x-rest-of P QL O L w h))
  (simp only [routers-live-x-rest rl-ok Bool.and_eq_true] at r0)
  (have a1 (= (tbl-all (xk-below (:next-id w)) (router-lks (:routers w))) true)) (exact (And.left r0))
  (have a2 (= (nat-nodup (tbl-ids router-lk-id (router-lks (:routers w)))) true)) (exact (And.left (And.right r0)))
  (have a3 (= (tbl-all (xk-live-x P QL O L (rl-view w)) (router-lks (:routers w))) true)) (exact (And.right (And.right r0)))
  (have nm := (lks-below-not-mem (:next-id w) (:routers w) a1))
  (have hr2 (= (routers-live-x-rest P2 QL2 O2 L2 (router-ins (bump w) r)) true))
  (simp only [routers-live-x-rest rl-ok Bool.and_eq_true])
  (have ex (= (:xs (rl-view (router-ins (bump w) r))) (List.cons RouterLK (router-lk r) (router-lks (:routers w)))))
  (simp only [rl-view router-ins set-routers bump set-next-id tbl-ins router-lks])
  (have en (= (:n (rl-view (router-ins (bump w) r))) (+ (:next-id w) 1))) (simp only [rl-view router-ins set-routers bump set-next-id])
  (rw [ex en])
  (have b1 (= (xk-below (+ (:next-id w) 1) (router-lk r)) true)) (simp only [xk-below router-lk er Nat.blt_eq]) (omega)
  (have b2 := (tbl-all-mono RouterLK (xk-below (:next-id w)) (xk-below (+ (:next-id w) 1))
                (fn [y :- RouterLK, q :- (= (xk-below (:next-id w) y) true)] (xk-below-mono _ _ y (Nat.le_succ _) q)) _ a1))
  (have m2 (= (nat-mem (router-lk-id (router-lk r)) (tbl-ids router-lk-id (router-lks (:routers w)))) false))
  (have e3 (= (router-lk-id (router-lk r)) (:next-id w))) (simp only [router-lk-id router-lk er]) (rw [e3]) (exact nm)
  (have l1 (= (tbl-all (xk-live-x P2 QL2 O2 L2 (rl-view (router-ins (bump w) r))) (router-lks (:routers w))) true))
  (exact (tbl-all-mono RouterLK _ _ hr _ a3))
  (refine' (And.intro _ (And.intro _ _)))
  (simp only [tbl-all b1 b2 Bool.and_self])
  (simp only [tbl-ids nat-nodup m2 Bool.not_false a2 Bool.and_self])
  (simp only [tbl-all hn l1 Bool.and_self])
  (exact (routers-live-x-intro _ _ _ _ _ (well-formed-router-ins _ r (well-formed-bump w hs)) hr2)))

(tree/restate! GRL '[well-formed-router-stream-rows well-formed-terminal-link well-formed-spawn-rows well-formed-end-link])

;; the rows already there keep their reading when a router row goes in
(a/theorem xk-ins-view [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, r :- RouterRow, y :- RouterLK]
  (=> (= (xk-live-x P QL O L (rl-view w) y) true) (= (xk-live-x P QL O L (rl-view (router-ins (bump w) r)) y) true))
  (intro q)
  (have ht (forall [k :- Nat] (=> (= (v-task (rl-view w) k) true) (= (v-task (rl-view (router-ins (bump w) r)) k) true)))) (intros k p) (exact p)
  (have hl (forall [k :- Nat] (=> (= (v-live (rl-view w) k) true) (= (v-live (rl-view (router-ins (bump w) r)) k) true)))) (intros k p) (exact p)
  (have hc (forall [k :- Nat] (=> (= (v-local (rl-view w) k) true) (= (v-local (rl-view (router-ins (bump w) r)) k) true)))) (intros k p) (exact p)
  (exact (xk-live-x-mono P QL O L (rl-view w) (rl-view (router-ins (bump w) r)) y (rfl) (rfl) ht hl hc q)))

;; spawn-rows: the task next-id with its alive run
(a/theorem alive-new-run [a :- Nat, b :- Nat, c :- Nat, d :- Nat, e :- Nat] (= (run-alive (new-run-row a b c d e)) true) (rfl))
(a/theorem spawn-task [w :- World, owner :- Nat, inputs :- (List Nat), loc :- Bool]
  (= (v-task (rl-view (spawn-rows w owner inputs loc)) (:next-id w)) true)
  (simp only [v-task rl-view spawn-rows add-run-scope bump set-next-id scope-ins set-scopes run-ins set-runs task-ins set-tasks tbl-ins
              task-lks tbl-has task-lk-id task-lk new-task-row Nat.beq_refl]))
(a/theorem spawn-live [w :- World, owner :- Nat, inputs :- (List Nat), loc :- Bool]
  (= (v-live (rl-view (spawn-rows w owner inputs loc)) (:next-id w)) true)
  (simp only [v-live rl-view spawn-rows add-run-scope bump set-next-id scope-ins set-scopes run-ins set-runs task-ins set-tasks tbl-ins
              run-keys tbl-any rk-live-of run-key alive-new-run new-run-row Nat.beq_refl Bool.true_and Bool.true_or]))
(a/theorem router-rows-next [w :- World, scope :- Nat]
  (= (:next-id (terminal-link (router-stream-rows (router-ins (bump w) (router-new-row (:next-id w) scope))))) (+ (:next-id w) 4))
  (rfl))

;; its worker task and run exist: every running row of ID j (worker j + 4) is live
(a/theorem live-clear [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, j :- Nat]
  (=> (= (v-task (rl-view w) (+ j 4)) true) (= (v-live (rl-view w) (+ j 4)) true) (= (routers-live-x P QL O L w) true)
      (= (tbl-all (id-clear j (rl-view w)) (router-lks (:routers w))) true))
  (intros ht hl h)
  (apply (tbl-all-mono RouterLK _ _ _ _ (routers-live-x-owed-of P QL O L w h)))
  (intros y q)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (simp only [id-clear hs Bool.false_and Bool.not_false Bool.true_or]))
  (case [true]
    (cases jb (Nat.beq j (:id y)))
    (case [false] (simp only [id-clear hs jb Bool.and_false Bool.not_false Bool.true_or]))
    (case [true]
      (have a3 := (xk-s3 P QL O L _ y hs q))
      (have e := (Nat.eq_of_beq_eq_true jb))
      (have ew (= (:worker y) (+ j 4))) (rw [a3 e])
      (have a4 (= (Nat.beq (:worker y) (+ (:id y) 4)) true)) (rw [a3]) (exact (Nat.beq_refl _))
      (rw [← ew] at ht hl)
      (simp only [id-clear hs jb (xk-live-go _ y hs) a4 ht hl Bool.and_self Bool.true_or Bool.or_true]))))

(a/theorem task-lk-no-handles [t :- TaskRow] (= (task-lk (task-no-handles t)) (task-lk t)) (rfl))
(a/theorem router-new-live [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, x :- Nat, scope :- Nat]
  (= (xk-live-x P QL (List.cons Nat x O) L v (router-lk (router-new-row x scope))) true)
  (have hs (= (Nat.beq (:state (router-lk (router-new-row x scope))) rs-running) true)) (simp only [router-lk router-new-row Nat.beq_refl])
  (rw [(xk-go _ _ _ _ v _ hs) nat-mem-cons-or])
  (simp only [router-lk router-new-row Nat.beq_refl Bool.true_or Bool.or_true Bool.true_and Bool.and_true]))

(a/theorem routers-live-x-router-rows-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, owner :- Nat, scope :- Nat, loc :- Bool]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (router-rows w owner scope loc)) true))
  (intro h)
  (have h1 := (routers-live-x-router-ins-fresh P QL O L P QL (List.cons Nat (:next-id w) O) L w (router-new-row (:next-id w) scope)
                (fn [y :- RouterLK, q :- (= (xk-live-x P QL O L (rl-view w) y) true)]
                  (row-o-mono P QL O (List.cons Nat (:next-id w) O) L _ y (fn [z :- Nat, m :- (= (nat-mem z O) true)] (nat-mem-cons-of z (:next-id w) O m))
                    (xk-ins-view P QL O L w (router-new-row (:next-id w) scope) y q)))
                (rfl) (router-new-live P QL O L _ (:next-id w) scope) h))
  (have h3 := (routers-live-x-terminal-link P QL _ L _ (routers-live-x-router-stream-rows P QL _ L _ h1)))
  (have h4 := (routers-live-x-spawn-rows P QL _ L _ owner (List.nil Nat) loc h3))
  (have st := (spawn-task (terminal-link (router-stream-rows (router-ins (bump w) (router-new-row (:next-id w) scope)))) owner (List.nil Nat) loc))
  (have sl := (spawn-live (terminal-link (router-stream-rows (router-ins (bump w) (router-new-row (:next-id w) scope)))) owner (List.nil Nat) loc))
  (rw [router-rows-next] at st sl)
  (have c := (live-clear P QL _ L _ (:next-id w) st sl h4))
  (have h5 := (routers-live-x-drop P QL O L P QL (List.cons Nat (:next-id w) O) L _ _ (row-drop-o P QL O L (:next-id w) _) h4 c))
  (simp only [router-rows])
  (exact (routers-live-x-task-upd P QL O L _ (+ (:next-id w) 4) task-no-handles task-no-handles-id task-lk-no-handles h5)))

(a/theorem routers-live-x-t-router-sealed-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- Nat, v :- Nat]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (:world (t-router-sealed w x v))) true))
  (intro h)
  (cases hx (Nat.beq x (:next-id w)))
  (case [false] (simp only [t-router-sealed hx refuse]) (exact h))
  (case [true]
    (have ex := (Nat.eq_of_beq_eq_true hx))
    (simp only [t-router-sealed hx accept])
    (have hs (= (Nat.beq (:state (router-lk (RouterRow.mk x rs-failed 0 (List.nil Nat) (List.nil Nat) (+ x 1) 0 0 0 0 1))) rs-running) false)) (simp only [router-lk])
    (have hn (= (xk-live-x P QL O L (rl-view (router-ins (bump w) (RouterRow.mk x rs-failed 0 (List.nil Nat) (List.nil Nat) (+ x 1) 0 0 0 0 1)))
                  (router-lk (RouterRow.mk x rs-failed 0 (List.nil Nat) (List.nil Nat) (+ x 1) 0 0 0 0 1))) true))
    (rw [(xk-stop _ _ _ _ _ _ hs)]) (simp only [router-lk Nat.beq_refl])
    (have h1 := (routers-live-x-router-ins-fresh P QL O L P QL O L w (RouterRow.mk x rs-failed 0 (List.nil Nat) (List.nil Nat) (+ x 1) 0 0 0 0 1)
                  (xk-ins-view P QL O L w (RouterRow.mk x rs-failed 0 (List.nil Nat) (List.nil Nat) (+ x 1) 0 0 0 0 1)) ex hn h))
    (exact (routers-live-x-end-link P QL O L _ (+ x 1) true v (routers-live-x-terminal-link P QL O L _ h1)))))

(tree/restate! GRL '[well-formed-append-raw well-formed-reply-rows well-formed-settle-reply])

;; ---------------------------------------------------------------------------
;; 16. The other row edits of a router keep its key: the callers of router-upd, by hand
;; ---------------------------------------------------------------------------

(a/theorem router-lk-dec [y :- RouterRow] (= (router-lk (router-dec-handles y)) (router-lk y)) (rfl))
(a/theorem router-lk-no-handles [y :- RouterRow] (= (router-lk (router-no-handles y)) (router-lk y)) (rfl))
(a/theorem router-lk-enqueue [d :- Nat, y :- RouterRow] (= (router-lk (router-enqueue-row d y)) (router-lk y)) (rfl))
(a/theorem router-lk-served [s :- Nat, b :- Bool, y :- RouterRow] (= (router-lk (router-served-row s b y)) (router-lk y)) (rfl))
(a/theorem router-lk-stage [tag :- Nat, v :- Nat, y :- RouterRow] (= (router-lk (router-stage-row tag v y)) (router-lk y)) (rfl))

(a/theorem routers-live-x-drop-router-handle-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- Nat]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (:world (drop-router-handle w x))) true))
  (intro h)
  (cases hc (router-find w x)) (case' [some c]) (case' [none])
  (simp only [drop-router-handle hc refuse]) (exact h)
  (cases hn (Nat.blt 0 (:handles c)))
  (simp only [drop-router-handle hc hn refuse]) (exact h)
  (simp only [drop-router-handle hc hn accept])
  (exact (routers-live-x-router-upd P QL O L w x router-dec-handles router-lk-dec h)))
(a/theorem routers-live-x-sub-enqueue-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- RouterRow, d :- Nat, e :- Nat]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (:world (sub-enqueue w x d e))) true))
  (intro h)
  (cases hf (source-find w (:ctl x))) (case' [some c]) (case' [none])
  (simp only [sub-enqueue hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream c) (link-pending w (:tail c))))
  (simp only [sub-enqueue hf hg refuse]) (exact h)
  (simp only [sub-enqueue hf hg accept])
  (exact (routers-live-x-router-upd P QL O L _ (:id x) (router-enqueue-row d) (router-lk-enqueue d)
           (routers-live-x-append-raw P QL O L _ (:ctl x) e (:tail c) (routers-live-x-reply-rows P QL O L w h)))))
(a/theorem routers-live-x-t-router-serve-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- Nat, d :- Nat, s :- Nat, v :- Nat]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (:world (t-router-serve w x d s v))) true))
  (intro h)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [t-router-serve hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.and (Nat.beq d (pending-head rx)) (Nat.blt 0 d))))
  (simp only [t-router-serve hf hg refuse]) (exact h)
  (cases hs (Nat.beq s (:next-id w)))
  (case [true] (simp only [t-router-serve hf hg hs accept])
    (exact (routers-live-x-settle-reply P QL O L _ d v (routers-live-x-router-stream-rows P QL O L _
             (routers-live-x-router-upd P QL O L w x (router-served-row s true) (router-lk-served s true) h)))))
  (case [false]
    (cases hm (reach-mem s (:streams rx)))
    (case [false] (simp only [t-router-serve hf hg hs hm refuse]) (exact h))
    (case [true] (simp only [t-router-serve hf hg hs hm accept])
      (exact (routers-live-x-router-upd P QL O L _ x (router-served-row s false) (router-lk-served s false)
               (routers-live-x-settle-reply P QL O L w d v h))))))
(a/theorem routers-live-x-t-router-stage-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World, x :- Nat, tag :- Nat, v :- Nat]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (:world (t-router-stage w x tag v))) true))
  (intro h)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [t-router-stage hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.or (Nat.beq tag rs-ended) (Nat.beq tag rs-failed))))
  (simp only [t-router-stage hf hg refuse]) (exact h)
  (simp only [t-router-stage hf hg accept])
  (exact (routers-live-x-router-upd P QL O L w x (router-stage-row tag v) (router-lk-stage tag v) h)))

;; the zeroing folds
(a/theorem rl-fold [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, f :- (=> World Nat World),
                    hf :- (forall [w :- World, x :- Nat] (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (f w x)) true))),
                    xs :- (List Nat)]
  (forall [w :- World] (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (nat-fold f w xs)) true)))
  (induction xs)
  (case [nil] (intros w h) (simp only [nat-fold]) (exact h))
  (case [cons y t ih] (intros w h) (simp only [nat-fold]) (exact (ih _ (hf w y h)))))
(a/theorem routers-live-x-zero-handles-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (zero-handles w)) true))
  (intro h)
  (have hc (forall [w :- World, x :- Nat] (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (comp-zero-handles w x)) true))))
  (intros w2 x h2) (exact (routers-live-x-comp-upd P QL O L w2 x comp-no-handles comp-no-handles-id comp-no-handles-pending h2))
  (have ht (forall [w :- World, x :- Nat] (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (task-zero-handles w x)) true))))
  (intros w2 x h2) (exact (routers-live-x-task-upd P QL O L w2 x task-no-handles task-no-handles-id task-lk-no-handles h2))
  (have hs (forall [w :- World, x :- Nat] (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (source-zero-handles w x)) true))))
  (intros w2 x h2) (exact (routers-live-x-source-upd P QL O L w2 x source-no-handles source-no-handles-id h2))
  (have hp (forall [w :- World, x :- Nat] (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (pub-zero-handles w x)) true))))
  (intros w2 x h2) (exact (routers-live-x-pub-upd P QL O L w2 x pub-no-handles pub-no-handles-id h2))
  (have hr (forall [w :- World, x :- Nat] (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (router-zero-handles w x)) true))))
  (intros w2 x h2) (exact (routers-live-x-router-upd P QL O L w2 x router-no-handles router-lk-no-handles h2))
  (simp only [zero-handles])
  (exact (rl-fold P QL O L router-zero-handles hr _ _ (rl-fold P QL O L pub-zero-handles hp _ _ (rl-fold P QL O L source-zero-handles hs _ _
           (rl-fold P QL O L task-zero-handles ht _ _ (rl-fold P QL O L comp-zero-handles hc _ _ h)))))))
(a/theorem routers-live-x-inherit-zero-hand [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World]
  (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (inherit-zero w)) true))
  (intro h)
  (have hc (forall [w :- World, x :- Nat] (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (comp-zero-handles w x)) true))))
  (intros w2 x h2) (exact (routers-live-x-comp-upd P QL O L w2 x comp-no-handles comp-no-handles-id comp-no-handles-pending h2))
  (have ht (forall [w :- World, x :- Nat] (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (task-zero-handles w x)) true))))
  (intros w2 x h2) (exact (routers-live-x-task-upd P QL O L w2 x task-no-handles task-no-handles-id task-lk-no-handles h2))
  (have hs (forall [w :- World, x :- Nat] (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (source-zero-handles w x)) true))))
  (intros w2 x h2) (exact (routers-live-x-source-upd P QL O L w2 x source-no-handles source-no-handles-id h2))
  (have hr (forall [w :- World, x :- Nat] (=> (= (routers-live-x P QL O L w) true) (= (routers-live-x P QL O L (router-zero-handles w x)) true))))
  (intros w2 x h2) (exact (routers-live-x-router-upd P QL O L w2 x router-no-handles router-lk-no-handles h2))
  (simp only [inherit-zero])
  (exact (rl-fold P QL O L router-zero-handles hr _ _ (rl-fold P QL O L source-zero-handles hs _ _
           (rl-fold P QL O L task-zero-handles ht _ _ (rl-fold P QL O L comp-zero-handles hc _ _ h))))))

;; ---------------------------------------------------------------------------
;; 17. The raw step and normalization on the tree
;; ---------------------------------------------------------------------------

(tree/restate! GRL '[well-formed-raw well-formed-normalize])

;; ---------------------------------------------------------------------------
;; 18. Rule R: the filter keeps every alive run and the task it runs
;; ---------------------------------------------------------------------------

(a/theorem xk-live-x-nil [v :- RLView, x :- RouterLK]
  (= (xk-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false v x) (xk-live v x))
  (simp only [xk-live-x xk-ex nat-mem Bool.false_or Bool.or_false Bool.false_and Bool.and_false]))
(a/theorem beq-add4 [a :- Nat, b :- Nat] (= (Nat.beq (+ a 4) (+ b 4)) (Nat.beq a b)) (rfl))
(a/theorem alive-of-alive [k :- Nat, r :- RunRow] (=> (= (run-alive-of k r) true) (= (run-alive r) true))
  (intro h) (simp only [run-alive-of Bool.and_eq_true] at h) (exact (And.left h)))

(a/theorem any-keep-mem [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), p :- (=> A Bool), xs :- (List A)]
  (=> (forall [a :- A] (=> (List.Mem a xs) (= (p a) true) (= (K (idf a)) true)))
      (= (tbl-any p xs) true) (= (tbl-any p (tbl-keep K idf xs)) true))
  (induction xs)
  (case [nil] (intros hk h) (simp [tbl-any] at h))
  (case [cons h t ih]
    (intros hk ha)
    (cases hp (p h))
    (case [true] (simp only [tbl-keep (hk h (List.Mem.head t) hp) tbl-any hp Bool.true_or]))
    (case [false]
      (simp only [tbl-any hp Bool.false_or] at ha)
      (have it := (ih (fn [a :- A, m :- (List.Mem a t), q :- (= (p a) true)] (hk a (List.Mem.tail h m) q)) ha))
      (cases hK (K (idf h)))
      (case [true] (simp only [tbl-keep hK tbl-any it Bool.or_true]))
      (case [false] (simp only [tbl-keep hK]) (exact it)))))
(a/theorem any-of-kept [K :- (=> Nat Bool), k :- Nat, rs :- (List RunRow)]
  (=> (forall [r :- RunRow] (=> (List.Mem r rs) (= (run-alive r) true) (= (Nat.beq (:of r) 0) false) (= (K (:of r)) true)))
      (= (Nat.beq k 0) false) (= (tbl-any (run-alive-of k) rs) true) (= (K k) true))
  (induction rs)
  (case [nil] (intros hk hz h) (simp [tbl-any] at h))
  (case [cons h t ih]
    (intros hk hz ha)
    (cases hp (run-alive-of k h))
    (case [true]
      (simp only [run-alive-of Bool.and_eq_true] at hp)
      (have e := (Nat.eq_of_beq_eq_true (And.right hp)))
      (rw [← e] at hz) (rw [← e])
      (exact (hk h (List.Mem.head t) (And.left hp) hz)))
    (case [false]
      (simp only [tbl-any hp Bool.false_or] at ha)
      (exact (ih (fn [r :- RunRow, m :- (List.Mem r t), q :- (= (run-alive r) true), z :- (= (Nat.beq (:of r) 0) false)] (hk r (List.Mem.tail h m) q z)) hz ha)))))

(a/theorem xk-live-filter [w :- World, K :- (=> Nat Bool), y :- RouterLK,
                           hK :- (forall [r :- RunRow] (=> (List.Mem r (:runs w)) (= (run-alive r) true) (= (K (:id r)) true))),
                           hT :- (forall [r :- RunRow] (=> (List.Mem r (:runs w)) (= (run-alive r) true) (= (Nat.beq (:of r) 0) false) (= (K (:of r)) true)))]
  (=> (= (xk-live (rl-view w) y) true) (= (xk-live (rl-view (filter-world K w)) y) true))
  (intro q)
  (cases hs (Nat.beq (:state y) rs-running))
  (case [false] (simp only [xk-live hs] at q) (simp only [xk-live hs]) (exact q))
  (case [true]
    (simp only [xk-live hs v-task-view v-live-view Bool.and_eq_true Bool.or_eq_true] at q)
    (have q2 := (And.right q))
    (cases q2)
    (case [inl a]
      (have ew := (Nat.eq_of_beq_eq_true (And.left q)))
      (have hz (= (Nat.beq (:worker y) 0) false)) (rw [ew])
      (have kk := (any-of-kept K (:worker y) (:runs w) hT hz (And.right a)))
      (have t2 (= (task-has (filter-world K w) (:worker y)) true))
      (simp only [task-has filter-world tbl-has-keep kk Bool.true_and]) (exact (And.left a))
      (have l2 (= (worker-live (filter-world K w) (:worker y)) true))
      (simp only [worker-live filter-world])
      (exact (any-keep-mem RunRow K run-id (run-alive-of (:worker y)) (:runs w)
               (fn [r :- RunRow, m :- (List.Mem r (:runs w)), p :- (= (run-alive-of (:worker y) r) true)] (hK r m (alive-of-alive (:worker y) r p)))
               (And.right a)))
      (simp only [xk-live hs v-task-view v-live-view (And.left q) t2 l2 Bool.and_self Bool.true_or]))
    (case [inr b]
      (have u (= (:unborn (rl-view (filter-world K w))) true)) (simp only [rl-view filter-world]) (exact (And.left b))
      (have o (= (nat-mem (:id y) (:owed (rl-view (filter-world K w)))) true)) (simp only [rl-view filter-world]) (exact (And.right b))
      (simp only [xk-live hs (And.left q) u o Bool.and_self Bool.or_true]))))

(a/theorem lks-filter-all [q :- (=> RouterLK Bool), p :- (=> RouterRow Bool), xs :- (List RouterRow)]
  (=> (= (tbl-all q (router-lks xs)) true) (= (tbl-all q (router-lks (tbl-filter p xs))) true))
  (induction xs)
  (case [nil] (intro h) (simp only [tbl-filter router-lks tbl-all]))
  (case [cons h t ih]
    (intro a)
    (simp only [router-lks tbl-all Bool.and_eq_true] at a)
    (cases hp (p h))
    (case [true] (simp only [tbl-filter hp router-lks tbl-all (And.left a) (ih (And.right a)) Bool.and_self]))
    (case [false] (simp only [tbl-filter hp]) (exact (ih (And.right a))))))

(a/theorem routers-live-x-filter-world [w :- World, K :- (=> Nat Bool),
                                        hK :- (forall [r :- RunRow] (=> (List.Mem r (:runs w)) (= (run-alive r) true) (= (K (:id r)) true))),
                                        hT :- (forall [r :- RunRow] (=> (List.Mem r (:runs w)) (= (run-alive r) true) (= (Nat.beq (:of r) 0) false) (= (K (:of r)) true)))]
  (=> (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false w) true) (= (filter-safe-for K w) true)
      (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false (filter-world K w)) true))
  (intros h hf)
  (have r := (routers-live-x-rest-of _ _ _ _ w h))
  (simp only [routers-live-x-rest rl-ok Bool.and_eq_true] at r)
  (have r1 (= (tbl-all (xk-below (:next-id w)) (router-lks (:routers w))) true)) (exact (And.left r))
  (have r2 (= (nat-nodup (tbl-ids router-id (:routers w))) true)) (rw [← ids-router-lks]) (exact (And.left (And.right r)))
  (have r3 (= (tbl-all (xk-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false (rl-view w)) (router-lks (:routers w))) true)) (exact (And.right (And.right r)))
  (have hr (= (routers-live-x-rest (List.nil Nat) (List.nil Nat) (List.nil Nat) false (filter-world K w)) true))
  (have e1 (= (:xs (rl-view (filter-world K w))) (router-lks (tbl-filter (router-kept (:base w)) (:routers w))))) (rfl)
  (have e2 (= (:n (rl-view (filter-world K w))) (:next-id w))) (rfl)
  (simp only [routers-live-x-rest rl-ok e1 e2 ids-router-lks Bool.and_eq_true])
  (refine' (And.intro _ (And.intro _ _)))
  (exact (lks-filter-all _ _ _ r1))
  (exact (nodup-filter-ids RouterRow router-id _ _ r2))
  (apply (lks-filter-all _ _ _))
  (apply (tbl-all-mono RouterLK _ _ _ _ r3))
  (intros y q)
  (rw [xk-live-x-nil] at q) (rw [xk-live-x-nil])
  (exact (xk-live-filter w K y hK hT q))
  (exact (routers-live-x-intro _ _ _ _ _ (well-formed-filter-world w K (routers-live-x-well-formed _ _ _ _ w h) hf) hr)))

(a/theorem keep-of-run [w :- World, r :- RunRow]
  (=> (= (normalized w) true) (List.Mem r (:runs w)) (= (run-alive r) true) (= (Nat.beq (:of r) 0) false) (= (keep-fn w (:of r)) true))
  (intros hn m ha oo)
  (have l := (normalized-runs w r hn m ha))
  (have lo (= (reach-mem (:of r) (run-contrib w r)) true)) (simp only [run-contrib ha reach-mem-append (nz-mem5 (:of r) oo) Bool.true_or Bool.or_true])
  (exact (keep-of-live w (:of r) (live-close w (:id r) (:of r) l (retain-run w r (:of r) m lo)))))

(a/theorem routers-live-x-rule-r-filter-hand [w :- World]
  (=> (= (normalized w) true) (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false w) true) (= (filter-safe w) true)
      (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false (rule-r-filter w)) true))
  (intros hn h hf)
  (rw [rule-r-filter-eq])
  (exact (routers-live-x-filter-world w (keep-fn w)
           (fn [r :- RunRow, hm :- (List.Mem r (:runs w)), ha :- (= (run-alive r) true)] (keep-of-live w (:id r) (normalized-runs w r hn hm ha)))
           (fn [r :- RunRow, hm :- (List.Mem r (:runs w)), ha :- (= (run-alive r) true), oo :- (= (Nat.beq (:of r) 0) false)] (keep-of-run w r hn hm ha oo))
           h hf)))

(a/theorem routers-live-x-rule-r-round [w :- World]
  (=> (= (acts-alive w) true) (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false w) true) (= (filter-safe (normalize w)) true)
      (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false (rule-r-round w)) true))
  (intros ha h hf)
  (simp only [rule-r-round])
  (exact (routers-live-x-rule-r-filter-hand (normalize w) (normalized-ok w (routers-live-x-well-formed _ _ _ _ w h) ha)
           (routers-live-x-normalize (List.nil Nat) (List.nil Nat) (List.nil Nat) false w h) hf)))

(a/theorem routers-live-x-rule-r-loop [fuel :- (List Nat)]
  (forall [w0 :- World] (=> (= (acts-alive w0) true) (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false w0) true) (= (rounds-safe-loop fuel w0) true)
                            (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false (rule-r-loop fuel (rule-r-round w0))) true)))
  (induction fuel)
  (case [nil] (intros w0 ha h hs) (simp only [rounds-safe-loop] at hs) (simp only [rule-r-loop]) (exact (routers-live-x-rule-r-round w0 ha h hs)))
  (case [cons x f ih]
    (intros w0 ha h hs)
    (simp only [rounds-safe-loop Bool.and_eq_true] at hs)
    (have h1 := (routers-live-x-rule-r-round w0 ha h (And.left hs)))
    (cases ho (no-orphans (rule-r-round w0)))
    (case [false]
      (simp only [ho] at hs) (simp only [rule-r-loop ho])
      (exact (ih (rule-r-round w0) (acts-alive-round w0 (routers-live-x-well-formed _ _ _ _ w0 h) ha) h1 (And.right hs))))
    (case [true] (simp only [rule-r-loop ho]) (exact h1))))

(a/theorem routers-live-x-rule-r [w :- World]
  (=> (= (acts-alive w) true) (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false w) true) (= (rule-r-safe w) true)
      (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false (rule-r w)) true))
  (intros ha h hs)
  (simp only [rule-r-safe] at hs) (simp only [rule-r])
  (exact (routers-live-x-rule-r-loop (rule-r-fuel w) w ha h hs)))

(a/theorem step-routers-live-x [w :- World, it :- Item]
  (=> (= (acts-parked w) true) (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false w) true) (= (rule-r-safe (:world (raw w it))) true)
      (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false (:world (world-step w it))) true))
  (intros hg h hs)
  (cases ha (:accepted (raw w it)))
  (case [false] (have e1 := (step-refuse w it ha)) (simp only [e1 refuse]) (exact h))
  (case [true]
    (have e2 := (step-accepted w it ha)) (rw [e2])
    (exact (routers-live-x-rule-r (:world (raw w it)) (raw-acts-alive w it hg)
             (routers-live-x-raw (List.nil Nat) (List.nil Nat) (List.nil Nat) false w it h) hs))))

;; ---------------------------------------------------------------------------
;; 19. routers-live through the step; the running routers' workers are distinct
;; ---------------------------------------------------------------------------

(a/theorem routers-live-x-of [w :- World]
  (=> (= (routers-live w) true) (= (routers-ok w) true) (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false w) true))
  (intros h ho)
  (simp only [routers-live routers-live-rest Bool.and_eq_true] at h)
  (simp only [routers-ok Bool.and_eq_true] at ho)
  (have hr (= (routers-live-x-rest (List.nil Nat) (List.nil Nat) (List.nil Nat) false w) true))
  (have e1 (= (:xs (rl-view w)) (router-lks (:routers w)))) (rfl)
  (have e2 (= (:n (rl-view w)) (:next-id w))) (rfl)
  (simp only [routers-live-x-rest rl-ok e1 e2 ids-router-lks Bool.and_eq_true])
  (refine' (And.intro _ (And.intro _ _)))
  (rw [all-router-lks]) (apply (tbl-all-mono RouterRow _ _ _ _ (And.left ho))) (intros y q) (exact q)
  (exact (And.right ho))
  (rw [all-router-lks]) (apply (tbl-all-mono RouterRow _ _ _ _ (And.right h))) (intros y q)
  (simp only [xk-live-x-nil xk-live-view]) (exact q)
  (exact (routers-live-x-intro _ _ _ _ w (And.left h) hr)))

(a/theorem routers-live-of-x [w :- World]
  (=> (= (routers-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false w) true) (= (routers-live w) true))
  (intro h)
  (have r := (routers-live-x-rest-of _ _ _ _ w h))
  (simp only [routers-live-x-rest rl-ok Bool.and_eq_true] at r)
  (have r3 (= (tbl-all (xk-live-x (List.nil Nat) (List.nil Nat) (List.nil Nat) false (rl-view w)) (router-lks (:routers w))) true)) (exact (And.right (And.right r)))
  (rw [all-router-lks] at r3)
  (simp only [routers-live routers-live-rest (routers-live-x-well-formed _ _ _ _ w h) Bool.true_and])
  (apply (tbl-all-mono RouterRow _ _ _ _ r3)) (intros y q)
  (simp only [xk-live-x-nil xk-live-view] at q) (exact q))

;; Theorem: routers-live through every step (the hypotheses of step-acts; routers-ok holds in every reachable world)
(a/theorem step-routers-live [w :- World, it :- Item]
  (=> (= (acts-parked w) true) (= (routers-live w) true) (= (routers-ok w) true) (= (rule-r-safe (:world (raw w it))) true)
      (= (routers-live (:world (world-step w it))) true))
  (intros hg h ho hs)
  (exact (routers-live-of-x _ (step-routers-live-x w it hg (routers-live-x-of w h ho) hs))))
(a/theorem routers-live-empty [] (= (routers-live empty-world) true) (rfl))
(a/theorem routers-live-rest-of [w :- World] (=> (= (routers-live w) true) (= (routers-live-rest w) true))
  (intro h) (simp only [routers-live Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem routers-live-intro [w :- World] (=> (= (well-formed w) true) (= (routers-live-rest w) true) (= (routers-live w) true))
  (intros h1 h2) (simp only [routers-live h1 h2 Bool.and_self]))

;; s2 from s3: a running router's worker is its ID + 4, so two running routers of distinct IDs have distinct
;; workers (with routers-ok no two routers share an ID: a worker names one router)
(a/theorem s3-of-live [w :- World, x :- RouterRow]
  (=> (= (Nat.beq (:state x) rs-running) true) (= (router-live w x) true) (= (:worker x) (+ (:id x) 4)))
  (intros hs h) (simp only [router-live hs Bool.and_eq_true] at h) (exact (Nat.eq_of_beq_eq_true (And.left h))))
(a/theorem worker-other-live [w :- World, x :- RouterRow, y :- RouterRow]
  (=> (= (Nat.beq (:state x) rs-running) true) (= (router-live w x) true) (= (router-live w y) true) (= (worker-other x y) true))
  (intros sx hx hy)
  (have ex := (s3-of-live w x sx hx))
  (cases sy (Nat.beq (:state y) rs-running))
  (case [false] (simp only [worker-other sy Bool.not_false Bool.true_or]))
  (case [true]
    (have ey := (s3-of-live w y sy hy))
    (cases ei (Nat.beq (:id y) (:id x)))
    (case [true] (simp only [worker-other sy ei Bool.not_true Bool.false_or Bool.true_or]))
    (case [false]
      (have ne (= (Nat.beq (:worker y) (:worker x)) false)) (rw [ex ey beq-add4]) (exact ei)
      (simp only [worker-other sy ei ne Bool.not_true Bool.not_false Bool.false_or Bool.or_true]))))

;; Theorem (s2): the running routers' workers are distinct
(a/theorem routers-live-workers-distinct [w :- World]
  (=> (= (routers-live-rest w) true) (= (workers-distinct w) true))
  (intro h)
  (simp only [routers-live-rest] at h)
  (simp only [workers-distinct])
  (apply (tbl-all-mono RouterRow _ _ _ _ h))
  (intros x hx)
  (cases sx (Nat.beq (:state x) rs-running))
  (case [false] (simp only [worker-own sx Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [worker-own sx Bool.not_true Bool.false_or])
    (apply (tbl-all-mono RouterRow _ _ _ _ h))
    (intros y hy) (exact (worker-other-live w x y sx hx hy))))

;; E4: marking a world unborn keeps routers-live (an owed obligation is exempt while unborn); clearing the mark is
;; the activation's (`act-owed`, through the step)
(a/theorem router-live-set-unborn [w :- World, x :- RouterRow]
  (=> (= (router-live w x) true) (= (router-live (set-unborn w true) x) true))
  (intro h)
  (cases hs (Nat.beq (:state x) rs-running))
  (case [false] (simp only [router-live hs] at h) (simp only [router-live hs]) (exact h))
  (case [true]
    (simp only [router-live hs Bool.and_eq_true Bool.or_eq_true] at h)
    (have t (= (task-has (set-unborn w true) (:worker x)) (task-has w (:worker x)))) (rfl)
    (have l (= (worker-live (set-unborn w true) (:worker x)) (worker-live w (:worker x)))) (rfl)
    (have u (= (:unborn (set-unborn w true)) true)) (rfl)
    (have o (= (:owed (set-unborn w true)) (:owed w))) (rfl)
    (simp only [router-live hs t l u o Bool.true_and Bool.and_eq_true Bool.or_eq_true])
    (have h2 := (And.right h))
    (cases h2)
    (case [inl a] (exact (And.intro (And.left h) (Or.inl a))))
    (case [inr b] (exact (And.intro (And.left h) (Or.inr (And.right b)))))))
(a/theorem routers-live-rest-set-unborn [w :- World]
  (=> (= (routers-live-rest w) true) (= (routers-live-rest (set-unborn w true)) true))
  (intro h)
  (simp only [routers-live-rest] at h)
  (have e (= (:routers (set-unborn w true)) (:routers w))) (rfl)
  (simp only [routers-live-rest e])
  (apply (tbl-all-mono RouterRow _ _ _ _ h))
  (intros x q) (exact (router-live-set-unborn w x q)))
