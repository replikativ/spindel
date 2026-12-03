(ns ^:ansatz/lean spindel.completion.savepoint-owner
  "An armed savepoint's owner run is alive and is no computation's run (`savepoint-owner-alive`), through every
  step on the generic tree (spindel.pres.tree), and T21's wind-down leaves no run alive (`t21-no-alive-run`).
  Together with I1's R1 (a resource's owner run exists) they give GK's savepoint clause: once released, no
  resource is an armed savepoint, so root 6 is empty (spindel.completion.quiet, docs/readings.md R3.1-3).

  Theorems:
    step-savepoint-owner-alive   i1-runs w, savepoint-owner-alive w, rule-r-safe raw -> savepoint-owner-alive (world-step w it)
    t21-no-alive-run             acts-parked w -> no run of T21's world is alive
    t21-no-held-savepoint        acts-parked w, i1-runs w, savepoint-owner-alive w -> no resource of T21's world is held"
  (:require [ansatz.core :as a]
            [clojure.string :as str]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.pres.tree :as tree]
            [spindel.pres.frames :as frames]
            [spindel.pres.part :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.inv.i1-runs :refer :all]
            [spindel.inv.i8 :refer :all]))

;; ---------------------------------------------------------------------------
;; The part savepoint-owner-alive
;;
;; 1. In words: every held savepoint resource z (`res-held`: kind savepoint, phase armed) has its owner below
;;    the allocator, and every run row with the owner's id is alive, has its `of` below the allocator, is no
;;    computation's run (no computation row has id `of`) and lists z in `resources`. `savepoint-owner-alive-rest`.
;; 2. View: comps (ids only), next-id, res, runs. Finer, column level: the run key `sv-run-key` (id, of,
;;    alive, resources).
;; 3. Exempt form: none at commit. Inside T14's local part and T12 the run dies before its resources are
;;    cancelled; the own proofs below close that gap within the composite (`sv-kill-cancel-res`).
;; 4. Cells: a run update that keeps the run key (the bundle's extra argument), or that parks the run (alive
;;    goes up); run, resource and computation deletes and Rule R's filter (fewer rows); inserts and `bump` (the
;;    allocator only grows; a new run's or computation's id is the allocator, above every owner and `of`);
;;    the computation edits of the edge cells keep the computation ids; a resource update that leaves the row
;;    unheld (cancel, fire).
;; 5. Content (:over): T14's local part and T12 (the run dies, then `cancel-res` cancels every held savepoint it
;;    lists; T12's computation branches complete a computation's run, which holds none), T17's arm (a new held
;;    savepoint of an alive task run, listed by `run-arm`), T15's ack (the acknowledged resource leaves its
;;    owner's list and the table). The facts from the path: the run is a row; T12's run has an entity (I1's R2,
;;    from the step's companion `i1-runs`, or the local retire's task); T17's run is alive and, for a savepoint,
;;    a task's run (transition's guard `arm-allowed`).
;; 6. Companions: i1-runs (R2, at T12).
;; ---------------------------------------------------------------------------

;; ===========================================================================
;; Part A. The predicate
;; ===========================================================================

(a/defn sv-run-ok [cs :- (List CompRow), n :- Nat, z :- ResRow, r :- RunRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id r) (:owner z)))
           (Bool.and (run-alive r) (Bool.and (Nat.blt (:of r) n)
                     (Bool.and (Bool.not (tbl-has comp-id (:of r) cs)) (nat-mem (:id z) (:resources r)))))))
(a/defn sv-res-ok [cs :- (List CompRow), rs :- (List RunRow), n :- Nat, z :- ResRow] Bool
  (Bool.or (Bool.not (res-held z)) (Bool.and (Nat.blt (:owner z) n) (tbl-all (sv-run-ok cs n z) rs))))
(a/defn sv-keys-ok [cs :- (List CompRow), rs :- (List RunRow), zs :- (List ResRow), n :- Nat] Bool
  (tbl-all (sv-res-ok cs rs n) zs))
(a/defn savepoint-owner-alive-rest [w :- World] Bool (sv-keys-ok (:comps w) (:runs w) (:res w) (:next-id w)))
(a/defn savepoint-owner-alive [w :- World] Bool (Bool.and (well-formed w) (savepoint-owner-alive-rest w)))

(a/theorem savepoint-owner-alive-well-formed [w :- World] (=> (= (savepoint-owner-alive w) true) (= (well-formed w) true))
  (intro h) (simp only [savepoint-owner-alive Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem savepoint-owner-alive-rest-of [w :- World] (=> (= (savepoint-owner-alive w) true) (= (savepoint-owner-alive-rest w) true))
  (intro h) (simp only [savepoint-owner-alive Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem savepoint-owner-alive-intro [w :- World]
  (=> (= (well-formed w) true) (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive w) true))
  (intros h1 h2) (simp only [savepoint-owner-alive h1 h2 Bool.and_self]))
(a/theorem savepoint-owner-alive-parts [w :- World]
  (=> (= (savepoint-owner-alive w) true)
      (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (savepoint-owner-alive-well-formed w h))))

;; ===========================================================================
;; Part B. Cells
;; ===========================================================================

;; ---- the computation ids and the allocator: a larger allocator, and no new computation id below the old one
(a/theorem sv-run-ok-mono [cs :- (List CompRow), cs2 :- (List CompRow), n :- Nat, n2 :- Nat, z :- ResRow,
                           hn :- (<= n n2),
                           hc :- (forall [x :- Nat] (=> (= (Nat.blt x n) true) (= (tbl-has comp-id x cs2) true) (= (tbl-has comp-id x cs) true))),
                           r :- RunRow]
  (=> (= (sv-run-ok cs n z r) true) (= (sv-run-ok cs2 n2 z r) true))
  (intro h)
  (cases hi (Nat.beq (:id r) (:owner z)))
  (case [false] (simp only [sv-run-ok hi Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-run-ok hi Bool.not_true Bool.false_or Bool.and_eq_true] at h)
    (have hb := (And.left (And.right h)))
    (have hb2 (= (Nat.blt (:of r) n2) true))
    (simp only [Nat.blt_eq] at hb) (simp only [Nat.blt_eq]) (omega)
    (have hnc (= (tbl-has comp-id (:of r) cs2) false))
    (cases hx (tbl-has comp-id (:of r) cs2))
    (case [false] (rfl))
    (case [true]
      (have c := (hc (:of r) hb hx))
      (have d := (And.left (And.right (And.right h))))
      (simp only [c Bool.not_true] at d) (cases d))
    (simp only [sv-run-ok hi (And.left h) hb2 hnc (And.right (And.right (And.right h))) Bool.not_true Bool.not_false Bool.false_or Bool.and_self])))

(a/theorem sv-res-ok-mono [cs :- (List CompRow), cs2 :- (List CompRow), rs :- (List RunRow), n :- Nat, n2 :- Nat,
                           hn :- (<= n n2),
                           hc :- (forall [x :- Nat] (=> (= (Nat.blt x n) true) (= (tbl-has comp-id x cs2) true) (= (tbl-has comp-id x cs) true))),
                           z :- ResRow]
  (=> (= (sv-res-ok cs rs n z) true) (= (sv-res-ok cs2 rs n2 z) true))
  (intro h)
  (cases hh (res-held z))
  (case [false] (simp only [sv-res-ok hh Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-res-ok hh Bool.not_true Bool.false_or Bool.and_eq_true] at h)
    (have hb := (And.left h))
    (have hb2 (= (Nat.blt (:owner z) n2) true))
    (simp only [Nat.blt_eq] at hb) (simp only [Nat.blt_eq]) (omega)
    (simp only [sv-res-ok hh hb2 Bool.not_true Bool.false_or Bool.true_and])
    (exact (tbl-all-mono RunRow (sv-run-ok cs n z) (sv-run-ok cs2 n2 z) (sv-run-ok-mono cs cs2 n n2 z hn hc) rs (And.right h)))))

(a/theorem sv-keys-mono [cs :- (List CompRow), cs2 :- (List CompRow), rs :- (List RunRow), zs :- (List ResRow), n :- Nat, n2 :- Nat,
                         hn :- (<= n n2),
                         hc :- (forall [x :- Nat] (=> (= (Nat.blt x n) true) (= (tbl-has comp-id x cs2) true) (= (tbl-has comp-id x cs) true)))]
  (=> (= (sv-keys-ok cs rs zs n) true) (= (sv-keys-ok cs2 rs zs n2) true))
  (intro h)
  (exact (tbl-all-mono ResRow (sv-res-ok cs rs n) (sv-res-ok cs2 rs n2) (sv-res-ok-mono cs cs2 rs n n2 hn hc) zs h)))

;; the world form: same runs and resources, the allocator grows, no computation id below it appears
(a/theorem sv-rest-grow [w :- World, w2 :- World]
  (=> (= (:runs w2) (:runs w)) (= (:res w2) (:res w)) (<= (:next-id w) (:next-id w2))
      (forall [x :- Nat] (=> (= (Nat.blt x (:next-id w)) true) (= (tbl-has comp-id x (:comps w2)) true) (= (tbl-has comp-id x (:comps w)) true)))
      (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest w2) true))
  (intros e1 e2 hn hc h)
  (simp only [savepoint-owner-alive-rest e1 e2])
  (exact (sv-keys-mono (:comps w) (:comps w2) (:runs w) (:res w) (:next-id w) (:next-id w2) hn hc h)))
(a/theorem sv-comps-same [w :- World, w2 :- World]
  (=> (= (:comps w2) (:comps w))
      (forall [x :- Nat] (=> (= (Nat.blt x (:next-id w)) true) (= (tbl-has comp-id x (:comps w2)) true) (= (tbl-has comp-id x (:comps w)) true))))
  (intros e x hx h) (rw [e] at h) (exact h))
(a/theorem sv-comps-eq [w :- World, w2 :- World]
  (=> (forall [x :- Nat] (= (comp-exists-rest x w2) (comp-exists-rest x w)))
      (forall [x :- Nat] (=> (= (Nat.blt x (:next-id w)) true) (= (tbl-has comp-id x (:comps w2)) true) (= (tbl-has comp-id x (:comps w)) true))))
  (intros e x hx h)
  (have q := (e x)) (simp only [comp-exists-rest comp-has] at q)
  (rw [q] at h) (exact h))

(a/theorem savepoint-owner-alive-rest-bump [w :- World] (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (bump w)) true))
  (intro h) (exact (sv-rest-grow w (bump w) (rfl) (rfl) (Nat.le_succ (:next-id w)) (sv-comps-same w (bump w) (rfl)) h)))

;; a new computation's id is the allocator, above every `of` the part constrains
(a/theorem sv-comp-ins-has [w :- World, r :- CompRow]
  (=> (= (comp-id r) (:next-id w))
      (forall [x :- Nat] (=> (= (Nat.blt x (:next-id w)) true) (= (tbl-has comp-id x (:comps (bump (comp-ins w r)))) true)
                             (= (tbl-has comp-id x (:comps w)) true))))
  (intros hr x hx h)
  (cases hb (Nat.beq (comp-id r) x))
  (case [true]
    (have e (= (comp-id r) x)) (exact (Nat.eq_of_beq_eq_true hb))
    (rw [hr] at e) (rw [← e] at hx) (simp only [Nat.blt_eq] at hx) (omega))
  (case [false] (simp only [bump comp-ins set-next-id set-comps tbl-ins tbl-has hb] at h) (exact h)))
(a/theorem savepoint-owner-alive-rest-comp-ins [w :- World, r :- CompRow]
  (=> (= (comp-id r) (:next-id w)) (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (bump (comp-ins w r))) true))
  (intros hr h) (exact (sv-rest-grow w (bump (comp-ins w r)) (rfl) (rfl) (Nat.le_succ (:next-id w)) (sv-comp-ins-has w r hr) h)))
(a/theorem savepoint-owner-alive-rest-comp-upd [w :- World, x :- Nat, f :- (=> CompRow CompRow),
                                                hid :- (forall [c :- CompRow] (= (comp-id (f c)) (comp-id c)))]
  (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (comp-upd w x f)) true))
  (intro h) (exact (sv-rest-grow w (comp-upd w x f) (rfl) (rfl) (Nat.le_refl _) (sv-comps-eq w (comp-upd w x f) (fn [y :- Nat] (comp-exists-eq-comp-upd-eq w x f hid y))) h)))
(a/theorem savepoint-owner-alive-rest-comp-del [w :- World, x :- Nat]
  (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (comp-del w x)) true))
  (intro h)
  (exact (sv-rest-grow w (comp-del w x) (rfl) (rfl) (Nat.le_refl _)
           (fn [y :- Nat, hy :- (= (Nat.blt y (:next-id w)) true), q :- (= (tbl-has comp-id y (:comps (comp-del w x))) true)]
             (has-del-sub CompRow comp-id x y (:comps w) q)) h)))
;; the edge edits that adjust a creditor's pending count keep the computation ids
(a/theorem savepoint-owner-alive-rest-mark-edge [w :- World, x :- Nat] (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (mark-edge w x)) true))
  (intro h)
  (have e1 (= (:runs (mark-edge w x)) (:runs w))) (rw [(writes-mark-edge w x)])
  (have e2 (= (:res (mark-edge w x)) (:res w))) (rw [(writes-mark-edge w x)])
  (have e3 (= (:next-id (mark-edge w x)) (:next-id w))) (rw [(writes-mark-edge w x)])
  (exact (sv-rest-grow w (mark-edge w x) e1 e2 (Nat.le_of_eq (Eq.symm e3)) (sv-comps-eq w (mark-edge w x) (comp-exists-eq-mark-edge w x)) h)))
(a/theorem savepoint-owner-alive-rest-unmark-edge [w :- World, x :- Nat] (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (unmark-edge w x)) true))
  (intro h)
  (have e1 (= (:runs (unmark-edge w x)) (:runs w))) (rw [(writes-unmark-edge w x)])
  (have e2 (= (:res (unmark-edge w x)) (:res w))) (rw [(writes-unmark-edge w x)])
  (have e3 (= (:next-id (unmark-edge w x)) (:next-id w))) (rw [(writes-unmark-edge w x)])
  (exact (sv-rest-grow w (unmark-edge w x) e1 e2 (Nat.le_of_eq (Eq.symm e3)) (sv-comps-eq w (unmark-edge w x) (comp-exists-eq-unmark-edge w x)) h)))
(a/theorem savepoint-owner-alive-rest-remove-edge [w :- World, x :- Nat] (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (remove-edge w x)) true))
  (intro h)
  (have e1 (= (:runs (remove-edge w x)) (:runs w))) (rw [(writes-remove-edge w x)])
  (have e2 (= (:res (remove-edge w x)) (:res w))) (rw [(writes-remove-edge w x)])
  (have e3 (= (:next-id (remove-edge w x)) (:next-id w))) (rw [(writes-remove-edge w x)])
  (exact (sv-rest-grow w (remove-edge w x) e1 e2 (Nat.le_of_eq (Eq.symm e3)) (sv-comps-eq w (remove-edge w x) (comp-exists-eq-remove-edge w x)) h)))
(a/theorem savepoint-owner-alive-rest-drop-cred [w :- World, a :- Nat] (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (drop-cred-edges w a)) true))
  (intro h) (exact (sv-rest-grow w (drop-cred-edges w a) (rfl) (rfl) (Nat.le_refl _) (sv-comps-eq w (drop-cred-edges w a) (comp-exists-eq-drop-cred w a)) h)))
(a/theorem savepoint-owner-alive-rest-drop-act [w :- World, a :- Nat] (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (drop-act w a)) true))
  (intro h) (exact (sv-rest-grow w (drop-act w a) (rfl) (rfl) (Nat.le_refl _) (sv-comps-eq w (drop-act w a) (comp-exists-eq-drop-cred w a)) h)))
(a/theorem savepoint-owner-alive-rest-drop-edges [w :- World, p :- (=> EdgeRow Bool)] (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (drop-edges w p)) true))
  (intro h) (exact (sv-rest-grow w (drop-edges w p) (rfl) (rfl) (Nat.le_refl _) (sv-comps-eq w (drop-edges w p) (comp-exists-eq-drop-edges w p)) h)))

;; ---- runs: a run update keeps the run key, or parks the run (alive goes up); a delete; a new run above every owner
(a/structure SvRunKey [] (id Nat) (of Nat) (alive Bool) (resources (List Nat)))
(a/defn sv-run-key [r :- RunRow] SvRunKey (SvRunKey.mk (:id r) (:of r) (run-alive r) (:resources r)))
(a/structure SvUpKey [] (id Nat) (of Nat) (resources (List Nat)))
(a/defn sv-up-key [r :- RunRow] SvUpKey (SvUpKey.mk (:id r) (:of r) (:resources r)))

(a/theorem sv-run-ok-up [cs :- (List CompRow), n :- Nat, z :- ResRow, q :- RunRow, q2 :- RunRow]
  (=> (= (sv-up-key q2) (sv-up-key q)) (=> (= (run-alive q) true) (= (run-alive q2) true))
      (= (sv-run-ok cs n z q) true) (= (sv-run-ok cs n z q2) true))
  (intros hk ha h)
  (have e1 (= (:id q2) (:id q))) (exact (congrArg (fn [k :- SvUpKey] (:id k)) hk))
  (have e2 (= (:of q2) (:of q))) (exact (congrArg (fn [k :- SvUpKey] (:of k)) hk))
  (have e3 (= (:resources q2) (:resources q))) (exact (congrArg (fn [k :- SvUpKey] (:resources k)) hk))
  (cases hi (Nat.beq (:id q) (:owner z)))
  (case [false] (simp only [sv-run-ok e1 hi Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-run-ok hi Bool.not_true Bool.false_or Bool.and_eq_true] at h)
    (simp only [sv-run-ok e1 e2 e3 hi (ha (And.left h)) (And.left (And.right h)) (And.left (And.right (And.right h)))
                (And.right (And.right (And.right h))) Bool.not_true Bool.false_or Bool.and_self])))
(a/theorem sv-up-of-key [r :- RunRow, r2 :- RunRow] (=> (= (sv-run-key r2) (sv-run-key r)) (= (sv-up-key r2) (sv-up-key r)))
  (intro hk)
  (have e1 (= (:id r2) (:id r))) (exact (congrArg (fn [k :- SvRunKey] (:id k)) hk))
  (have e2 (= (:of r2) (:of r))) (exact (congrArg (fn [k :- SvRunKey] (:of k)) hk))
  (have e3 (= (:resources r2) (:resources r))) (exact (congrArg (fn [k :- SvRunKey] (:resources k)) hk))
  (simp only [sv-up-key e1 e2 e3]))
(a/theorem sv-alive-of-key [r :- RunRow, r2 :- RunRow] (=> (= (sv-run-key r2) (sv-run-key r)) (= (run-alive r) true) (= (run-alive r2) true))
  (intros hk ha)
  (have e (= (run-alive r2) (run-alive r))) (exact (congrArg (fn [k :- SvRunKey] (:alive k)) hk))
  (rw [e]) (exact ha))

(a/theorem savepoint-owner-alive-rest-run-upd-up [w :- World, x :- Nat, f :- (=> RunRow RunRow),
                                                  hk :- (forall [r :- RunRow] (= (sv-up-key (f r)) (sv-up-key r))),
                                                  ha :- (forall [r :- RunRow] (=> (= (run-alive r) true) (= (run-alive (f r)) true)))]
  (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (run-upd w x f)) true))
  (intro h)
  (simp only [savepoint-owner-alive-rest sv-keys-ok run-upd set-runs])
  (simp only [savepoint-owner-alive-rest sv-keys-ok] at h)
  (apply (tbl-all-mono ResRow (sv-res-ok (:comps w) (:runs w) (:next-id w)) _ _ (:res w) h))
  (intros z hz)
  (cases hh (res-held z))
  (case [false] (simp only [sv-res-ok hh Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-res-ok hh Bool.not_true Bool.false_or Bool.and_eq_true] at hz)
    (simp only [sv-res-ok hh (And.left hz) Bool.not_true Bool.false_or Bool.true_and])
    (exact (tbl-all-upd RunRow run-id x f (sv-run-ok (:comps w) (:next-id w) z) (sv-run-ok (:comps w) (:next-id w) z)
             (fn [q :- RunRow, h1 :- (= (sv-run-ok (:comps w) (:next-id w) z q) true), h2 :- (= (Nat.beq (run-id q) x) true)]
               (sv-run-ok-up (:comps w) (:next-id w) z q (f q) (hk q) (ha q) h1))
             (fn [q :- RunRow, h1 :- (= (sv-run-ok (:comps w) (:next-id w) z q) true), h2 :- (= (Nat.beq (run-id q) x) false)] h1)
             (:runs w) (And.right hz)))))
(a/theorem savepoint-owner-alive-run-upd-up [w :- World, x :- Nat, f :- (=> RunRow RunRow),
                                             hf :- (forall [r :- RunRow] (= (run-id (f r)) (run-id r))),
                                             hk :- (forall [r :- RunRow] (= (sv-up-key (f r)) (sv-up-key r))),
                                             ha :- (forall [r :- RunRow] (=> (= (run-alive r) true) (= (run-alive (f r)) true)))]
  (=> (= (savepoint-owner-alive w) true) (= (savepoint-owner-alive (run-upd w x f)) true))
  (intro h)
  (exact (savepoint-owner-alive-intro _ (well-formed-run-upd w x f hf (savepoint-owner-alive-well-formed w h))
           (savepoint-owner-alive-rest-run-upd-up w x f hk ha (savepoint-owner-alive-rest-of w h)))))
(a/theorem savepoint-owner-alive-run-upd [w :- World, x :- Nat, f :- (=> RunRow RunRow),
                                          hf :- (forall [r :- RunRow] (= (run-id (f r)) (run-id r))),
                                          hk :- (forall [r :- RunRow] (= (sv-run-key (f r)) (sv-run-key r)))]
  (=> (= (savepoint-owner-alive w) true) (= (savepoint-owner-alive (run-upd w x f)) true))
  (exact (savepoint-owner-alive-run-upd-up w x f hf (fn [r :- RunRow] (sv-up-of-key r (f r) (hk r))) (fn [r :- RunRow] (sv-alive-of-key r (f r) (hk r))))))
;; resume keeps the run key; a park makes the run alive
(a/theorem run-wake-sv-key [r :- RunRow] (= (sv-run-key (run-wake r)) (sv-run-key r))
  (have e (= (run-alive (run-wake r)) (run-alive r))) (exact (congrArg (fn [k :- RunKey] (:alive k)) (run-wake-run-key r)))
  (simp only [sv-run-key]) (rw [e]))

(a/theorem savepoint-owner-alive-rest-run-del [w :- World, x :- Nat]
  (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (run-del w x)) true))
  (intro h)
  (simp only [savepoint-owner-alive-rest sv-keys-ok run-del set-runs])
  (simp only [savepoint-owner-alive-rest sv-keys-ok] at h)
  (apply (tbl-all-mono ResRow (sv-res-ok (:comps w) (:runs w) (:next-id w)) _ _ (:res w) h))
  (intros z hz)
  (cases hh (res-held z))
  (case [false] (simp only [sv-res-ok hh Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-res-ok hh Bool.not_true Bool.false_or Bool.and_eq_true] at hz)
    (simp only [sv-res-ok hh (And.left hz) Bool.not_true Bool.false_or Bool.true_and])
    (exact (tbl-all-del RunRow run-id x (sv-run-ok (:comps w) (:next-id w) z) (sv-run-ok (:comps w) (:next-id w) z)
             (fn [q :- RunRow, h1 :- (= (sv-run-ok (:comps w) (:next-id w) z q) true), h2 :- (= (Nat.beq (run-id q) x) false)] h1)
             (:runs w) (And.right hz)))))

(a/theorem savepoint-owner-alive-rest-run-ins [w :- World, r :- RunRow]
  (=> (= (run-id r) (:next-id w)) (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (bump (run-ins w r))) true))
  (intros hr h)
  (have h1 (= (savepoint-owner-alive-rest (run-ins w r)) true))
  (simp only [savepoint-owner-alive-rest sv-keys-ok run-ins set-runs tbl-ins])
  (simp only [savepoint-owner-alive-rest sv-keys-ok] at h)
  (apply (tbl-all-mono ResRow (sv-res-ok (:comps w) (:runs w) (:next-id w)) _ _ (:res w) h))
  (intros z hz)
  (cases hh (res-held z))
  (case [false] (simp only [sv-res-ok hh Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-res-ok hh Bool.not_true Bool.false_or Bool.and_eq_true] at hz)
    (have ne (= (Nat.beq (:id r) (:owner z)) false))
    (have hb := (And.left hz)) (simp only [Nat.blt_eq] at hb)
    (cases hq (Nat.beq (:id r) (:owner z)))
    (case [false] (rfl))
    (case [true] (have e (= (:id r) (:owner z))) (exact (Nat.eq_of_beq_eq_true hq)) (have e2 (= (:id r) (:next-id w))) (exact hr) (omega))
    (simp only [sv-res-ok tbl-all sv-run-ok hh ne (And.left hz) (And.right hz) Bool.not_true Bool.not_false Bool.false_or Bool.true_or Bool.true_and]))
  (exact (savepoint-owner-alive-rest-bump _ h1)))

;; ---- resources: an update that leaves the row unheld (cancel, fire); a delete
(a/theorem cancel-row-unheld [z :- ResRow] (= (res-held (res-cancel-row z)) false)
  (have c (= (Nat.beq rp-cancelling rp-armed) false)) (rfl)
  (cases hp (Nat.beq (:phase z) rp-armed))
  (case [true] (simp only [res-cancel-row hp res-held c Bool.and_false]))
  (case [false] (simp only [res-cancel-row hp res-held Bool.and_false])))
(a/theorem fired-row-unheld [z :- ResRow] (= (res-held (res-set-phase rp-fired z)) false)
  (have c (= (Nat.beq rp-fired rp-armed) false)) (rfl)
  (simp only [res-set-phase res-held c Bool.and_false]))

(a/theorem savepoint-owner-alive-rest-resource-upd [w :- World, x :- Nat, f :- (=> ResRow ResRow),
                                                    hn :- (forall [z :- ResRow] (= (res-held (f z)) false))]
  (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (resource-upd w x f)) true))
  (intro h)
  (simp only [savepoint-owner-alive-rest sv-keys-ok resource-upd set-res])
  (simp only [savepoint-owner-alive-rest sv-keys-ok] at h)
  (exact (tbl-all-upd ResRow resource-id x f (sv-res-ok (:comps w) (:runs w) (:next-id w)) (sv-res-ok (:comps w) (:runs w) (:next-id w))
           (fn [z :- ResRow, h1 :- (= (sv-res-ok (:comps w) (:runs w) (:next-id w) z) true), h2 :- (= (Nat.beq (resource-id z) x) true)]
             (Eq.trans (congrArg (fn [b :- Bool] (Bool.or (Bool.not b) (Bool.and (Nat.blt (:owner (f z)) (:next-id w)) (tbl-all (sv-run-ok (:comps w) (:next-id w) (f z)) (:runs w))))) (hn z))
                       (Eq.refl true)))
           (fn [z :- ResRow, h1 :- (= (sv-res-ok (:comps w) (:runs w) (:next-id w) z) true), h2 :- (= (Nat.beq (resource-id z) x) false)] h1)
           (:res w) h)))
(a/theorem savepoint-owner-alive-resource-upd-unheld [w :- World, x :- Nat, f :- (=> ResRow ResRow),
                                                      hf :- (forall [z :- ResRow] (= (resource-id (f z)) (resource-id z))),
                                                      hn :- (forall [z :- ResRow] (= (res-held (f z)) false))]
  (=> (= (savepoint-owner-alive w) true) (= (savepoint-owner-alive (resource-upd w x f)) true))
  (intro h)
  (exact (savepoint-owner-alive-intro _ (well-formed-resource-upd w x f hf (savepoint-owner-alive-well-formed w h))
           (savepoint-owner-alive-rest-resource-upd w x f hn (savepoint-owner-alive-rest-of w h)))))
(a/theorem savepoint-owner-alive-rest-resource-del [w :- World, x :- Nat]
  (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (resource-del w x)) true))
  (intro h)
  (simp only [savepoint-owner-alive-rest sv-keys-ok resource-del set-res])
  (simp only [savepoint-owner-alive-rest sv-keys-ok] at h)
  (exact (tbl-all-del ResRow resource-id x (sv-res-ok (:comps w) (:runs w) (:next-id w)) (sv-res-ok (:comps w) (:runs w) (:next-id w))
           (fn [z :- ResRow, h1 :- (= (sv-res-ok (:comps w) (:runs w) (:next-id w) z) true), h2 :- (= (Nat.beq (resource-id z) x) false)] h1)
           (:res w) h)))

;; ---- Rule R's filter: fewer computations, runs and resources
(a/theorem savepoint-owner-alive-rest-filter [w :- World, K :- (=> Nat Bool)]
  (=> (= (savepoint-owner-alive-rest w) true) (= (savepoint-owner-alive-rest (filter-world K w)) true))
  (intro h)
  (simp only [savepoint-owner-alive-rest sv-keys-ok] at h)
  (have hc (forall [x :- Nat] (=> (= (Nat.blt x (:next-id w)) true) (= (tbl-has comp-id x (tbl-keep K comp-id (:comps w))) true)
                                  (= (tbl-has comp-id x (:comps w)) true))))
  (intros x hx q) (simp only [tbl-has-keep Bool.and_eq_true] at q) (exact (And.right q))
  (have h1 (= (tbl-all (sv-res-ok (tbl-keep K comp-id (:comps w)) (tbl-keep K run-id (:runs w)) (:next-id w)) (:res w)) true))
  (apply (tbl-all-mono ResRow (sv-res-ok (:comps w) (:runs w) (:next-id w)) _ _ (:res w) h))
  (intros z hz)
  (have hz2 := (sv-res-ok-mono (:comps w) (tbl-keep K comp-id (:comps w)) (:runs w) (:next-id w) (:next-id w) (Nat.le_refl _) hc z hz))
  (cases hh (res-held z))
  (case [false] (simp only [sv-res-ok hh Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-res-ok hh Bool.not_true Bool.false_or Bool.and_eq_true] at hz2)
    (simp only [sv-res-ok hh (And.left hz2) Bool.not_true Bool.false_or Bool.true_and])
    (exact (tbl-all-keep-same RunRow K run-id _ (:runs w) (And.right hz2))))
  (simp only [savepoint-owner-alive-rest sv-keys-ok filter-world])
  (exact (tbl-all-keep-same ResRow K resource-id _ (:res w) h1)))

;; ---- the bundle and its cells (the run update keeps the run key by default; a park is a site)
(def GSV (mk-bundle 'savepoint-owner-alive [] "savepoint-owner-alive-" {'well-formed-run-upd ['(fn [r :- RunRow] (Eq.refl (sv-run-key r))) 4]}))
(swap! (:renames GSV) assoc 'well-formed-parts 'savepoint-owner-alive-parts)
(defpart GSV :reads '[comps next-id res runs]
  :cells {'well-formed-run-upd 'savepoint-owner-alive-run-upd
          'well-formed-bump '(savepoint-owner-alive-rest-bump w R)
          'well-formed-scope-ins-fresh '(savepoint-owner-alive-rest-bump (scope-ins w r) (Eq.trans (rfl) R))
          'well-formed-task-ins-fresh '(savepoint-owner-alive-rest-bump (task-ins w r) (Eq.trans (rfl) R))
          'well-formed-source-ins-fresh '(savepoint-owner-alive-rest-bump (source-ins w r) (Eq.trans (rfl) R))
          'well-formed-act-ins-fresh '(savepoint-owner-alive-rest-bump (act-ins w r) (Eq.trans (rfl) R))
          'well-formed-fork-ins-fresh '(savepoint-owner-alive-rest-bump (fork-ins w r) (Eq.trans (rfl) R))
          'well-formed-insert-edge-fresh '(savepoint-owner-alive-rest-bump (insert-edge w (edge-set-id (:next-id w) e)) (Eq.trans (rfl) R))
          'well-formed-comp-ins-fresh '(savepoint-owner-alive-rest-comp-ins w r h0 R)
          'well-formed-run-ins-fresh '(savepoint-owner-alive-rest-run-ins w r h0 R)
          'well-formed-comp-upd '(savepoint-owner-alive-rest-comp-upd w x f hid R)
          'well-formed-comp-del-unref '(savepoint-owner-alive-rest-comp-del w x R)
          'well-formed-mark-edge '(savepoint-owner-alive-rest-mark-edge w x R)
          'well-formed-unmark-edge '(savepoint-owner-alive-rest-unmark-edge w x R)
          'well-formed-remove-edge '(savepoint-owner-alive-rest-remove-edge w x R)
          'well-formed-drop-cred-edges '(savepoint-owner-alive-rest-drop-cred w a R)
          'well-formed-drop-act '(savepoint-owner-alive-rest-drop-act w a R)
          'well-formed-drop-edges '(savepoint-owner-alive-rest-drop-edges w p R)
          'well-formed-run-del '(savepoint-owner-alive-rest-run-del w x R)
          'well-formed-resource-del '(savepoint-owner-alive-rest-resource-del w x R)
          'well-formed-filter-world '(savepoint-owner-alive-rest-filter w K R)})

;; ===========================================================================
;; Part C. Own proofs: a run dies and its savepoints are cancelled; T17's arm; T15's ack
;; ===========================================================================

;; ---- cancel-res cancels every listed resource: a held row is either cancelled (its id is listed) or satisfies the part
(a/defn sv-clear [cs :- (List CompRow), rs :- (List RunRow), n :- Nat, L :- (List Nat), z :- ResRow] Bool
  (Bool.or (sv-res-ok cs rs n z) (nat-mem (:id z) L)))
(a/theorem sv-cancel-fold [cs :- (List CompRow), rs :- (List RunRow), n :- Nat, L :- (List Nat)]
  (forall [w :- World] (=> (= (tbl-all (sv-clear cs rs n L) (:res w)) true) (= (tbl-all (sv-res-ok cs rs n) (:res (nat-fold res-cancel w L))) true)))
  (induction L)
  (case [nil]
    (intros w h) (simp only [nat-fold])
    (apply (tbl-all-mono ResRow (sv-clear cs rs n (List.nil Nat)) _ _ (:res w) h))
    (intros z hz) (simp only [sv-clear nat-mem Bool.or_false] at hz) (exact hz))
  (case [cons y t ih]
    (intros w h) (simp only [nat-fold]) (apply (ih (res-cancel w y)))
    (have e (= (:res (res-cancel w y)) (tbl-upd resource-id y res-cancel-row (:res w)))) (rfl)
    (rw [e])
    (apply (tbl-all-upd ResRow resource-id y res-cancel-row (sv-clear cs rs n (List.cons Nat y t)) (sv-clear cs rs n t) _ _ (:res w) h))
    (intros z h1 h2) (simp only [sv-clear sv-res-ok cancel-row-unheld Bool.not_false Bool.true_or])
    (intros z h1 h2)
    (have ne (= (Nat.beq y (:id z)) false)) (exact (beq-symm-false _ _ h2))
    (simp only [sv-clear nat-mem ne] at h1) (simp only [sv-clear]) (exact h1)))

(a/theorem sv-runs-cancel-res [w :- World, r :- RunRow] (= (:runs (cancel-res w r)) (:runs w))
  (exact (nat-fold-frame (List RunRow) (fn [v :- World] (:runs v)) res-cancel (fn [v :- World, y :- Nat] (Eq.refl (:runs v))) (:resources r) w)))
(a/theorem sv-comps-cancel-res [w :- World, r :- RunRow] (= (:comps (cancel-res w r)) (:comps w))
  (exact (nat-fold-frame (List CompRow) (fn [v :- World] (:comps v)) res-cancel (fn [v :- World, y :- Nat] (Eq.refl (:comps v))) (:resources r) w)))
(a/theorem sv-next-cancel-res [w :- World, r :- RunRow] (= (:next-id (cancel-res w r)) (:next-id w))
  (exact (nat-fold-frame Nat (fn [v :- World] (:next-id v)) res-cancel (fn [v :- World, y :- Nat] (Eq.refl (:next-id v))) (:resources r) w)))

;; the run r dies in w1 (its row is f of the old one, same id); cancel-res then repairs the part
(a/theorem sv-kill-cancel-res [w :- World, w1 :- World, r :- RunRow, f :- (=> RunRow RunRow),
                               hf :- (forall [q :- RunRow] (= (:id (f q)) (:id q)))]
  (=> (List.Mem r (:runs w))
      (= (:res w1) (:res w)) (= (:runs w1) (tbl-upd run-id (:id r) f (:runs w))) (= (:next-id w1) (:next-id w))
      (forall [x :- Nat] (= (tbl-has comp-id x (:comps w1)) (tbl-has comp-id x (:comps w))))
      (= (savepoint-owner-alive-rest w) true)
      (= (savepoint-owner-alive-rest (cancel-res w1 r)) true))
  (intros hm e1 e2 e3 ec h)
  (simp only [savepoint-owner-alive-rest sv-keys-ok] at h)
  (simp only [savepoint-owner-alive-rest sv-keys-ok (sv-runs-cancel-res w1 r) (sv-comps-cancel-res w1 r) (sv-next-cancel-res w1 r) e2 e3])
  (have hc (forall [x :- Nat] (=> (= (Nat.blt x (:next-id w)) true) (= (tbl-has comp-id x (:comps w1)) true) (= (tbl-has comp-id x (:comps w)) true))))
  (intros x hx q) (rw [(ec x)] at q) (exact q)
  (apply (sv-cancel-fold (:comps w1) (tbl-upd run-id (:id r) f (:runs w)) (:next-id w) (:resources r) w1))
  (rw [e1])
  (apply (tbl-all-mono ResRow (sv-res-ok (:comps w) (:runs w) (:next-id w)) _ _ (:res w) h))
  (intros z hz)
  (cases hh (res-held z))
  (case [false] (simp only [sv-clear sv-res-ok hh Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-res-ok hh Bool.not_true Bool.false_or Bool.and_eq_true] at hz)
    (cases ho (Nat.beq (:id r) (:owner z)))
    (case [true]
      (have q := (tbl-all-mem RunRow (sv-run-ok (:comps w) (:next-id w) z) r (:runs w) (And.right hz) hm))
      (simp only [sv-run-ok ho Bool.not_true Bool.false_or Bool.and_eq_true] at q)
      (simp only [sv-clear (And.right (And.right (And.right q))) Bool.or_true]))
    (case [false]
      (have a (= (tbl-all (sv-run-ok (:comps w1) (:next-id w) z) (tbl-upd run-id (:id r) f (:runs w))) true))
      (apply (tbl-all-upd RunRow run-id (:id r) f (sv-run-ok (:comps w) (:next-id w) z) (sv-run-ok (:comps w1) (:next-id w) z) _ _ (:runs w) (And.right hz)))
      (intros q h1 h2)
      (have eq (= (:id q) (:id r))) (exact (Nat.eq_of_beq_eq_true h2))
      (have ne (= (Nat.beq (:id (f q)) (:owner z)) false)) (rw [(hf q) eq]) (exact ho)
      (simp only [sv-run-ok ne Bool.not_false Bool.true_or])
      (intros q h1 h2) (exact (sv-run-ok-mono (:comps w) (:comps w1) (:next-id w) (:next-id w) z (Nat.le_refl _) hc q h1))
      (simp only [sv-clear sv-res-ok hh (And.left hz) a Bool.not_true Bool.false_or Bool.and_self Bool.true_or]))))

;; ---- T14's local part
(a/theorem sv-cancel-acts-comps [w :- World, rid :- Nat, x :- Nat] (= (tbl-has comp-id x (:comps (cancel-acts w rid))) (tbl-has comp-id x (:comps w)))
  (simp only [cancel-acts])
  (exact (nat-fold-frame Bool (fn [v :- World] (tbl-has comp-id x (:comps v))) drop-act (fn [v :- World, y :- Nat] (comp-exists-eq-drop-cred v y x)) _ w)))
(a/theorem sv-cancel-acts-res [w :- World, rid :- Nat] (= (:res (cancel-acts w rid)) (:res w))
  (simp only [cancel-acts]) (exact (nat-fold-frame (List ResRow) (fn [v :- World] (:res v)) drop-act (fn [v :- World, y :- Nat] (Eq.refl (:res v))) _ w)))
(a/theorem sv-cancel-acts-runs [w :- World, rid :- Nat] (= (:runs (cancel-acts w rid)) (:runs w))
  (simp only [cancel-acts]) (exact (nat-fold-frame (List RunRow) (fn [v :- World] (:runs v)) drop-act (fn [v :- World, y :- Nat] (Eq.refl (:runs v))) _ w)))
(a/theorem sv-cancel-acts-next [w :- World, rid :- Nat] (= (:next-id (cancel-acts w rid)) (:next-id w))
  (simp only [cancel-acts]) (exact (nat-fold-frame Nat (fn [v :- World] (:next-id v)) drop-act (fn [v :- World, y :- Nat] (Eq.refl (:next-id v))) _ w)))

(a/theorem savepoint-owner-alive-cancel-mid [w :- World, r :- RunRow]
  (=> (List.Mem r (:runs w)) (= (savepoint-owner-alive w) true)
      (= (savepoint-owner-alive (cancel-res (cancel-acts (run-upd w (:id r) run-cancel-row) (:id r)) r)) true))
  (intros hm h)
  (have hs := (savepoint-owner-alive-well-formed w h))
  (have w1 := (well-formed-cancel-acts _ (:id r) (well-formed-run-upd w (:id r) run-cancel-row run-cancel-row-id hs)))
  (exact (savepoint-owner-alive-intro _ (well-formed-cancel-res _ r w1)
           (sv-kill-cancel-res w (cancel-acts (run-upd w (:id r) run-cancel-row) (:id r)) r run-cancel-row (fn [q :- RunRow] (Eq.refl (:id q))) hm
             (sv-cancel-acts-res _ (:id r)) (sv-cancel-acts-runs _ (:id r)) (sv-cancel-acts-next _ (:id r))
             (fn [x :- Nat] (sv-cancel-acts-comps _ (:id r) x)) (savepoint-owner-alive-rest-of w h)))))

;; ---- facts from the path: T12's run has an entity (R2 of i1-runs; a fork-local run's task); T17's run is alive and,
;; arming a savepoint, a task's run
(a/theorem sv-entity-of-i1 [w :- World, r :- RunRow]
  (=> (= (i1-runs w) true) (List.Mem r (:runs w)) (= (Bool.or (comp-has w (:of r)) (task-has w (:of r))) true))
  (intros h hm)
  (have a := (tbl-all-mem RunRow (r2-ok w) r (:runs w) (grk-2 (List.nil Nat) w (i1-runs-rest-of w h)) hm))
  (simp only [r2-ok Bool.and_eq_true] at a) (exact (And.left a)))
(a/theorem sv-entity-of-local [w :- World, r1 :- RunRow]
  (=> (= (Bool.and (run-alive r1) (run-of-local w r1)) true) (= (Bool.or (comp-has w (:of r1)) (task-has w (:of r1))) true))
  (intro h)
  (simp only [run-of-local task-local-id Bool.and_eq_true] at h)
  (have q := (And.right h))
  (cases hf (task-find w (:of r1)))
  (case [none] (simp only [hf opt-test] at q) (cases q))
  (case [some t] (simp only [task-has (tbl-find-has TaskRow task-id (:of r1) t (:tasks w) hf) Bool.or_true])))
(a/theorem sv-arm-alive [w :- World, r :- RunRow, kind :- Nat, fresh :- Nat]
  (=> (= (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (arm-allowed w r kind))) true) (= (run-alive r) true))
  (intro h) (simp only [run-normal Bool.and_eq_true] at h) (exact (And.left (And.left (And.right h)))))
(a/theorem sv-arm-task [w :- World, r :- RunRow, kind :- Nat, fresh :- Nat]
  (=> (= (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (arm-allowed w r kind))) true)
      (= (Bool.or (Bool.not (Nat.beq kind rk-savepoint)) (task-has w (:of r))) true))
  (intro h)
  (simp only [arm-allowed run-of-task Bool.and_eq_true] at h)
  (have q := (And.right (And.right (And.right h))))
  (cases hk (Nat.beq kind rk-savepoint))
  (case [false] (simp only [Bool.not_false Bool.true_or]))
  (case [true]
    (cases ht (task-has w (:of r)))
    (case [true] (simp only [Bool.or_true]))
    (case [false] (simp only [hk ht Bool.not_false Bool.or_true Bool.true_and Bool.not_true] at q) (cases q))))

;; a task id is no computation id, and below the allocator
(a/theorem sv-task-not-comp [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (task-has w x) true) (= (tbl-has comp-id x (:comps w)) false))
  (intros h ht)
  (cases hc (tbl-has comp-id x (:comps w)))
  (case [false] (rfl))
  (case [true]
    (have d := (comp-not-task w x h hc))
    (simp only [nat-mem-ids] at d) (simp only [task-has d] at ht) (cases ht)))
(a/theorem sv-task-below [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (task-has w x) true) (= (Nat.blt x (:next-id w)) true))
  (intros h ht)
  (have hi := (And.right (And.right (well-formed-parts w h))))
  (simp only [ids-ok ids-below all-ids tbl-all-nat-app Bool.and_eq_true] at hi)
  (have ta := (And.left (And.right (And.right (And.right (And.right hi))))))
  (have m (= (nat-mem x (tbl-ids task-id (:tasks w))) true)) (rw [nat-mem-ids]) (exact ht)
  (have q := (all-nat-mem (id-in-range (:next-id w)) x (tbl-ids task-id (:tasks w)) ta m))
  (simp only [id-in-range Bool.and_eq_true] at q) (exact (And.right q)))

;; ---- T17's arm: a new resource of an alive run; a held savepoint only for a task's run, which run-arm lists it in
(a/theorem sv-run-ok-arm [cs :- (List CompRow), n :- Nat, z :- ResRow, y :- Nat, q :- RunRow]
  (=> (= (sv-run-ok cs n z q) true) (= (sv-run-ok cs n z (run-arm y q)) true))
  (intro h)
  (cases hi (Nat.beq (:id q) (:owner z)))
  (case [false] (have e0 (= (:id (run-arm y q)) (:id q))) (rfl) (simp only [sv-run-ok e0 hi Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-run-ok hi Bool.not_true Bool.false_or Bool.and_eq_true] at h)
    (have m (= (nat-mem (:id z) (List.cons Nat y (:resources q))) true))
    (cases hy (Nat.beq y (:id z)))
    (case [true] (simp only [nat-mem hy]))
    (case [false] (simp only [nat-mem hy (And.right (And.right (And.right h)))]))
    (have e1 (= (:id (run-arm y q)) (:id q))) (rfl)
    (have e2 (= (run-alive (run-arm y q)) (run-alive q))) (rfl)
    (have e3 (= (:of (run-arm y q)) (:of q))) (rfl)
    (have e4 (= (:resources (run-arm y q)) (List.cons Nat y (:resources q)))) (rfl)
    (simp only [sv-run-ok e1 e2 e3 e4 hi m (And.left h) (And.left (And.right h)) (And.left (And.right (And.right h)))
                Bool.not_true Bool.false_or Bool.and_self])))
(a/defn sv-arm-ok [cs :- (List CompRow), n :- Nat, q :- RunRow] Bool
  (Bool.and (run-alive q) (Bool.and (Nat.blt (:of q) n) (Bool.not (tbl-has comp-id (:of q) cs)))))
(a/theorem savepoint-owner-alive-arm-raw [w :- World, r :- RunRow, kind :- Nat]
  (=> (List.Mem r (:runs w)) (= (run-alive r) true) (= (Bool.or (Bool.not (Nat.beq kind rk-savepoint)) (task-has w (:of r))) true)
      (= (savepoint-owner-alive w) true) (= (savepoint-owner-alive (arm-raw w r kind)) true))
  (intros hm ha ht h)
  (have hs := (savepoint-owner-alive-well-formed w h))
  (have hr := (savepoint-owner-alive-rest-of w h))
  (simp only [savepoint-owner-alive-rest sv-keys-ok] at hr)
  (have hb (= (Nat.blt (:id r) (+ (:next-id w) 1)) true))
  (have q := (run-below w r hs hm)) (simp only [Nat.blt_eq]) (omega)
  ;; the old resources: the allocator grows, run-arm only adds to the list
  (have a1 (= (tbl-all (sv-res-ok (:comps w) (tbl-upd run-id (:id r) (run-arm (:next-id w)) (:runs w)) (+ (:next-id w) 1)) (:res w)) true))
  (apply (tbl-all-mono ResRow (sv-res-ok (:comps w) (:runs w) (:next-id w)) _ _ (:res w) hr))
  (intros z hz)
  (have hz2 := (sv-res-ok-mono (:comps w) (:comps w) (:runs w) (:next-id w) (+ (:next-id w) 1) (Nat.le_succ _)
                 (fn [x :- Nat, a :- (= (Nat.blt x (:next-id w)) true), c :- (= (tbl-has comp-id x (:comps w)) true)] c) z hz))
  (cases hh (res-held z))
  (case [false] (simp only [sv-res-ok hh Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-res-ok hh Bool.not_true Bool.false_or Bool.and_eq_true] at hz2)
    (simp only [sv-res-ok hh (And.left hz2) Bool.not_true Bool.false_or Bool.true_and])
    (exact (tbl-all-upd RunRow run-id (:id r) (run-arm (:next-id w)) (sv-run-ok (:comps w) (+ (:next-id w) 1) z) (sv-run-ok (:comps w) (+ (:next-id w) 1) z)
             (fn [q :- RunRow, h1 :- (= (sv-run-ok (:comps w) (+ (:next-id w) 1) z q) true), h2 :- (= (Nat.beq (run-id q) (:id r)) true)]
               (sv-run-ok-arm (:comps w) (+ (:next-id w) 1) z (:next-id w) q h1))
             (fn [q :- RunRow, h1 :- (= (sv-run-ok (:comps w) (+ (:next-id w) 1) z q) true), h2 :- (= (Nat.beq (run-id q) (:id r)) false)] h1)
             (:runs w) (And.right hz2))))
  ;; the new resource: held only when it is a savepoint, of a task's run
  (have a0 (= (sv-res-ok (:comps w) (tbl-upd run-id (:id r) (run-arm (:next-id w)) (:runs w)) (+ (:next-id w) 1)
                (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed)) true))
  (cases hk (Nat.beq kind rk-savepoint))
  (case [false] (simp only [sv-res-ok res-held hk Bool.false_and Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [hk Bool.not_true Bool.false_or] at ht)
    (have p (= (sv-arm-ok (:comps w) (:next-id w) r) true))
    (simp only [sv-arm-ok ha (sv-task-below w (:of r) hs ht) (sv-task-not-comp w (:of r) hs ht) Bool.not_false Bool.and_self])
    (have u := (uniq-all RunRow run-id (sv-arm-ok (:comps w) (:next-id w)) r (:runs w) (lit-runs-nodup w hs) hm p))
    (have hin (forall [q :- RunRow] (=> (= (same-id-then run-id (run-id r) (sv-arm-ok (:comps w) (:next-id w)) q) true) (= (Nat.beq (run-id q) (:id r)) true)
                                        (= (sv-run-ok (:comps w) (+ (:next-id w) 1) (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed) (run-arm (:next-id w) q)) true))))
    (intros q h1 h2)
    (have h3 (= (Nat.beq (run-id q) (run-id r)) true)) (exact h2)
    (simp only [same-id-then h3 Bool.not_true Bool.false_or sv-arm-ok Bool.and_eq_true] at h1)
    (have hlt (= (Nat.blt (:of q) (+ (:next-id w) 1)) true))
    (have c := (And.left (And.right h1))) (simp only [Nat.blt_eq] at c) (simp only [Nat.blt_eq]) (omega)
    (have e1 (= (:id (run-arm (:next-id w) q)) (:id q))) (rfl)
    (have e2 (= (run-alive (run-arm (:next-id w) q)) (run-alive q))) (rfl)
    (have e3 (= (:of (run-arm (:next-id w) q)) (:of q))) (rfl)
    (have e4 (= (:resources (run-arm (:next-id w) q)) (List.cons Nat (:next-id w) (:resources q)))) (rfl)
    (have e5 (= (Nat.beq (:id q) (:id r)) true)) (exact h2)
    (simp only [sv-run-ok e1 e2 e3 e4 e5 (And.left h1) hlt (And.right (And.right h1)) nat-mem Nat.beq_refl Bool.not_true Bool.not_false Bool.false_or Bool.and_self])
    (have hout (forall [q :- RunRow] (=> (= (same-id-then run-id (run-id r) (sv-arm-ok (:comps w) (:next-id w)) q) true) (= (Nat.beq (run-id q) (:id r)) false)
                                         (= (sv-run-ok (:comps w) (+ (:next-id w) 1) (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed) q) true))))
    (intros q h1 h2)
    (have ne (= (Nat.beq (:id q) (:id r)) false)) (exact h2)
    (simp only [sv-run-ok ne Bool.not_false Bool.true_or])
    (have b := (tbl-all-upd RunRow run-id (:id r) (run-arm (:next-id w)) (same-id-then run-id (run-id r) (sv-arm-ok (:comps w) (:next-id w)))
                 (sv-run-ok (:comps w) (+ (:next-id w) 1) (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed)) hin hout (:runs w) u))
    (have eo (= (:owner (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed)) (:id r))) (rfl)
    (have hz0 (= (res-held (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed)) true))
    (have ek (= (:kind (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed)) kind)) (rfl)
    (have ep (= (Nat.beq (:phase (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed)) rp-armed) true)) (rfl)
    (simp only [res-held ek ep hk Bool.and_self])
    (simp only [sv-res-ok hz0 eo hb b Bool.not_true Bool.false_or Bool.and_self]))
  (exact (savepoint-owner-alive-intro _ (well-formed-arm-raw w r kind hs)
           (Eq.trans (rfl) (Eq.trans (congrArg (fn [b :- Bool] (Bool.and b (tbl-all (sv-res-ok (:comps w) (tbl-upd run-id (:id r) (run-arm (:next-id w)) (:runs w)) (+ (:next-id w) 1)) (:res w)))) a0)
                                     (Eq.trans (congrArg (fn [b :- Bool] (Bool.and true b)) a1) (rfl)))))))

;; ---- T15's ack: the resource leaves the table and its owner's list; every other row keeps its listing
(a/theorem sv-run-ok-unres [cs :- (List CompRow), n :- Nat, z :- ResRow, y :- Nat, q :- RunRow]
  (=> (= (Nat.beq (:id z) y) false) (= (sv-run-ok cs n z q) (sv-run-ok cs n z (run-unres y q))))
  (intro hne) (simp only [sv-run-ok run-unres (nat-mem-del (:id z) y (:resources q) hne)]))
(a/theorem savepoint-owner-alive-ack-raw [w :- World, z :- Nat, owner :- Nat]
  (=> (= (tbl-all (no-debtor z) (:edges w)) true) (= (savepoint-owner-alive w) true) (= (savepoint-owner-alive (ack-raw w z owner)) true))
  (intros hu h)
  (have hs := (savepoint-owner-alive-well-formed w h))
  (have hr := (savepoint-owner-alive-rest-of w h))
  (simp only [savepoint-owner-alive-rest sv-keys-ok] at hr)
  (have s := (all-sub-del ResRow (sv-res-ok (:comps w) (:runs w) (:next-id w)) resource-id z (:res w) hr))
  (have b (= (tbl-all (sv-res-ok (:comps w) (tbl-upd run-id owner (run-unres z) (:runs w)) (:next-id w)) (tbl-del resource-id z (:res w))) true))
  (apply (tbl-all-mono2 ResRow (sv-res-ok (:comps w) (:runs w) (:next-id w)) (fn [q :- ResRow] (Bool.not (Nat.beq (resource-id q) z))) _ _
           (tbl-del resource-id z (:res w)) s (del-ne-all ResRow resource-id z (:res w))))
  (intros zz h1 h2)
  (have ne (= (Nat.beq (:id zz) z) false)) (exact (bnot-true _ h2))
  (cases hh (res-held zz))
  (case [false] (simp only [sv-res-ok hh Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-res-ok hh Bool.not_true Bool.false_or Bool.and_eq_true] at h1)
    (simp only [sv-res-ok hh (And.left h1) Bool.not_true Bool.false_or Bool.true_and])
    (rw [(tbl-all-upd-same RunRow run-id owner (run-unres z) (sv-run-ok (:comps w) (:next-id w) zz)
           (fn [q :- RunRow] (Eq.symm (sv-run-ok-unres (:comps w) (:next-id w) zz z q ne))) (:runs w))])
    (exact (And.right h1)))
  (exact (savepoint-owner-alive-intro _ (well-formed-ack-raw w z owner hu hs) b)))

;; ===========================================================================
;; Part D. The table, the composite own proofs and the step
;; ===========================================================================

(tree/part! GSV
  :sites '{[well-formed-run-upd run-wake]             (savepoint-owner-alive-run-upd w x run-wake hf run-wake-sv-key h0)     ; resume: key kept
           [well-formed-run-upd run-park-row]         (savepoint-owner-alive-run-upd-up w x run-park-row hf                 ; park: alive goes up
                                                        (fn [r :- RunRow] (Eq.refl (sv-up-key r))) (fn [r :- RunRow, q :- (= (run-alive r) true)] (Eq.refl true)) h0)
           [well-formed-run-upd run-tick-park]        (savepoint-owner-alive-run-upd-up w x run-tick-park hf                ; take, parked: same
                                                        (fn [r :- RunRow] (Eq.refl (sv-up-key r))) (fn [r :- RunRow, q :- (= (run-alive r) true)] (Eq.refl true)) h0)
           [well-formed-resource-upd res-cancel-row]  (savepoint-owner-alive-resource-upd-unheld w x res-cancel-row hf cancel-row-unheld h0)   ; T14: cancelled
           [well-formed-resource-upd (res-set-phase rp-fired)] (savepoint-owner-alive-resource-upd-unheld w x (res-set-phase rp-fired) hf fired-row-unheld h0)}  ; T18: fired
  :over '{well-formed-cancel-run-local savepoint-owner-alive-cancel-run-local   ; T14 local: the run dies, cancel-res cancels what it lists
          well-formed-complete-raw     savepoint-owner-alive-complete-raw       ; T12: same for a task's run; a computation's run holds none
          well-formed-arm-park         savepoint-owner-alive-arm-park           ; T17: a new held savepoint of an alive task run
          well-formed-ack-raw          savepoint-owner-alive-ack-raw}           ; T15: the resource leaves the table and its run's list
  :ctx '{well-formed-cancel-run-local [(List.Mem r (:runs w))]                  ; the cancelled run is a row
         well-formed-complete-raw     [(List.Mem r (:runs w))                   ; the completed run is a row with an entity
                                       (= (Bool.or (comp-has w (:of r)) (task-has w (:of r))) true)]
         well-formed-arm-park         [(List.Mem r (:runs w)) (= (run-alive r) true)   ; the arming run: a row, alive, a task's for a savepoint
                                       (= (Bool.or (Bool.not (Nat.beq kind rk-savepoint)) (task-has w (:of r))) true)]}
  :own '{well-formed-raw                      [hi1 (= (i1-runs w) true)]         ; the companion i1-runs, from the step's input,
         well-formed-host-guarded-transition  [hi1 (= (i1-runs w) true)]         ;   down to T12
         well-formed-transition               [hi1 (= (i1-runs w) true)]
         well-formed-t12-complete             [hi1 (= (i1-runs w) true)]}
  :pass '{well-formed-job-apply     {well-formed-cancel-run-local [(tbl-find-mem RunRow run-id rid r (:runs w) hf)]}    ; run-find found it
          well-formed-t12-complete  {well-formed-complete-raw [(tok-run-mem w st r ht) (sv-entity-of-i1 w r hi1 (tok-run-mem w st r ht))]}  ; R2
          well-formed-retire-one    {well-formed-complete-raw [(retire-r1-mem w r r1 rid hf1) (sv-entity-of-local (retire-pre w r) r1 ha)]} ; a local task's run
          well-formed-t17-arm       {well-formed-arm-park [(tok-run-mem w st r ht) (sv-arm-alive w r kind fresh hg) (sv-arm-task w r kind fresh hg)]}})  ; the guard

;; ---- T14's local part: cancel-mid, then the cleanup entry and the debtor side
(tree/restate! GSV '[well-formed-cancel-debtor well-formed-cleanup-set])
(a/theorem savepoint-owner-alive-cancel-run-local [w :- World, r :- RunRow, rep :- Bool]
  (=> (List.Mem r (:runs w)) (= (savepoint-owner-alive w) true) (= (savepoint-owner-alive (cancel-run-local w r rep)) true))
  (intros hm h)
  (simp only [cancel-run-local])
  (exact (savepoint-owner-alive-cancel-debtor rep _ r (savepoint-owner-alive-cleanup-set _ (:id r) (cleanup-rows-of w r) (savepoint-owner-alive-cancel-mid w r hm h)))))

;; ---- T12: the run dies; a task's run cancels what it lists, a computation's run holds no held savepoint
(a/theorem sv-free-run-upd [w :- World, r :- RunRow, f :- (=> RunRow RunRow), hf :- (forall [q :- RunRow] (= (:id (f q)) (:id q)))]
  (=> (List.Mem r (:runs w)) (= (tbl-has comp-id (:of r) (:comps w)) true) (= (savepoint-owner-alive-rest w) true)
      (= (savepoint-owner-alive-rest (run-upd w (:id r) f)) true))
  (intros hm hc h)
  (simp only [savepoint-owner-alive-rest sv-keys-ok run-upd set-runs])
  (simp only [savepoint-owner-alive-rest sv-keys-ok] at h)
  (apply (tbl-all-mono ResRow (sv-res-ok (:comps w) (:runs w) (:next-id w)) _ _ (:res w) h))
  (intros z hz)
  (cases hh (res-held z))
  (case [false] (simp only [sv-res-ok hh Bool.not_false Bool.true_or]))
  (case [true]
    (simp only [sv-res-ok hh Bool.not_true Bool.false_or Bool.and_eq_true] at hz)
    (have ho (= (Nat.beq (:id r) (:owner z)) false))
    (cases hb (Nat.beq (:id r) (:owner z)))
    (case [false] (rfl))
    (case [true]
      (have q := (tbl-all-mem RunRow (sv-run-ok (:comps w) (:next-id w) z) r (:runs w) (And.right hz) hm))
      (simp only [sv-run-ok hb hc Bool.not_true Bool.false_or Bool.false_and Bool.and_false] at q) (cases q))
    (simp only [sv-res-ok hh (And.left hz) Bool.not_true Bool.false_or Bool.true_and])
    (exact (tbl-all-upd RunRow run-id (:id r) f (sv-run-ok (:comps w) (:next-id w) z) (sv-run-ok (:comps w) (:next-id w) z)
             (fn [q :- RunRow, h1 :- (= (sv-run-ok (:comps w) (:next-id w) z q) true), h2 :- (= (Nat.beq (run-id q) (:id r)) true)]
               (Eq.trans (congrArg (fn [b :- Bool] (Bool.or (Bool.not b) (Bool.and (run-alive (f q)) (Bool.and (Nat.blt (:of (f q)) (:next-id w))
                                       (Bool.and (Bool.not (tbl-has comp-id (:of (f q)) (:comps w))) (nat-mem (:id z) (:resources (f q))))))))
                                   (Eq.trans (congrArg (fn [m :- Nat] (Nat.beq m (:owner z))) (Eq.trans (hf q) (Nat.eq_of_beq_eq_true h2))) ho))
                         (Eq.refl true)))
             (fn [q :- RunRow, h1 :- (= (sv-run-ok (:comps w) (:next-id w) z q) true), h2 :- (= (Nat.beq (run-id q) (:id r)) false)] h1)
             (:runs w) (And.right hz)))))

(tree/restate! GSV '[well-formed-drop-edges well-formed-settle well-formed-cancel-res well-formed-fire-edge well-formed-nat-fold])
(a/theorem savepoint-owner-alive-complete-body-mid [w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (List.Mem r (:runs w)) (= (Bool.or (comp-has w (:of r)) (task-has w (:of r))) true) (= (savepoint-owner-alive w) true)
      (= (savepoint-owner-alive (:world (complete-body (run-upd w (:id r) run-complete-row) r res chg))) true))
  (intros hm he h)
  (have hs := (savepoint-owner-alive-well-formed w h))
  (have hs1 := (well-formed-run-upd w (:id r) run-complete-row run-complete-row-id hs))
  (cases hc (comp-find (run-upd w (:id r) run-complete-row) (:of r)))
  (case [none]
    (cases hk (task-find (run-upd w (:id r) run-complete-row) (:of r)))
    (case [none]
      (have a := (tbl-find-none-has CompRow comp-id (:of r) (:comps w) hc))
      (have b := (tbl-find-none-has TaskRow task-id (:of r) (:tasks w) hk))
      (simp only [comp-has task-has a b Bool.or_self] at he) (cases he))
    (case [some k]
      (simp only [complete-body hc hk complete-task])
      (have w1 := (well-formed-task-upd (run-upd w (:id r) run-complete-row) (:id k) (task-result-row res) (task-result-row-id res) hs1))
      (have g := (savepoint-owner-alive-intro _ (well-formed-cancel-res _ r w1)
                   (sv-kill-cancel-res w (task-upd (run-upd w (:id r) run-complete-row) (:id k) (task-result-row res)) r run-complete-row
                     (fn [q :- RunRow] (Eq.refl (:id q))) hm (rfl) (rfl) (rfl) (fn [x :- Nat] (Eq.refl (tbl-has comp-id x (:comps w)))) (savepoint-owner-alive-rest-of w h))))
      (exact (savepoint-owner-alive-nat-fold (fire-edge res) (savepoint-owner-alive-fire-edge res) _ _ g))))
  (case [some c]
    (have hcw (= (tbl-has comp-id (:of r) (:comps w)) true)) (exact (tbl-find-has CompRow comp-id (:of r) c (:comps w) hc))
    (have g := (savepoint-owner-alive-intro _ hs1 (sv-free-run-upd w r run-complete-row (fn [q :- RunRow] (Eq.refl (:id q))) hm hcw (savepoint-owner-alive-rest-of w h))))
    (cases hq (Nat.beq (:epoch r) (:epoch c)))
    (case [false] (simp only [complete-body hc hq]) (exact g))
    (case [true]
      (simp only [complete-body hc hq complete-comp])
      (exact (savepoint-owner-alive-settle _ (:id c) _ (savepoint-owner-alive-drop-edges _ (keep-completed-edge c) (savepoint-owner-alive-cancel-res _ r
               (savepoint-owner-alive-comp-upd _ (:id c) (comp-result-row res chg (:epoch r)) (comp-result-row-id res chg (:epoch r))
                 (comp-result-row-pending res chg (:epoch r)) g))))))))

(tree/restate! GSV '[well-formed-retire-after well-formed-run-cascade well-formed-finalize-if-final])
(a/theorem savepoint-owner-alive-complete-raw [w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (List.Mem r (:runs w)) (= (Bool.or (comp-has w (:of r)) (task-has w (:of r))) true) (= (savepoint-owner-alive w) true)
      (= (savepoint-owner-alive (complete-raw w r res chg)) true))
  (intros hm he h)
  (simp only [complete-raw])
  (exact (savepoint-owner-alive-finalize-if-final _ (:of r) (savepoint-owner-alive-run-cascade _ _ (savepoint-owner-alive-retire-after _ (:id r)
           (savepoint-owner-alive-complete-body-mid w r res chg hm he h))))))

;; ---- T17: arm, then the generic park
(tree/restate! GSV '[well-formed-take-park])
(a/theorem savepoint-owner-alive-arm-park [w :- World, r :- RunRow, kind :- Nat, k :- Nat]
  (=> (List.Mem r (:runs w)) (= (run-alive r) true) (= (Bool.or (Bool.not (Nat.beq kind rk-savepoint)) (task-has w (:of r))) true)
      (= (savepoint-owner-alive w) true) (= (savepoint-owner-alive (arm-park w r kind k)) true))
  (intros hm ha ht h)
  (simp only [arm-park])
  (exact (savepoint-owner-alive-take-park _ (run-arm (:next-id w) r) (:next-id w) k (savepoint-owner-alive-arm-raw w r kind hm ha ht h))))

;; ---- the step: raw (with the companion), then Rule R (its filter is a cell)
(tree/restate! GSV '[well-formed-raw well-formed-rule-r])
(a/theorem step-savepoint-owner-alive [w :- World, it :- Item]
  (=> (= (i1-runs w) true) (= (savepoint-owner-alive w) true) (= (rule-r-safe (:world (raw w it))) true)
      (= (savepoint-owner-alive (:world (world-step w it))) true))
  (intros hi h hs)
  (cases ha (:accepted (raw w it)))
  (case [false] (have e1 := (step-refuse w it ha)) (simp only [e1 refuse]) (exact h))
  (case [true] (have e2 := (step-accepted w it ha)) (rw [e2])
    (exact (savepoint-owner-alive-rule-r (:world (raw w it)) (savepoint-owner-alive-raw w it hi h) hs))))
(a/theorem savepoint-owner-alive-empty [] (= (savepoint-owner-alive empty-world) true) (rfl))

;; ===========================================================================
;; Part E. T21's wind-down leaves no run alive, so no held savepoint (with the part and I1's R1)
;;
;; The cascade cancels every run id of the world T21 starts from; the resource cancels and the closes before it
;; keep the run ids (`wind-start-run-ids`, `close-scope-keep-run-ids`). For each run q of the final world,
;; idle.clj Part G's `cascade-kill` at q's entity (every alive run of it is listed: all runs are) says q is dead.
;; ===========================================================================

(a/defn run-dead [q :- RunRow] Bool (Bool.not (run-alive q)))

(a/theorem wind-close-run-ids [w0 :- World, w :- World] (= (run-ids (wind-close w0 w)) (run-ids w))
  (simp only [wind-close])
  (exact (nat-fold-frame (List Nat) run-ids (close-scope-keep (kept-scopes w0)) (fn [v :- World, y :- Nat] (close-scope-keep-run-ids (kept-scopes w0) v y)) _ w)))

;; a cascade that cancels every run id of its start world leaves no run alive
(a/theorem cancel-all-dead [w :- World]
  (=> (= (well-formed w) true) (= (acts-alive w) true)
      (= (tbl-all run-dead (:runs (run-cascade w (cancel-jobs (run-ids w))))) true))
  (intros h ha)
  (have cv (= (tbl-all (cov-one (List.nil Nat) (cancel-jobs (run-ids w))) (run-ids w)) true))
  (apply (all-of-mem-r (cov-one (List.nil Nat) (cancel-jobs (run-ids w))) (run-ids w)))
  (intros y hy) (simp only [cov-one (cancel-jobs-cov y _ hy) Bool.or_true])
  (have cd := (cascade-done-ok w (cancel-jobs (run-ids w)) h ha))
  (simp only [cascade-done cascade-run] at cd)
  (apply (all-of-mem RunRow run-dead (:runs (run-cascade w (cancel-jobs (run-ids w))))))
  (intros q hq)
  (have k0 (= (alive-runs-listed (:of q) (run-ids w) (List.nil Nat) w) true))
  (apply (alive-runs-listed-intro _ _ _ w h))
  (simp only [alive-runs-listed-rest])
  (apply (all-of-mem RunRow (kd-one (:of q) (run-ids w) (List.nil Nat)) (:runs w)))
  (intros p hp)
  (have m (= (reach-mem (:id p) (run-ids w)) true))
  (rw [reach-mem-nat-mem]) (simp only [run-ids]) (exact (mem-ids-has RunRow run-id p (:runs w) hp))
  (simp only [kd-one m reach-mem Bool.not_false Bool.or_true Bool.true_or Bool.and_self])
  (have k := (cascade-kill (:of q) (run-ids w) _ w _ (List.nil Nat) k0 cv cd))
  (have nq := (tbl-all-mem RunRow (not-alive-of (:of q)) q _ k hq))
  (simp only [not-alive-of Nat.beq_refl Bool.not_true Bool.or_false] at nq)
  (simp only [run-dead]) (exact nq))

(a/theorem t21-no-alive-run [w :- World]
  (=> (= (acts-parked w) true) (= (:released w) false) (= (tbl-all run-dead (:runs (:world (t21-release-world w)))) true))
  (intros hga hr)
  (simp only [t21-release-world hr accept release-world-raw])
  (have hg0 := (acts-parked-wind-close w _ (acts-parked-wind-start w hga)))
  (have e (= (tbl-ids run-id (:runs w)) (run-ids (wind-close w (wind-start w)))))
  (rw [wind-close-run-ids wind-start-run-ids])
  (rw [e])
  (exact (cancel-all-dead _ (acts-parked-well-formed _ hg0) (acts-parked-acts-alive _ hg0))))

;; no held savepoint after T21: its owner run exists (R1), is alive (the part), and no run is
(a/defn res-unheld [z :- ResRow] Bool (Bool.not (res-held z)))
(a/theorem t21-no-held-savepoint [w :- World]
  (=> (= (acts-parked w) true) (= (i1-runs w) true) (= (savepoint-owner-alive w) true) (= (:released w) false)
      (= (tbl-all res-unheld (:res (:world (t21-release-world w)))) true))
  (intros hga hi h hr)
  (have q := (savepoint-owner-alive-rest-of _ (savepoint-owner-alive-t21-release-world w h)))
  (have i := (grk-1 (List.nil Nat) _ (i1-runs-rest-of _ (i1-runs-t21-release-world w hi))))
  (have d := (t21-no-alive-run w hga hr))
  (simp only [savepoint-owner-alive-rest sv-keys-ok] at q)
  (apply (tbl-all-mono2 ResRow (sv-res-ok (:comps (:world (t21-release-world w))) (:runs (:world (t21-release-world w))) (:next-id (:world (t21-release-world w))))
           (r1-ok (:runs (:world (t21-release-world w)))) res-unheld _ (:res (:world (t21-release-world w))) q i))
  (intros z h1 h2)
  (cases hh (res-held z))
  (case [false] (simp only [res-unheld hh Bool.not_false]))
  (case [true]
    (simp only [sv-res-ok hh Bool.not_true Bool.false_or Bool.and_eq_true] at h1)
    (simp only [r1-ok Bool.and_eq_true] at h2)
    (apply (any-elim RunRow (res-of-run z) (= (res-unheld z) true) _ (And.left h2)))
    (intros p mp hp)
    (simp only [res-of-run Bool.and_eq_true] at hp)
    (have a := (tbl-all-mem RunRow (sv-run-ok (:comps (:world (t21-release-world w))) (:next-id (:world (t21-release-world w))) z) p _ (And.right h1) mp))
    (simp only [sv-run-ok (And.left hp) Bool.not_true Bool.false_or Bool.and_eq_true] at a)
    (have b := (tbl-all-mem RunRow run-dead p _ d mp))
    (simp only [run-dead (And.left a) Bool.not_true] at b) (cases b)))
