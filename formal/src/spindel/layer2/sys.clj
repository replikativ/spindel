(ns ^:ansatz/lean spindel.layer2.sys
  "Layer 2, semantic: a system of worlds (notes/LAYER2.md §3-§5), kernel-checked.

  A cell holds one layer-1 `World`. A fork is a value copy of the parent's world; the child's
  inherited armed resources are recorded as dormant and settled by `wake`, which is a sequence of
  layer-1 items (a timer stays armed; any other resource fires `err ::forked` and is acknowledged).
  So every world of every reachable system satisfies the layer-1 top invariant `inv` (F5,
  spindel.top: chain, I5 observe, I9, I10 slice, I3), by `inv-step`; the system reachability
  `SysReach` and `sys-reach-inv` are in spindel.layer2.top.

  A cell's `parent` is the cell it was forked or instantiated from (0: a root world, index 0 is reserved) and
  its `owner` is the owning world's cell index (0: none), as the engine's `own-child!` keeps the owning world;
  transfer, `owned-under` and cleanup joins index the cell table with it. The owner scope of the fork marker
  (spec §8.1: `{child, owner}` in the parent, retained by its owner scope) is not a cell field: a counted (owned)
  fork has a layer-1 fork marker row in the owning world (`World.forks`, C1c stage B, spindel.owned), whose
  scope is `sys-own`'s argument; in that world's retention a marker keeps itself and its owner scope
  (spindel.retain `fork-keep`); see the C1c stage B paragraph below.

  A savepoint is a resource of kind `rk-savepoint` (S1 publish = T17 arm, which also records it as one of the
  world's own publications, §3.1 root 6; S2 resume = T18 fire + T15 acknowledge; S7 abandon = T14 cancel of its
  run; both only while the publication is pending, `pub-pending`; S9 dispose = abandon, then the basis goes). A publication records the savepoint's resource and a frozen basis (the world at the publishing
  commit). A derived world (fork, fork effect, instance) starts with the layer-1 item `inherit` (`inherit-world`:
  no own publication, the pending activation, Rule R); when its world holds runs of fork-local tasks, `inherit`
  waits for its first entry and follows T28 there (`derive-world`, `retire-cell`; spec §8.1 F6). `instantiate` makes an unborn cell from the basis, its
  pending activation the savepoint's resource (root 5); `activate` fires its pending savepoint, ends the pending
  activation and settles the other inherited resources.

  Theorems:
    F5      sinv-put (generic), sinv-step, sinv-fork, sinv-wake, sinv-drop, sinv-resume,
            sinv-instantiate, sinv-activate, sinv-abandon, sinv-init; pinv-publish, pinv-dispose
    frames  step-frame, fork-frame, fork-effect-frame, instantiate-frame
    copies  fork-copy (the child of a born cell starts from the parent's world, derived: `derive-world`),
            instantiate-copy and instantiate-indep (every instance of a publication starts from its basis,
            derived with the savepoint as its pending activation)
    guard   fork-refused, fork-effect-refused (a fork of an unborn cell changes nothing)
    S4      activate-born, activate-once (a second activation changes nothing)
    merge   sinv-merge, merge-frame, merge-refused (a refused merge changes nothing), merge-unchanged
            (a child that wrote no inherited source merges to the same parent)
    release sinv-idle-release, drop-step-comm (dropping a world commutes with every step elsewhere)
    C1      sinv-accept, sinv-complete, sinv-release-unborn (inv-release-unborn, spindel.top: only I10's E2
            reads `released`, and setting it only weakens E2), complete-latch. Completion soundness `cinv` (a live complete cell is
            ready: released and: unborn, or no run and every accepted child complete or
            collected): cinv-none, and kept by accept, complete, release-unborn, activate, drop,
            idle-release unconditionally; by fork, fork-effect, instantiate for an id no cell has
            accepted; by step, wake, resume, merge, publish, abandon (`cinv-step-q`, `cinv-wake-q`,
            `cinv-resume-q`, `cinv-merge-q`, `cinv-publish-q`, `cinv-abandon-q`; their earlier forms
            under the premise HQ were vacuous, HQ being false, and are deleted): under `qsinv` (every
            live cell is an E4-released unborn instance or holds spindel.completion.quiet-world's `quiet-world-inv`) and
            `qpinv` (every live publication's basis is released or holds quiet-world-inv), both kept by every
            operation (`qsinv-*`, `qpinv-*`). A fork or fork effect of an unborn cell (E4-released
            or not) is refused (`fork-refused`, `fork-effect-refused`): question 9, engine 54e3df1.

  C1c stage A (Z#70): `Cell.joins`, the host joins (`Join`: id, target, state pending / delivered / withdrawn);
  `sys-join` (admission), `sys-deliver` (delivery of the pending joins on complete targets), `sys-withdraw` (the
  host's withdraw fn, question 12), `complete-cell` delivers the rest (abandonment); a fork, fork effect or
  instance starts with none. System operations, not Items.

  C1c stage B (Z#71, spindel.owned): owned forks. `sys-own` (the count at the `(fork)` effect: a fork marker in the
  parent's world), `sys-owned-done` (`[:owned-done s child]`), `Cell.norm` (the inherited markers, W-NORMALIZE) and
  `sys-drain` (`[:normalize]`); both end with `sys-complete`, and `complete-ready` requires no marker (questions 15,
  16). Their invariants are the proof stage's.

  C2 (merge layer, option C): `Cell.sealed`, `sys-seal` (a sealed cell refuses host admissions and host source
  changes outside a slice, `cstep`); merge with an opaque per-source resolver (`pick`, `merge-writes`; `refuse-all`
  is today's L12: `merge-default`), guarded by the seals (child sealed, parent not) and §9 (`settled`); `sys-merge-release` (merge!: the child is
  released); `sys-xfer-reserve`/`sys-xfer-move`
  (R6: a root-owned fork's token moves to the new owner, uncounted); `sys-unseal`; `descendant` (R2, lineage).

  Not here: following mode (not in the engine either), sources created in the child (not merged), stream append
  on merge."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.cleanup :refer :all]
            [spindel.world-close :refer :all]
            [spindel.step :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.marks-step :refer [chain-to-marks-waiting]]
            [spindel.progress.measures :refer [quiescent]]
            [spindel.util :refer [fupd]]
            [spindel.completion.quiet]
            [spindel.completion.quiet-world]
            [spindel.ledger :refer [task-complete]]
            [spindel.owned :refer :all]
            [spindel.completion.drained :refer [fork-out]]
            [spindel.top :refer [inv]]))

(a/defn err-forked [] Nat 1)
;; Z#77: the world holds a run of a fork-local task (a fork, fork effect or instance of it retires them first)
(a/defn has-local [w :- World] Bool (tbl-any (run-of-local w) (:runs w)))
;; a savepoint is a resource of kind `rk-savepoint` (spindel.state); T17 records it as one of the
;; world's own publications (§3.1 root 6, `World.pubs`), and layer 2's `Pub` is the host's publication.

;; a world of the system: `parent`/`owner` are its fork marker (0 = the root world), `dormant` the
;; inherited resources not yet settled; an instance is `unborn` until its `pending` savepoint is fired.
;; C1 (T21 completion, Z#67): `kids` are the child cells this world accepted (its completion
;; obligations, never inherited), `complete` its completion (released, no run left, every accepted
;; child complete or collected; an unborn instance released before activation at once).
;; C1c stage A (Z#70): `joins` the pending host joins (`on-joined` / `await-joined`), one target task id per
;; subscription; never inherited (a fork, fork effect or instance starts with none)
;; C1c (question 12): a host join is one `on-joined` subscription: its id (the number of joins the cell admitted
;; before it), its target task id and its state, pending, delivered or withdrawn. Delivery and withdrawal race
;; (a CAS in the engine) and the winner is final: both act on a pending join only, so a join is delivered at
;; most once and a withdrawn one never. Entries are never removed (the engine prunes withdrawn ones lazily).
(a/structure Join [] (id Nat) (target Nat) (st Nat))
(a/defn js-pending [] Nat 0)
(a/defn js-delivered [] Nat 1)
(a/defn js-withdrawn [] Nat 2)
(a/defn join-id [j :- Join] Nat (:id j))
(a/defn jpend [j :- Join] Bool (Nat.beq (:st j) js-pending))
(a/defn hj-done [j :- Join] Join (if (jpend j) (Join.mk (:id j) (:target j) js-delivered) j))
(a/defn hj-drop [j :- Join] Join (if (jpend j) (Join.mk (:id j) (:target j) js-withdrawn) j))
(a/defn joins-map [f :- (=> Join Join), js :- (List Join)] (List Join)
  (match js nil (List.nil Join) (cons h t) (List.cons Join (f h) (joins-map f t))))
;; the live (pending) joins: the sidecar's `:pending-joins`
(a/defn pending-joins [js :- (List Join)] Nat (tbl-count jpend js))

;; Z#77: `rpend` = the world's inherited fork-local runs are not retired yet (`[:retire-local]` pending, the
;; engine's W-RETIRE); `rworld` is the creation snapshot, except that its allocator moves with every skip
;; (`skip-cell`) while `rpend` holds, so that `rinv` (world = rworld) survives ids taken by siblings. For a
;; mergeable fork it also supplies the inherited values and versions recorded by the engine at first touch.
;; `owner` is the owning world's cell index (0: none), not a scope. `used` is ghost state: the index has been
;; allocated (set by a fork, fork effect or instance, copied by every other operation, also by a drop). Since every
;; allocating `SysReach` constructor takes an unused index and no operation clears the flag, an index is allocated at
;; most once. Index 0 is reserved (used, never live, its own parent: `cfresh`): `parent = 0` means a root world.
(a/structure Cell [] (world World) (live Bool) (parent Nat) (owner Nat) (dormant (List Nat))
  (unborn Bool) (pending Nat) (kids (List Nat)) (complete Bool) (joins (List Join)) (norm (List Nat)) (sealed Bool)
  (rpend Bool) (rworld World) (mergeable Bool) (used Bool))

;; a publication: the cell and run that published, the savepoint's resource, the frozen basis; `used` is ghost
;; state: the index has held a publication (set by an accepted publish, kept by dispose), so no index is reused
(a/structure Pub [] (cell Nat) (res Nat) (run Nat) (basis World) (live Bool) (used Bool))

;; every live world satisfies the layer-1 bundle; so does every live publication's basis
;; (the top invariant `inv` of spindel.top: chain, I5 observe, I9, I10 slice, I3)
(a/defn sinv [cells :- (=> Nat Cell)] Prop
  (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (inv (:world (cells k))) true))))

(a/defn pinv [pubs :- (=> Nat Pub)] Prop
  (forall [p :- Nat] (=> (= (:live (pubs p)) true) (= (inv (:basis (pubs p))) true))))

(a/theorem sinv-put [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (sinv cells) (=> (= (:live c2) true) (= (inv (:world c2)) true)) (sinv (fupd cells k c2)))
  (intros hs hc)
  (simp only [sinv] at hs)
  (simp only [sinv])
  (intros j hl)
  (cases hjk (Nat.beq j k))
  (case [false]
    (simp only [fupd hjk] at hl)
    (simp only [fupd hjk])
    (exact (hs j hl)))
  (case [true]
    (have e (= j k)) (exact (Nat.eq_of_beq_eq_true hjk))
    (rw [e] at hl)
    (rw [e])
    (simp only [fupd-same] at hl)
    (simp only [fupd-same])
    (exact (hc hl))))

(a/theorem sinv-live-inv [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (= (:live (cells k)) true) (= (inv (:world (cells k))) true))
  (intros hs hl) (simp only [sinv] at hs) (exact (hs k hl)))
(a/theorem sinv-live [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (= (:live (cells k)) true) (= (chain-to-marks-waiting (:world (cells k))) true))
  (intros hs hl) (exact (inv-chain-to-marks-waiting _ (sinv-live-inv cells k hs hl))))

;; ---------------------------------------------------------------------------
;; L1: a layer-1 item in world k

;; C2 seal (spec §9, Z#74): a sealed world refuses, inside the item, the host items that change a source (T2 write, T27 rerun
;; and swap, deliver, post, semaphore release, append, close: an {:accepted false} entry, as a closed source's), so
;; that its diff stays as sealed. The admissions (spawn-top, create-comp-top, observe) are refused at admission (a
;; throw, no item), which this layer does not see: an admission taken before the seal is processed as usual, and
;; the §9 guard of merge waits for its work. Propagation continues: a body's items (a slice is held, as for
;; `host-item-refused`) and the internal items are not refused, nor are withdrawals, handles, pins, cancel and release.
(a/defn seal-item [it :- Item] Bool
  (match it
    (create-source st kind v fresh) false
    (create-source-top scope kind v fresh) false
    (write x v) true
    (track st x k fresh) false
    (observe d cb fresh) false
    (unobserve e) false
    (fire e tag val) false
    (resource-ack z) false
    (arm st kind k fresh) false
    (resource-fire z tag val) false
    (handle-drop x) false
    (pin x) false
    (unpin x) false
    (create-comp st c i b) false
    (create-comp-top sc c i b) false
    (spawn st b fresh ins loc) false
    (spawn-top sc b fresh ins loc) false
    (start c fresh) false
    (await st ds m k fresh mine) false
    (dispatch-comp c fresh) false
    (complete st tag val chg) false
    (schedule r) false
    (host-await d fresh) false
    (host-unawait e) false
    (handle-new x) false
    (deliver x v) true
    (post x v) true
    (take st x k fresh) false
    (release x) true
    (finalize r) false
    (cancel r) false
    (release-world) false
    (open-scope st s) false
    (close-scope s) false
    (detach k s) false
    (finally-enter st) false
    (finally-exit st) false
    (slice-exit r) false
    (create-link st l) false
    (create-link-top sc l) false
    (link-demand l k) false
    (link-realize l tag v n) false
    (append x v t) true
    (close x tag v) true
    (finally-leave st) false
    (own s m) false
    (owned-done s c) false
    (drain ids) false
    (retire-local v) false
    (reject st x) false
    (rerun c) true
    (inherit z) false))
(a/defn seal-shut [sealed :- Bool, w :- World, it :- Item] Bool
  (Bool.and sealed (Bool.and (seal-item it) (Bool.not (slice-held w)))))
;; the world after item `it` in a cell sealed or not: a refused item changes nothing
(a/defn cstep [sealed :- Bool, w :- World, it :- Item] World
  (if (seal-shut sealed w it) w (:world (world-step w it))))

(a/theorem chain-to-marks-waiting-cstep [sealed :- Bool, w :- World, it :- Item]
  (=> (= (chain-to-marks-waiting w) true) (= (chain-to-marks-waiting (cstep sealed w it)) true))
  (intro h)
  (cases hs (seal-shut sealed w it))
  (case [false] (simp only [cstep hs]) (exact (step-chain-to-marks-waiting w it h)))
  (case [true] (simp only [cstep hs]) (exact h)))
(a/theorem inv-cstep [sealed :- Bool, w :- World, it :- Item]
  (=> (= (inv w) true) (= (inv (cstep sealed w it)) true))
  (intro h)
  (cases hs (seal-shut sealed w it))
  (case [false] (simp only [cstep hs]) (exact (inv-step w it h)))
  (case [true] (simp only [cstep hs]) (exact h)))

(a/defn cell-step [c :- Cell, it :- Item] Cell
  (Cell.mk (cstep (:sealed c) (:world c) it) (:live c) (:parent c) (:owner c) (:dormant c)
           (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))

(a/defn sys-step [cells :- (=> Nat Cell), k :- Nat, it :- Item] (=> Nat Cell)
  (fupd cells k (cell-step (cells k) it)))

(a/theorem step-frame [cells :- (=> Nat Cell), k :- Nat, it :- Item, j :- Nat]
  (=> (Not (= j k)) (= (sys-step cells k it j) (cells j)))
  (intro hne)
  (simp only [sys-step fupd (nbeq-ne j k hne)]))

(a/theorem sinv-step [cells :- (=> Nat Cell), k :- Nat, it :- Item]
  (=> (sinv cells) (sinv (sys-step cells k it)))
  (intro hs)
  (have hc (=> (= (:live (cell-step (cells k) it)) true) (= (inv (:world (cell-step (cells k) it))) true)))
  (intro hl)
  (simp only [cell-step] at hl)
  (simp only [cell-step])
  (exact (inv-cstep (:sealed (cells k)) (:world (cells k)) it (sinv-live-inv cells k hs hl)))
  (simp only [sys-step])
  (exact (sinv-put cells k (cell-step (cells k) it) hs hc)))

;; ---------------------------------------------------------------------------
;; L2/L3: fork of world k into the fresh cell m (a value copy)
;;
;; Guard (question 9, engine-v2 54e3df1): the source cell is born. Host `fork!` throws "fork! of an
;; unactivated instance" while the instance is unborn, and an E4 release keeps it unborn (`born?`
;; requires not released); the `(fork)` effect needs a run inside a slice, and an unborn instance
;; drains no slice (E4: its inherited work waits). So a fork of an unborn cell is refused: no
;; item, the system unchanged (`fork-refused`, `fork-effect-refused`).

(a/defn armed-ids [rs :- (List ResRow)] (List Nat)
  (match rs nil (List.nil Nat)
         (cons r t) (if (Nat.beq (:phase r) rp-armed) (List.cons Nat (:id r) (armed-ids t)) (armed-ids t))))

;; C1 R1: every outstanding resource is inherited (armed ones are dormant; cancelling or fired but
;; unacknowledged ones are discharged at the first turn, `wake-one`)
(a/defn res-ids [rs :- (List ResRow)] (List Nat)
  (match rs nil (List.nil Nat) (cons r t) (List.cons Nat (:id r) (res-ids t))))

;; §8.1/§8.2: a derived world's first state, the layer-1 item `inherit` (spindel.engine `t-inherit`): the own
;; publications start empty (the parent's savepoints are dormant here, §3.1 root 6 stays with the parent) and
;; the pending activation is z (root 5; 0 for a fork); Rule R follows, so what only the parent's roots held is
;; demoted at once. Every invariant follows from inv-step.
(a/defn inherit-world [w :- World, z :- Nat] World (:world (world-step w (Item.inherit z))))
(a/theorem inv-inherit-world [w :- World, z :- Nat] (=> (= (inv w) true) (= (inv (inherit-world w z)) true))
  (intro h) (simp only [inherit-world]) (exact (inv-step w (Item.inherit z) h)))
(a/theorem quiet-world-inv-inherit-world [w :- World, z :- Nat]
  (=> (= (quiet-world-inv w) true) (= (quiet-world-inv (inherit-world w z)) true))
  (intro h) (simp only [inherit-world]) (exact (step-quiet-world-inv w (Item.inherit z) h)))
;; a released world is not derived from (the item is refused): the world stays as it is
(a/theorem inherit-world-released [w :- World, z :- Nat] (=> (= (:released w) true) (= (inherit-world w z) w))
  (intro hr)
  (have ha (= (:accepted (raw w (Item.inherit z))) false))
  (simp [raw then-cancel-losers host-guarded-transition host-item-refused host-item transition t-inherit hr refuse])
  (simp only [inherit-world (step-refuse w (Item.inherit z) ha) refuse]))

;; ---- Fork = snapshot: the cut. A derived world's partition `base` is the allocator at its derivation (every copied
;; id lies below it, the derived world allocates at or above it), set before its first normalization or T28. Its
;; inherited rows (id < base) are held (§3.4, `admitted`, step 1.3's `demote-keep`/`demote-idle`) until T21 sets base
;; to 0 (`revoke-roots`). Setting it only adds admissions: every row's id is below the allocator (I2), so a row held
;; before is held after (`admitted-cut`), and I3 and I11a, the parts that read admissions, follow; no other part reads
;; base. A released world is not derived from (its derivation is the identity, `derive-world-released`).
(a/theorem cut-any-mono [A :- Type, p :- (=> A Bool), q :- (=> A Bool), xs :- (List A)]
  (=> (forall [r :- A] (=> (List.Mem r xs) (= (p r) true) (= (q r) true))) (= (tbl-any p xs) true) (= (tbl-any q xs) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intros hpq ha) (simp [tbl-any] at ha)
  (intros hpq ha)
  (simp only [tbl-any Bool.or_eq_true] at ha)
  (cases ha)
  (case [inl a1] (simp only [tbl-any (hpq h (List.Mem.head t) a1) Bool.true_or]))
  (case [inr a2]
    (simp only [tbl-any (ih (fn [r :- A, m :- (List.Mem r t), pr :- (= (p r) true)] (hpq r (List.Mem.tail h m) pr)) a2) Bool.or_true])))
(a/theorem cut-id-below [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (nat-mem x (all-ids w)) true) (= (Nat.blt x (:next-id w)) true))
  (intros wf m) (exact (rir _ _ (all-nat-mem (id-in-range (:next-id w)) x (all-ids w) (ids-below-of w wf) m))))
(a/theorem cut-held [b :- Nat, n :- Nat, y :- Nat, h :- Nat]
  (=> (= (Nat.blt y n) true) (= (held n y h) true))
  (intro hy) (simp only [held hy Bool.or_true]))
(a/theorem cut-eq-below [w :- World, y :- Nat, i :- Nat]
  (=> (= (well-formed w) true) (= (nat-mem i (all-ids w)) true) (= (Nat.beq i y) true) (= (Nat.blt y (:next-id w)) true))
  (intros wf m e)
  (have ey := (Nat.eq_of_beq_eq_true e))
  (rw [← ey]) (exact (cut-id-below w i wf m)))
(a/theorem adm-comp-cut [w :- World, y :- Nat, r :- CompRow]
  (=> (= (well-formed w) true) (List.Mem r (:comps w)) (= (adm-comp (:base w) y r) true) (= (adm-comp (:next-id w) y r) true))
  (intros wf hm ha)
  (have m2 := (mem-ids-has CompRow comp-id r (:comps w) hm))
  (have m3 (= (nat-mem (comp-id r) (all-ids w)) true)) (simp only [all-ids nat-mem-app m2 Bool.true_or Bool.or_true])
  (simp only [adm-comp Bool.and_eq_true] at ha)
  (have lt := (cut-eq-below w y (comp-id r) wf m3 (And.left ha)))
  (simp only [adm-comp (And.left ha) (And.left (And.right ha)) (cut-held (:base w) (:next-id w) y (:handles r) lt) Bool.and_self]))
(a/theorem adm-source-cut [w :- World, y :- Nat, r :- SourceRow]
  (=> (= (well-formed w) true) (List.Mem r (:sources w)) (= (adm-source (:base w) y r) true) (= (adm-source (:next-id w) y r) true))
  (intros wf hm ha)
  (have m2 := (mem-ids-has SourceRow source-id r (:sources w) hm))
  (have m3 (= (nat-mem (source-id r) (all-ids w)) true)) (simp only [all-ids nat-mem-app m2 Bool.true_or Bool.or_true])
  (simp only [adm-source Bool.and_eq_true] at ha)
  (have lt := (cut-eq-below w y (source-id r) wf m3 (And.left ha)))
  (simp only [adm-source (And.left ha) (cut-held (:base w) (:next-id w) y (:handles r) lt) Bool.and_self]))
(a/theorem adm-task-cut [w :- World, y :- Nat, r :- TaskRow]
  (=> (= (well-formed w) true) (List.Mem r (:tasks w)) (= (adm-task (:base w) y r) true) (= (adm-task (:next-id w) y r) true))
  (intros wf hm ha)
  (have m2 := (mem-ids-has TaskRow task-id r (:tasks w) hm))
  (have m3 (= (nat-mem (task-id r) (all-ids w)) true)) (simp only [all-ids nat-mem-app m2 Bool.true_or Bool.or_true])
  (simp only [adm-task Bool.and_eq_true] at ha)
  (have lt := (cut-eq-below w y (task-id r) wf m3 (And.left ha)))
  (simp only [adm-task (And.left ha) (And.left (And.right ha)) (cut-held (:base w) (:next-id w) y (:handles r) lt) Bool.and_self]))
;; Theorem (fork = snapshot): the cut only adds admissions
(a/theorem admitted-cut [w :- World, y :- Nat]
  (=> (= (well-formed w) true) (= (admitted w y) true) (= (admitted (set-base w (:next-id w)) y) true))
  (intros wf ha)
  (have ac := (fn [q :- (= (tbl-any (adm-comp (:base w) y) (:comps w)) true)]
                (cut-any-mono CompRow _ _ (:comps w) (fn [r :- CompRow, m :- (List.Mem r (:comps w)), p :- (= (adm-comp (:base w) y r) true)] (adm-comp-cut w y r wf m p)) q)))
  (have as := (fn [q :- (= (tbl-any (adm-source (:base w) y) (:sources w)) true)]
                (cut-any-mono SourceRow _ _ (:sources w) (fn [r :- SourceRow, m :- (List.Mem r (:sources w)), p :- (= (adm-source (:base w) y r) true)] (adm-source-cut w y r wf m p)) q)))
  (have at := (fn [q :- (= (tbl-any (adm-task (:base w) y) (:tasks w)) true)]
                (cut-any-mono TaskRow _ _ (:tasks w) (fn [r :- TaskRow, m :- (List.Mem r (:tasks w)), p :- (= (adm-task (:base w) y r) true)] (adm-task-cut w y r wf m p)) q)))
  (simp only [admitted Bool.or_eq_true] at ha)
  (change (= (Bool.or (tbl-any (adm-comp (:next-id w) y) (:comps w))
               (Bool.or (tbl-any (adm-source (:next-id w) y) (:sources w)) (tbl-any (adm-task (:next-id w) y) (:tasks w)))) true))
  (cases ha)
  (case [inl a1] (simp only [(ac a1) Bool.true_or]))
  (case [inr b1]
    (cases b1)
    (case [inl a2] (simp only [(as a2) Bool.true_or Bool.or_true]))
    (case [inr a3] (simp only [(at a3) Bool.or_true]))))
(a/theorem cut-or3 [a :- Bool, b :- Bool, x :- Bool, x2 :- Bool, d :- Bool]
  (=> (=> (= x true) (= x2 true)) (= (Bool.or a (Bool.or b (Bool.or x d))) true) (= (Bool.or a (Bool.or b (Bool.or x2 d))) true))
  (intros hx h)
  (cases x2)
  (case [true] (simp only [Bool.true_or Bool.or_true]))
  (case [false] (cases x) (case [false] (exact h)) (case [true] (have e := (hx (rfl))) (cases e))))
(a/theorem cut-or4 [a :- Bool, b :- Bool, c :- Bool, x :- Bool, x2 :- Bool, d :- Bool]
  (=> (=> (= x true) (= x2 true)) (= (Bool.or a (Bool.or b (Bool.or c (Bool.or x d)))) true)
      (= (Bool.or a (Bool.or b (Bool.or c (Bool.or x2 d)))) true))
  (intros hx h)
  (cases x2)
  (case [true] (simp only [Bool.true_or Bool.or_true]))
  (case [false] (cases x) (case [false] (exact h)) (case [true] (have e := (hx (rfl))) (cases e))))
;; I3 and I11a read the admissions: they only grow
(a/theorem i3-cut [w :- World]
  (=> (= (well-formed w) true) (= (i3 w) true) (= (i3 (set-base w (:next-id w))) true))
  (intros wf h)
  (exact (tbl-all-mono Nat (keep-fn w) (keep-fn (set-base w (:next-id w)))
           (fn [y :- Nat, hk :- (= (keep-fn w y) true)]
             (cut-or3 (reach-mem y (live-list w)) (reach-mem y (cleanup-rows w)) (admitted w y) (admitted (set-base w (:next-id w)) y)
                      (reach-mem y (storage w)) (admitted-cut w y wf) hk))
           (all-ids w) h)))
(a/theorem i11a-cut [w :- World]
  (=> (= (well-formed w) true) (= (inv-i11a w) true) (= (inv-i11a (set-base w (:next-id w))) true))
  (intros wf h)
  (simp only [inv-i11a Bool.and_eq_true] at h)
  (have a2 (= (tbl-all (obl-ok (set-base w (:next-id w)) (:visited (obl-reach w))) (all-ids w)) true))
  (exact (tbl-all-mono Nat (obl-ok w (:visited (obl-reach w))) (obl-ok (set-base w (:next-id w)) (:visited (obl-reach w)))
           (fn [y :- Nat, ho :- (= (obl-ok w (:visited (obl-reach w)) y) true)]
             (cut-or4 (Nat.beq y (root-scope-id)) (Nat.beq y (world-record-id)) (reach-mem y (:visited (obl-reach w)))
                      (admitted w y) (admitted (set-base w (:next-id w)) y) (reach-mem y (storage-with w (:visited (obl-reach w))))
                      (admitted-cut w y wf) ho))
           (all-ids w) (And.right h)))
  (change (= (Bool.and (:converged (obl-reach w)) (tbl-all (obl-ok (set-base w (:next-id w)) (:visited (obl-reach w))) (all-ids w))) true))
  (simp only [(And.left h) a2 Bool.and_self]))
;; the chain: only I11a reads base
(a/theorem chain-to-i11a-cut [w :- World]
  (=> (= (chain-to-i11a w) true) (= (chain-to-i11a (set-base w (:next-id w))) true))
  (intro h)
  (have p := (chain-to-i11a-parts w h))
  (have wf := (root-scope-reserved-well-formed w (And.left (And.right p))))
  (have g := (i11a-cut w wf (And.right (And.right p))))
  (change (= (Bool.and (chain-to-i10-current w) (Bool.and (root-scope-reserved w) (inv-i11a (set-base w (:next-id w))))) true))
  (simp only [(And.left p) (And.left (And.right p)) g Bool.and_self]))
(defmacro ^:private defcut-link [nm prev]
  `(a/theorem ~(symbol (str nm "-cut")) [~'w :- ~'World]
     (~'=> (~'= (~nm ~'w) ~'true) (~'= (~nm (~'set-base ~'w (:next-id ~'w))) ~'true))
     (~'intro ~'h) (~'simp ~'only [~nm ~'Bool.and_eq_true] ~'at ~'h) (~'simp ~'only [~nm ~'Bool.and_eq_true])
     (~'exact (~'And.intro (~(symbol (str prev "-cut")) ~'w (~'And.left ~'h)) (~'And.right ~'h)))))
(defcut-link chain-to-i1-scopes chain-to-i11a)
(defcut-link chain-to-i5-dep-final chain-to-i1-scopes)
(defcut-link chain-to-i1-detached-closed chain-to-i5-dep-final)
(defcut-link chain-to-i1-runs chain-to-i1-detached-closed)
(defcut-link chain-to-i8-closed chain-to-i1-runs)
(defcut-link chain-to-comp-facts chain-to-i8-closed)
(defcut-link chain-to-i14-ordered chain-to-comp-facts)
(defcut-link chain-to-marks-waiting chain-to-i14-ordered)
(defcut-link chain-to-edge-kinds chain-to-marks-waiting)
(defcut-link chain chain-to-edge-kinds)
(a/theorem inv-set-base-cut [w :- World]
  (=> (= (inv w) true) (= (inv (set-base w (:next-id w))) true))
  (intro h)
  (have p := (inv-top-parts w h))
  (have wf := (chain-to-marks-waiting-well-formed w (inv-chain-to-marks-waiting w h)))
  (have c := (chain-cut w (And.left p)))
  (have i := (i3-cut w wf (And.right (And.right (And.right (And.right p))))))
  (change (= (Bool.and (chain (set-base w (:next-id w))) (Bool.and (i5-seen w) (Bool.and (inv-i9 w) (Bool.and (inv-i10-slice w) (i3 (set-base w (:next-id w))))))) true))
  (simp only [c i (And.left (And.right p)) (And.left (And.right (And.right p))) (And.left (And.right (And.right (And.right p)))) Bool.and_self]))
(a/theorem quiet-world-inv-set-base-cut [w :- World]
  (=> (= (:released w) false) (= (quiet-world-inv w) true) (= (quiet-world-inv (set-base w (:next-id w))) true))
  (intros hr h)
  (simp only [quiet-world-inv Bool.and_eq_true] at h)
  (have p := h)
  (have wf := (chain-to-marks-waiting-well-formed w (And.left p)))
  (have c := (chain-to-marks-waiting-cut w (And.left p)))
  (have k := (host-roots-revoked-rest-open (set-base w (:next-id w)) hr (host-roots-revoked-rest-k0 w (And.left (And.right p)))))
  (have i := (i3-cut w wf (And.left (And.right (And.right (And.right p))))))
  (change (= (Bool.and (chain-to-marks-waiting (set-base w (:next-id w))) (Bool.and (host-roots-revoked-rest (set-base w (:next-id w)))
               (Bool.and (cleanup-runs-exist-rest w) (Bool.and (i3 (set-base w (:next-id w)))
                 (Bool.and (open-scopes-have-runs-rest w) (Bool.and (savepoint-owner-alive-rest w) (savepoints-revoked-rest w))))))) true))
  (simp only [c k i (And.left (And.right (And.right p))) (And.left (And.right (And.right (And.right (And.right p)))))
              (And.left (And.right (And.right (And.right (And.right (And.right p))))))
              (And.right (And.right (And.right (And.right (And.right (And.right p)))))) Bool.and_self]))

;; the cut of a derivation: base := the allocator (a released world is not derived from: unchanged)
(a/defn cut-world [w :- World] World (if (:released w) w (set-base w (:next-id w))))
(a/theorem inv-cut-world [w :- World] (=> (= (inv w) true) (= (inv (cut-world w)) true))
  (intro h) (cases hr (:released w))
  (case [false] (simp only [cut-world hr]) (exact (inv-set-base-cut w h)))
  (case [true] (simp only [cut-world hr]) (exact h)))
(a/theorem quiet-world-inv-cut-world [w :- World] (=> (= (quiet-world-inv w) true) (= (quiet-world-inv (cut-world w)) true))
  (intro h) (cases hr (:released w))
  (case [false] (simp only [cut-world hr]) (exact (quiet-world-inv-set-base-cut w hr h)))
  (case [true] (simp only [cut-world hr]) (exact h)))
(a/theorem cut-world-released [w :- World] (=> (= (:released w) true) (= (cut-world w) w))
  (intro hr) (simp only [cut-world hr]))
;; Theorem (fork = snapshot): an unreleased world's derivation cuts at its allocator
(a/theorem cut-world-base [w :- World] (=> (= (:released w) false) (= (:base (cut-world w)) (:next-id w)))
  (intro hr) (simp only [cut-world hr set-base]))

;; §8.1 F6 (Z#77): a derived world that holds runs of fork-local tasks retires them at its first entry (T28) and
;; only then collects what only the parent's roots held (`retire-cell`: `[:retire-local]`, then `inherit`); its
;; world at creation is the base with the cut set (`cut-world`). Any other derived world starts with `inherit` at once,
;; after the cut. `inherit` zeroes the inherited rows' handle counts (spindel.engine `inherit-zero`).
(a/defn derive-world [w :- World, z :- Nat] World (if (has-local w) (cut-world w) (inherit-world (cut-world w) z)))
(a/theorem inv-derive-world [w :- World, z :- Nat] (=> (= (inv w) true) (= (inv (derive-world w z)) true))
  (intro h) (cases hl (has-local w))
  (case [true] (simp only [derive-world hl]) (exact (inv-cut-world w h)))
  (case [false] (simp only [derive-world hl]) (exact (inv-inherit-world _ z (inv-cut-world w h)))))
(a/theorem quiet-world-inv-derive-world [w :- World, z :- Nat]
  (=> (= (quiet-world-inv w) true) (= (quiet-world-inv (derive-world w z)) true))
  (intro h) (cases hl (has-local w))
  (case [true] (simp only [derive-world hl]) (exact (quiet-world-inv-cut-world w h)))
  (case [false] (simp only [derive-world hl]) (exact (quiet-world-inv-inherit-world _ z (quiet-world-inv-cut-world w h)))))
(a/theorem derive-world-released [w :- World, z :- Nat] (=> (= (:released w) true) (= (derive-world w z) w))
  (intro hr) (cases hl (has-local w))
  (case [true] (simp only [derive-world hl (cut-world-released w hr)]))
  (case [false] (simp only [derive-world hl (cut-world-released w hr) (inherit-world-released w z hr)])))

(a/defn fork-cell [c :- Cell, k :- Nat, owner-world :- Nat, mergeable :- Bool] Cell
  (Cell.mk (derive-world (:world c) 0) true k owner-world (nat-app (res-ids (:res (:world c))) (:dormant c)) false 0 (List.nil Nat) false (List.nil Join) (marker-ids (:world c)) false (has-local (:world c)) (derive-world (:world c) 0) mergeable true))

(a/defn sys-fork [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner-world :- Nat, mergeable :- Bool] (=> Nat Cell)
  (if (:unborn (cells k)) cells (fupd cells m (fork-cell (cells k) k owner-world mergeable))))

;; a fork of an unborn cell (E4-released or not) is refused
(a/theorem fork-refused [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner :- Nat, mergeable :- Bool]
  (=> (= (:unborn (cells k)) true) (= (sys-fork cells k m owner mergeable) cells))
  (intro hu) (simp only [sys-fork hu]))

(a/theorem fork-frame [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner :- Nat, mergeable :- Bool, j :- Nat]
  (=> (Not (= j m)) (= (sys-fork cells k m owner mergeable j) (cells j)))
  (intro hne)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork hu]))
  (case [false] (simp only [sys-fork hu fupd (nbeq-ne j m hne)])))

(a/theorem fork-copy [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner :- Nat, mergeable :- Bool]
  (=> (= (:unborn (cells k)) false) (= (:world (sys-fork cells k m owner mergeable m)) (derive-world (:world (cells k)) 0)))
  (intro hu)
  (simp only [sys-fork hu fupd-same fork-cell]))

(a/theorem fork-records-merge-basis [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner :- Nat]
  (=> (= (:unborn (cells k)) false)
      (And (= (:mergeable (sys-fork cells k m owner true m)) true)
        (And (= (:parent (sys-fork cells k m owner true m)) k)
             (= (:rworld (sys-fork cells k m owner true m)) (derive-world (:world (cells k)) 0)))))
  (intro h)
  (simp only [sys-fork h fupd-same fork-cell])
  (exact (And.intro True.intro (And.intro True.intro True.intro))))

(a/theorem sinv-fork [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner :- Nat, mergeable :- Bool]
  (=> (sinv cells) (= (:live (cells k)) true) (sinv (sys-fork cells k m owner mergeable)))
  (intros hs hlk)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork hu]) (exact hs))
  (case [false]
    (have hc (=> (= (:live (fork-cell (cells k) k owner mergeable)) true) (= (inv (:world (fork-cell (cells k) k owner mergeable))) true)))
    (intro hl)
    (simp only [fork-cell])
    (exact (inv-derive-world _ 0 (sinv-live-inv cells k hs hlk)))
    (simp only [sys-fork hu])
    (exact (sinv-put cells m (fork-cell (cells k) k owner mergeable) hs hc))))

;; ---------------------------------------------------------------------------
;; L4: the fix-up of a fork's inherited resources, as layer-1 items

(a/defn fire-ack [w :- World, z :- Nat, tag :- Nat, v :- Nat] World
  (:world (world-step (:world (world-step w (Item.resource-fire z tag v))) (Item.resource-ack z))))

(a/theorem chain-to-marks-waiting-fire-ack [w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (chain-to-marks-waiting w) true) (= (chain-to-marks-waiting (fire-ack w z tag v)) true))
  (intro h)
  (simp only [fire-ack])
  (exact (step-chain-to-marks-waiting _ (Item.resource-ack z) (step-chain-to-marks-waiting w (Item.resource-fire z tag v) h))))
(a/theorem inv-fire-ack [w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (inv w) true) (= (inv (fire-ack w z tag v)) true))
  (intro h)
  (simp only [fire-ack])
  (exact (inv-step _ (Item.resource-ack z) (inv-step w (Item.resource-fire z tag v) h))))

;; C1 R1: an inherited timer stays armed (it is rescheduled); any other inherited resource is settled
;; at the first turn: armed, it fails with ::forked and is acknowledged; cancelling or fired but
;; unacknowledged, it has no counterpart here and is acknowledged (its fire is refused: not armed)
(a/defn timer-kept [r :- ResRow] Bool (Bool.and (Nat.beq (:kind r) rk-timer) (Nat.beq (:phase r) rp-armed)))
(a/defn wake-one [w :- World, z :- Nat] World
  (match (resource-find w z)
    none w
    (some r) (if (timer-kept r) w (fire-ack w z res-err err-forked))))

(a/defn wake-all [w :- World, zs :- (List Nat)] World
  (match zs nil w (cons z t) (wake-all (wake-one w z) t)))

(a/theorem chain-to-marks-waiting-wake-one [w :- World, z :- Nat]
  (=> (= (chain-to-marks-waiting w) true) (= (chain-to-marks-waiting (wake-one w z)) true))
  (intro h)
  (cases hf (resource-find w z))
  (case [none] (simp only [wake-one hf]) (exact h))
  (case [some r]
    (cases hk (timer-kept r))
    (case [true] (simp only [wake-one hf hk]) (exact h))
    (case [false]
      (simp only [wake-one hf hk])
      (exact (chain-to-marks-waiting-fire-ack w z res-err err-forked h)))))
(a/theorem inv-wake-one [w :- World, z :- Nat]
  (=> (= (inv w) true) (= (inv (wake-one w z)) true))
  (intro h)
  (cases hf (resource-find w z))
  (case [none] (simp only [wake-one hf]) (exact h))
  (case [some r]
    (cases hk (timer-kept r))
    (case [true] (simp only [wake-one hf hk]) (exact h))
    (case [false]
      (simp only [wake-one hf hk])
      (exact (inv-fire-ack w z res-err err-forked h)))))

(a/theorem chain-to-marks-waiting-wake-all [zs :- (List Nat)]
  (forall [w :- World] (=> (= (chain-to-marks-waiting w) true) (= (chain-to-marks-waiting (wake-all w zs)) true)))
  (induction zs)
  (case [nil] (intros w h) (simp only [wake-all]) (exact h))
  (case [cons z t ih] (intros w h) (simp only [wake-all]) (exact (ih (wake-one w z) (chain-to-marks-waiting-wake-one w z h)))))
(a/theorem inv-wake-all [zs :- (List Nat)]
  (forall [w :- World] (=> (= (inv w) true) (= (inv (wake-all w zs)) true)))
  (induction zs)
  (case [nil] (intros w h) (simp only [wake-all]) (exact h))
  (case [cons z t ih] (intros w h) (simp only [wake-all]) (exact (ih (wake-one w z) (inv-wake-one w z h)))))

(a/defn wake-cell [c :- Cell] Cell
  (Cell.mk (wake-all (:world c) (:dormant c)) (:live c) (:parent c) (:owner c) (List.nil Nat)
           (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))

;; an unborn instance is not woken: its inherited work waits for `activate` (S3)
(a/defn sys-wake [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell)
  (if (:unborn (cells k)) cells (fupd cells k (wake-cell (cells k)))))

(a/theorem sinv-wake [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (sinv (sys-wake cells k)))
  (intro hs)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-wake hu]) (exact hs))
  (case [false]
    (have hc (=> (= (:live (wake-cell (cells k))) true) (= (inv (:world (wake-cell (cells k)))) true)))
    (intro hl)
    (simp only [wake-cell] at hl)
    (simp only [wake-cell])
    (exact (inv-wake-all (:dormant (cells k)) (:world (cells k)) (sinv-live-inv cells k hs hl)))
    (simp only [sys-wake hu])
    (exact (sinv-put cells k (wake-cell (cells k)) hs hc))))

;; an id taken by a sibling world of the family (spindel.skip, oracle `skip-to`): the cell's world skips
;; it. While a fork-local retirement is pending the creation snapshot moves with it, so `rinv` (no item
;; reached the world) still holds; nothing else of the cell changes.
(a/defn skip-cell [c :- Cell] Cell
  (Cell.mk (bump (:world c)) (:live c) (:parent c) (:owner c) (:dormant c)
           (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c)
           (if (:rpend c) (bump (:rworld c)) (:rworld c)) (:mergeable c) (:used c)))
(a/defn sys-skip [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell) (fupd cells k (skip-cell (cells k))))
(a/theorem sinv-skip [cells :- (=> Nat Cell), k :- Nat] (=> (sinv cells) (sinv (sys-skip cells k)))
  (intro hs)
  (have hc (=> (= (:live (skip-cell (cells k))) true) (= (inv (:world (skip-cell (cells k)))) true)))
  (intro hl) (simp only [skip-cell] at hl) (simp only [skip-cell])
  (exact (inv-bump (:world (cells k)) (sinv-live-inv cells k hs hl)))
  (simp only [sys-skip])
  (exact (sinv-put cells k (skip-cell (cells k)) hs hc)))

;; ---------------------------------------------------------------------------
;; C1 world completion (T21, Z#67; engine `accept-child!`, `maybe-complete!`, E4). Internal: the
;; engine logs no item for it (its host-observation sidecars show it, oracle `check-observations`).

;; R2: owner k accepts child m (own-child! at the fork effect, host fork!, activate!): one obligation
;; until m completes or is collected; a complete owner takes none
(a/defn accept-cell [c :- Cell, m :- Nat] Cell
  (Cell.mk (:world c) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c)
           (List.cons Nat m (:kids c)) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-accept [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (=> Nat Cell)
  (if (:complete (cells k)) cells (fupd cells k (accept-cell (cells k) m))))

;; W1: complete once released with no unretired run and every accepted child complete or collected
;; (a dropped cell); an unborn instance released before its activation at once (nothing in it runs).
;; C1c stage B (questions 15, 16): and no fork marker, i.e. W-OWNED-N all zero and W-NORMALIZE empty
(a/defn kid-done [cells :- (=> Nat Cell), m :- Nat] Bool (Bool.or (Bool.not (:live (cells m))) (:complete (cells m))))
(a/defn complete-ready [cells :- (=> Nat Cell), k :- Nat] Bool
  (Bool.and (:released (:world (cells k)))
            (Bool.or (:unborn (cells k))
                     (Bool.and (Nat.beq (world-runs (:world (cells k))) 0)
                               (Bool.and (tbl-all (kid-done cells) (:kids (cells k))) (no-markers (:world (cells k))))))))
(a/defn complete-cell [c :- Cell] Cell
  (Cell.mk (:world c) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (:kids c) true
           (joins-map hj-done (:joins c)) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-complete [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell)
  (if (complete-ready cells k) (fupd cells k (complete-cell (cells k))) cells))

;; E4: an unborn instance released before its activation only sets the flag (engine.clj
;; `release-unborn`); `sys-complete` then completes it. Its invariant: `sinv-release-unborn`.
(a/defn release-unborn-cell [c :- Cell] Cell
  (Cell.mk (release-unborn (:world c)) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c)
           (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-release-unborn [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell)
  (if (Bool.and (:unborn (cells k)) (Bool.not (:released (:world (cells k)))))
      (fupd cells k (release-unborn-cell (cells k))) cells))

;; ---------------------------------------------------------------------------
;; C1c stage A (spec Z#70): host joins. `on-joined(K, cb)` / `await-joined` in world k: no row, edge,
;; handle, id or item (not a layer-1 transition), admitted after release (no released guard), never
;; inherited. Delivered once the target task is complete (spindel.ledger `task-complete`), or once the
;; world is (abandonment: an unborn instance's copied tasks never run, so they never complete).
;;   sys-join      admission takes a task handle supplied by the host. Its cell and allocated id are checked.
;;                 The handle can outlive the row, and is recorded with
;;                 the next join id, delivered at once when the target or the cell is complete, else pending.
;;   sys-deliver   delivers every pending join whose target is complete (the engine runs it inside the
;;                 commit that completes the target, `task-complete!`).
;;   sys-withdraw  the withdraw fn `on-joined` returns (question 12): a pending join becomes withdrawn, delivery
;;                 skips it; a delivered one stays delivered.
;;   complete-cell delivers every pending join with the world's completion (`complete-world!`).
;; All of them are system operations, not Items.
;; admission: the join's id is the number admitted so far; delivered at once when the target or the cell is complete
(a/defn join-new [c :- Cell, t :- Nat] Join
  (Join.mk (List.length (:joins c)) t
           (if (Bool.or (:complete c) (task-complete (:world c) t)) js-delivered js-pending)))
(a/defn join-cell [c :- Cell, t :- Nat] Cell
  (Cell.mk (:world c) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (:kids c)
           (:complete c) (List.cons Join (join-new c t) (:joins c)) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))
;; The input represents the engine's typed host capability. The model does not allocate host handles.
(a/structure TaskHandle [] (cell Nat) (task Nat))
(a/defn join-ok [c :- Cell, k :- Nat, h :- TaskHandle] Bool
  (Bool.and (:live c)
    (Bool.and (Nat.blt root-scope-id (:task h))
      (Bool.and (Nat.blt (:task h) (:next-id (:world c))) (Nat.beq k (:cell h))))))
(a/defn sys-join [cells :- (=> Nat Cell), k :- Nat, h :- TaskHandle] (=> Nat Cell)
  (if (join-ok (cells k) k h) (fupd cells k (join-cell (cells k) (:task h))) cells))

(a/theorem join-world-record-refused [cells :- (=> Nat Cell), k :- Nat, hk :- Nat]
  (= (sys-join cells k (TaskHandle.mk hk 1)) cells)
  (have h (= (Nat.blt root-scope-id 1) false)) (rfl)
  (simp only [sys-join join-ok h Bool.false_and Bool.and_false]))
;; delivery: every pending join on a complete target (every pending join, once the cell is complete)
(a/defn hj-due [w :- World, j :- Join] Join (if (task-complete w (:target j)) (hj-done j) j))
(a/defn deliver-cell [c :- Cell] Cell
  (Cell.mk (:world c) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (:kids c)
           (:complete c) (if (:complete c) (joins-map hj-done (:joins c)) (joins-map (hj-due (:world c)) (:joins c))) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-deliver [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell)
  (fupd cells k (deliver-cell (cells k))))
;; withdrawal (question 12): the withdraw fn `on-joined` returns, a host-side mark on join j (no gate, no item);
;; it acts on a pending join only (a delivered join stays delivered)
(a/defn withdraw-cell [c :- Cell, j :- Nat] Cell
  (Cell.mk (:world c) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (:kids c)
           (:complete c) (tbl-upd join-id j hj-drop (:joins c)) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-withdraw [cells :- (=> Nat Cell), k :- Nat, j :- Nat] (=> Nat Cell)
  (fupd cells k (withdraw-cell (cells k) j)))

(a/theorem sinv-accept [cells :- (=> Nat Cell), k :- Nat, m :- Nat]
  (=> (sinv cells) (sinv (sys-accept cells k m)))
  (intro hs)
  (cases hc (:complete (cells k)))
  (case [true] (simp only [sys-accept hc]) (exact hs))
  (case [false]
    (have h1 (=> (= (:live (accept-cell (cells k) m)) true) (= (inv (:world (accept-cell (cells k) m))) true)))
    (intro hl) (simp only [accept-cell] at hl) (simp only [accept-cell]) (exact (sinv-live-inv cells k hs hl))
    (simp only [sys-accept hc])
    (exact (sinv-put cells k (accept-cell (cells k) m) hs h1))))

(a/theorem sinv-complete [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (sinv (sys-complete cells k)))
  (intro hs)
  (cases hc (complete-ready cells k))
  (case [false] (simp only [sys-complete hc]) (exact hs))
  (case [true]
    (have h1 (=> (= (:live (complete-cell (cells k))) true) (= (inv (:world (complete-cell (cells k)))) true)))
    (intro hl) (simp only [complete-cell] at hl) (simp only [complete-cell]) (exact (sinv-live-inv cells k hs hl))
    (simp only [sys-complete hc])
    (exact (sinv-put cells k (complete-cell (cells k)) hs h1))))

;; a complete cell stays complete through its own steps and every system operation that keeps its
;; flag (the latch); completion soundness (complete -> released, no run, no open accepted child) and
;; its stability under the layer-1 steps of a released, quiet world are Stage B obligations
(a/theorem complete-latch [cells :- (=> Nat Cell), k :- Nat]
  (=> (= (:complete (cells k)) true) (= (:complete (sys-complete cells k k)) true))
  (intro h)
  (cases hc (complete-ready cells k))
  (case [false] (simp only [sys-complete hc]) (exact h))
  (case [true] (simp only [sys-complete hc fupd-same complete-cell])))

;; ---------------------------------------------------------------------------
;; C1c stage B (Z#71, spindel.owned): owned forks. `norm` is the cell's inherited markers (W-NORMALIZE): a
;; fork, fork effect or instance starts with every marker its copied world holds; `[:normalize]` drains them.
;;   sys-own         own-child!'s count at the `(fork)` effect of cell k for the child cell m, owned by the forking
;;                   run's current scope s (`cur-scope`): a marker in k's world, in the counting branch only. With
;;                   sys-fork-effect (taken before it: the child does not inherit its own marker) and sys-accept.
;;   sys-owned-done  `[:owned-done s child]` in the owner k: the marker `child` goes, then maybe-complete!.
;;   sys-drain       `[:normalize]` in a born cell k (first turn or activation): its inherited markers go, then
;;                   maybe-complete!. An unborn cell does not drain (an E4-released one completes abandoned).
;; System operations; the engine logs the last two as items of the cell's world.
(a/defn world-cell [c :- Cell, w :- World] Cell
  (Cell.mk w (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c)
           (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-own [cells :- (=> Nat Cell), k :- Nat, s :- Nat, m :- Nat] (=> Nat Cell)
  (fupd cells k (world-cell (cells k) (own-world (:world (cells k)) s m))))
(a/defn sys-owned-done [cells :- (=> Nat Cell), k :- Nat, s :- Nat, c :- Nat] (=> Nat Cell)
  (sys-complete (fupd cells k (world-cell (cells k) (owned-done-world (:world (cells k)) s c))) k))
(a/defn drain-cell [c :- Cell] Cell
  (Cell.mk (drain-world (:world c) (:norm c)) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c)
           (:kids c) (:complete c) (:joins c) (List.nil Nat) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-drain [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell)
  (if (:unborn (cells k)) cells (sys-complete (fupd cells k (drain-cell (cells k))) k)))

;; ---------------------------------------------------------------------------
;; L10/L11: a world leaves the system

(a/defn drop-cell [c :- Cell] Cell
  (Cell.mk (:world c) false (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))

(a/defn sys-drop [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell)
  (fupd cells k (drop-cell (cells k))))

(a/theorem sinv-drop [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (sinv (sys-drop cells k)))
  (intro hs)
  (have hc (=> (= (:live (drop-cell (cells k))) true) (= (inv (:world (drop-cell (cells k)))) true)))
  (intro hl)
  (simp only [drop-cell] at hl)
  (simp at hl)
  (simp only [sys-drop])
  (exact (sinv-put cells k (drop-cell (cells k)) hs hc)))

;; ---------------------------------------------------------------------------
;; L3: the `(fork)` effect of the run with stamp `st`. The parent's world is unchanged (its run
;; keeps the slice and continues with [:parent child]). In the child the run's copy is parked at
;; the effect and resumed with `v` = [:child nil]: a resource it arms, fired and acknowledged at
;; once, so the run is active outside its slice and the child's first item for it is `schedule`.
;; The fork resource is not dormant; the parent's armed resources are.

(a/defn fork-effect-world [w :- World, st :- Nat, kont :- Nat, v :- Nat] World
  (fire-ack (:world (world-step w (Item.arm st rk-offload kont (:next-id w)))) (:next-id w) res-ok v))

(a/theorem chain-to-marks-waiting-fork-effect-world [w :- World, st :- Nat, kont :- Nat, v :- Nat]
  (=> (= (chain-to-marks-waiting w) true) (= (chain-to-marks-waiting (fork-effect-world w st kont v)) true))
  (intro h)
  (simp only [fork-effect-world])
  (exact (chain-to-marks-waiting-fire-ack _ (:next-id w) res-ok v (step-chain-to-marks-waiting w (Item.arm st rk-offload kont (:next-id w)) h))))
(a/theorem inv-fork-effect-world [w :- World, st :- Nat, kont :- Nat, v :- Nat]
  (=> (= (inv w) true) (= (inv (fork-effect-world w st kont v)) true))
  (intro h)
  (simp only [fork-effect-world])
  (exact (inv-fire-ack _ (:next-id w) res-ok v (inv-step w (Item.arm st rk-offload kont (:next-id w)) h))))

;; the child's world: the fork effect's items, then the derived world's state (`derive-world`)
(a/defn fork-effect-child [w :- World, st :- Nat, kont :- Nat, v :- Nat] World (derive-world (fork-effect-world w st kont v) 0))
;; the child's cell: parent and owner are both the forking cell `k` (the engine's `(fork)` effect calls
;; `own-child!` in the forking world; the marker's owner scope is `sys-own`'s argument)
(a/defn fork-effect-cell [c :- Cell, k :- Nat, st :- Nat, kont :- Nat, v :- Nat] Cell
  (Cell.mk (fork-effect-child (:world c) st kont v) true k k
           (nat-app (res-ids (:res (:world c))) (:dormant c)) false 0 (List.nil Nat) false (List.nil Join) (marker-ids (:world c)) false (has-local (fork-effect-world (:world c) st kont v)) (fork-effect-child (:world c) st kont v) false true))

(a/defn sys-fork-effect [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> Nat Cell)
  (if (:unborn (cells k)) cells (fupd cells m (fork-effect-cell (cells k) k st kont v))))

;; the fork effect in an unborn cell (E4-released or not) is refused
(a/theorem fork-effect-refused [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (= (:unborn (cells k)) true) (= (sys-fork-effect cells k m st kont v) cells))
  (intro hu) (simp only [sys-fork-effect hu]))

(a/theorem fork-effect-frame [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat,
                              j :- Nat]
  (=> (Not (= j m)) (= (sys-fork-effect cells k m st kont v j) (cells j)))
  (intro hne)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork-effect hu]))
  (case [false] (simp only [sys-fork-effect hu fupd (nbeq-ne j m hne)])))

(a/theorem sinv-fork-effect [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (sinv cells) (= (:live (cells k)) true) (sinv (sys-fork-effect cells k m st kont v)))
  (intros hs hlk)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork-effect hu]) (exact hs))
  (case [false]
    (have hc (=> (= (:live (fork-effect-cell (cells k) k st kont v)) true)
                 (= (inv (:world (fork-effect-cell (cells k) k st kont v))) true)))
    (intro hl)
    (simp only [fork-effect-cell fork-effect-child])
    (exact (inv-derive-world _ 0 (inv-fork-effect-world (:world (cells k)) st kont v (sinv-live-inv cells k hs hlk))))
    (simp only [sys-fork-effect hu])
    (exact (sinv-put cells m (fork-effect-cell (cells k) k st kont v) hs hc))))

;; ---------------------------------------------------------------------------
;; L5 (S1): publish. The run with stamp `st` in world k arms a savepoint resource `fresh`;
;; the publication p records it with the world at this commit as its basis.

(a/defn publish-item [st :- Nat, kont :- Nat, fresh :- Nat] Item (Item.arm st rk-savepoint kont fresh))

(a/defn sys-publish [cells :- (=> Nat Cell), k :- Nat, st :- Nat, kont :- Nat, fresh :- Nat] (=> Nat Cell)
  (sys-step cells k (publish-item st kont fresh)))

;; the publication is recorded only if the arm is accepted (a refused operation changes nothing: no live
;; publication without an armed savepoint, and no instance of a world that could never activate it)
(a/defn pubs-publish [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), k :- Nat, p :- Nat, st :- Nat, kont :- Nat,
                      fresh :- Nat] (=> Nat Pub)
  (let [o (world-step (:world (cells k)) (publish-item st kont fresh))]
    (if (:accepted o) (fupd pubs p (Pub.mk k fresh st (:world o) true true)) pubs)))

(a/theorem pinv-publish [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), k :- Nat, p :- Nat, st :- Nat, kont :- Nat,
                         fresh :- Nat]
  (=> (sinv cells) (= (:live (cells k)) true) (pinv pubs) (pinv (pubs-publish cells pubs k p st kont fresh)))
  (intros hs hlk hp)
  (cases ha (:accepted (world-step (:world (cells k)) (publish-item st kont fresh))))
  (case [false] (simp only [pubs-publish ha]) (exact hp))
  (case [true]
    (simp only [pinv] at hp)
    (simp only [pinv])
    (intros q hl)
    (cases hqp (Nat.beq q p))
    (case [false]
      (simp only [pubs-publish ha fupd hqp] at hl)
      (simp only [pubs-publish ha fupd hqp])
      (exact (hp q hl)))
    (case [true]
      (have e (= q p)) (exact (Nat.eq_of_beq_eq_true hqp))
      (rw [e])
      (simp only [pubs-publish ha fupd-same])
      (exact (inv-step (:world (cells k)) (publish-item st kont fresh) (sinv-live-inv cells k hs hlk))))))

;; ---------------------------------------------------------------------------
;; L6 (S2): resume in place: the savepoint fires with `ok v` in the publishing world and is acknowledged.
;; Only a pending publication resumes: its savepoint is still armed in its world (`pub-pending`, the engine's
;; `:pending` state, which any T14 of the parked run ends: an abandon, a closed scope, T21's wind-down; and
;; resume itself). Of any other publication, resume (like abandon, S7) changes nothing (the engine's nil no-op
;; after spindel#405).
(a/defn pub-pending [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat] Bool
  (opt-test res-held (resource-find (:world (cells (:cell (pubs p)))) (:res (pubs p)))))

(a/defn resume-cell [c :- Cell, z :- Nat, v :- Nat] Cell
  (Cell.mk (fire-ack (:world c) z res-ok v) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c)
           (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))

(a/defn sys-resume [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, v :- Nat] (=> Nat Cell)
  (if (pub-pending cells pubs p) (fupd cells (:cell (pubs p)) (resume-cell (cells (:cell (pubs p))) (:res (pubs p)) v)) cells))

(a/theorem sinv-resume [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, v :- Nat]
  (=> (sinv cells) (sinv (sys-resume cells pubs p v)))
  (intro hs)
  (have hc (=> (= (:live (resume-cell (cells (:cell (pubs p))) (:res (pubs p)) v)) true)
               (= (inv (:world (resume-cell (cells (:cell (pubs p))) (:res (pubs p)) v))) true)))
  (intro hl)
  (simp only [resume-cell] at hl)
  (simp only [resume-cell])
  (exact (inv-fire-ack (:world (cells (:cell (pubs p)))) (:res (pubs p)) res-ok v (sinv-live-inv cells (:cell (pubs p)) hs hl)))
  (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-resume hpp]) (exact hs))
  (case [true] (simp only [sys-resume hpp]) (exact (sinv-put cells (:cell (pubs p)) (resume-cell (cells (:cell (pubs p))) (:res (pubs p)) v) hs hc))))

;; ---------------------------------------------------------------------------
;; L7 (S3): instantiate. A new unborn cell m from the publication's basis; its pending
;; activation is the savepoint's resource.

;; the instance's world: the basis, derived (`derive-world`), its pending activation the savepoint's resource (root 5)
(a/defn inst-world [b :- Pub] World (derive-world (:basis b) (:res b)))
(a/defn inst-cell [b :- Pub, owner-world :- Nat] Cell
  (Cell.mk (inst-world b) true (:cell b) owner-world (res-ids (:res (:basis b))) true (:res b) (List.nil Nat) false (List.nil Join) (marker-ids (:basis b)) false (has-local (:basis b)) (inst-world b) false true))

(a/defn sys-instantiate [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner-world :- Nat] (=> Nat Cell)
  (fupd cells m (inst-cell (pubs p) owner-world)))

(a/theorem instantiate-frame [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat, j :- Nat]
  (=> (Not (= j m)) (= (sys-instantiate cells pubs p m owner j) (cells j)))
  (intro hne)
  (simp only [sys-instantiate fupd (nbeq-ne j m hne)]))

(a/theorem instantiate-copy [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (= (:world (sys-instantiate cells pubs p m owner m)) (inst-world (pubs p)))
  (simp only [sys-instantiate fupd-same inst-cell]))

;; two instances of one publication, made in any two systems, start from the same world
(a/theorem instantiate-indep [cells :- (=> Nat Cell), cells2 :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat,
                              m :- Nat, m2 :- Nat, owner :- Nat, owner2 :- Nat]
  (= (:world (sys-instantiate cells pubs p m owner m)) (:world (sys-instantiate cells2 pubs p m2 owner2 m2)))
  (simp only [instantiate-copy]))

(a/theorem sinv-instantiate [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (sinv cells) (pinv pubs) (= (:live (pubs p)) true) (sinv (sys-instantiate cells pubs p m owner)))
  (intros hs hp hlp)
  (simp only [pinv] at hp)
  (have hc (=> (= (:live (inst-cell (pubs p) owner)) true) (= (inv (:world (inst-cell (pubs p) owner))) true)))
  (intro hl)
  (simp only [inst-cell inst-world])
  (exact (inv-derive-world _ _ (hp p hlp)))
  (simp only [sys-instantiate])
  (exact (sinv-put cells m (inst-cell (pubs p) owner) hs hc)))

;; ---------------------------------------------------------------------------
;; L8 (S4): activate. The pending savepoint fires with `ok v`; the other inherited resources are settled.

(a/defn act-ok [c :- Cell] Bool
  (Bool.and (:unborn c) (Bool.and (Bool.not (Nat.beq (:pending c) 0)) (Bool.not (:released (:world c))))))

;; the pending activation ends with its fire (the engine clears W-PENDING-ACT as it fires): `inherit 0` after
;; fire-ack, while the savepoint no longer retains its run either way; an unborn instance runs nothing, so it
;; has published nothing of its own (the own publications are empty since `inst-world`, or since its retirement's
;; `inherit` when it held fork-local runs: activation waits for `rpend` to clear)
(a/defn act-world [c :- Cell, v :- Nat] World (wake-all (inherit-world (fire-ack (:world c) (:pending c) res-ok v) 0) (:dormant c)))
(a/defn act-cell [c :- Cell, v :- Nat] Cell
  (Cell.mk (act-world c v) (:live c) (:parent c) (:owner c)
           (List.nil Nat) false 0 (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))

(a/defn sys-activate [cells :- (=> Nat Cell), m :- Nat, v :- Nat] (=> Nat Cell)
  (if (act-ok (cells m)) (fupd cells m (act-cell (cells m) v)) cells))

(a/theorem sinv-activate [cells :- (=> Nat Cell), m :- Nat, v :- Nat]
  (=> (sinv cells) (sinv (sys-activate cells m v)))
  (intro hs)
  (cases hg (act-ok (cells m)))
  (case [false] (simp only [sys-activate hg]) (exact hs))
  (case [true]
    (have hc (=> (= (:live (act-cell (cells m) v)) true) (= (inv (:world (act-cell (cells m) v))) true)))
    (intro hl)
    (simp only [act-cell] at hl)
    (simp only [act-cell act-world])
    (exact (inv-wake-all (:dormant (cells m)) _ (inv-inherit-world _ 0
              (inv-fire-ack (:world (cells m)) (:pending (cells m)) res-ok v (sinv-live-inv cells m hs hl)))))
    (simp only [sys-activate hg])
    (exact (sinv-put cells m (act-cell (cells m) v) hs hc))))

;; an activated instance is born, and cannot be activated again
(a/theorem activate-born [cells :- (=> Nat Cell), m :- Nat, v :- Nat]
  (= (act-ok (sys-activate cells m v m)) false)
  (cases hg (act-ok (cells m)))
  (case [false] (simp only [sys-activate hg]))
  (case [true] (simp only [sys-activate hg fupd-same]) (try (rfl))))

(a/theorem activate-once [cells :- (=> Nat Cell), m :- Nat, v :- Nat, v2 :- Nat]
  (= (sys-activate (sys-activate cells m v) m v2) (sys-activate cells m v))
  (have hb := (activate-born cells m v))
  (change (= (if (act-ok (sys-activate cells m v m))
                 (fupd (sys-activate cells m v) m (act-cell (sys-activate cells m v m) v2))
                 (sys-activate cells m v))
              (sys-activate cells m v)))
  (rw [hb])
  (try (rfl)))

;; ---------------------------------------------------------------------------
;; L9 (S7): abandon. The publishing run of a pending publication is cancelled (T14): the publication ends
;; (`:abandoned`) and keeps its basis, which still instantiates (S3; S8 of an ended publication is S3).
;; Of a publication that is not pending, abandon changes nothing. S9 dispose: a pending one is abandoned first,
;; then the basis goes (`pubs-dispose`: no longer live, so it instantiates no more).

(a/defn sys-abandon [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat] (=> Nat Cell)
  (if (pub-pending cells pubs p) (sys-step cells (:cell (pubs p)) (Item.cancel (:run (pubs p)))) cells))

(a/defn pubs-dispose [pubs :- (=> Nat Pub), p :- Nat] (=> Nat Pub)
  (fupd pubs p (Pub.mk (:cell (pubs p)) (:res (pubs p)) (:run (pubs p)) (:basis (pubs p)) false (:used (pubs p)))))

(a/theorem sinv-abandon [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat]
  (=> (sinv cells) (sinv (sys-abandon cells pubs p)))
  (intro hs)
  (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-abandon hpp]) (exact hs))
  (case [true] (simp only [sys-abandon hpp]) (exact (sinv-step cells _ _ hs))))

(a/theorem pinv-dispose [pubs :- (=> Nat Pub), p :- Nat]
  (=> (pinv pubs) (pinv (pubs-dispose pubs p)))
  (intro hp)
  (simp only [pinv] at hp)
  (simp only [pinv])
  (intros q hl)
  (cases hqp (Nat.beq q p))
  (case [false]
    (simp only [pubs-dispose fupd hqp] at hl)
    (simp only [pubs-dispose fupd hqp])
    (exact (hp q hl)))
  (case [true]
    (have e (= q p)) (exact (Nat.eq_of_beq_eq_true hqp))
    (rw [e] at hl)
    (simp only [pubs-dispose fupd-same] at hl)
    (simp at hl)))

;; ---------------------------------------------------------------------------
;; L12: merge of child world c into parent world p, relative to the child's fork-time basis b.
;; The diff is the inherited sources whose version changed in the child; each is a host write (T2)
;; in the parent. The merge is refused, with no change, unless the child is settled (§9), the parent
;; has not written any of those sources since the fork, and every write is accepted.

(a/defn version-of [w :- World, x :- Nat] Nat
  (match (source-find w x) none 0 (some s) (:version s)))

(a/defn state-of [w :- World, x :- Nat] Nat
  (match (source-find w x) none 0 (some s) (:state s)))

(a/defn diff-ids [c :- World, b :- World, xs :- (List Nat)] (List Nat)
  (match xs nil (List.nil Nat)
         (cons x t) (if (Nat.beq (version-of c x) (version-of b x)) (diff-ids c b t)
                        (List.cons Nat x (diff-ids c b t)))))

;; C0 (spec §4.3 Links and forks): links are not part of a mergeable fork's basis (each world
;; realizes its own elements); a stream the fork appended to is (its version changed: the write is
;; refused, so the merge is: stream merge is C2)
(a/defn not-link [s :- SourceRow] Bool (Bool.not (Nat.beq (:kind s) sk-link)))
(a/defn diff [c :- World, b :- World] (List Nat) (diff-ids c b (tbl-ids source-id (tbl-filter not-link (:sources b)))))

;; today's L12 (no resolver): every changed source must be one the parent has not written since the fork
(a/defn no-conflict [p :- World, b :- World, ds :- (List Nat)] Bool
  (match ds nil true
         (cons x t) (Bool.and (Nat.beq (version-of p x) (version-of b x)) (no-conflict p b t))))

(a/defn apply-diff [p :- World, c :- World, ds :- (List Nat)] Outcome
  (match ds nil (Outcome.mk p true)
         (cons x t) (if (:accepted (world-step p (Item.write x (state-of c x))))
                        (apply-diff (:world (world-step p (Item.write x (state-of c x)))) c t)
                        (Outcome.mk p false))))

;; C2 (option C, decided): the engine owns the mechanism, not the policy. `merge!` takes a per-source
;; resolver `(rv source base parent-value child-value)`, a value or a refusal (none), opaque to the engine.
;; It is asked for a conflicting source only (the parent wrote it since the fork); an unconflicted
;; changed source takes the child's value. Every value is picked against the parent as it is at the merge
;; (the engine computes the entries under both gates, then writes), then written in id order (T2 each).
;; One refusal (the resolver's, or a write's: a closed or removed source, a stream) refuses the whole
;; merge, and a refused merge changes neither world. The default resolver refuses: today's L12
;; (`merge-default`).
(a/defn refuse-all [x :- Nat, base :- Nat, pv :- Nat, cv :- Nat] (Option Nat) (Option.none Nat))

(a/defn pick [rv :- (=> Nat Nat Nat Nat (Option Nat)), p :- World, c :- World, b :- World, x :- Nat] (Option Nat)
  (if (Nat.beq (version-of p x) (version-of b x)) (Option.some Nat (state-of c x))
      (rv x (state-of b x) (state-of p x) (state-of c x))))

(a/defn merge-writes [rv :- (=> Nat Nat Nat Nat (Option Nat)), p :- World, c :- World, b :- World, ds :- (List Nat)]
  (Option (List Item))
  (match ds nil (Option.some (List Item) (List.nil Item))
         (cons x t) (match (pick rv p c b x)
                      none (Option.none (List Item))
                      (some v) (match (merge-writes rv p c b t)
                                 none (Option.none (List Item))
                                 (some its) (Option.some (List Item) (List.cons Item (Item.write x v) its))))))

(a/defn items-run [p :- World, its :- (List Item)] Outcome
  (match its nil (Outcome.mk p true)
         (cons it t) (if (:accepted (world-step p it)) (items-run (:world (world-step p it)) t) (Outcome.mk p false))))

;; C2 (spec §9, Z#74): the child is settled: no unretired run (W-RUNS 0), no cleanup entry, no outstanding
;; resource (an item is atomic here: the empty ingress is the engine's)
(a/defn settled [c :- World] Bool
  (Bool.and (Nat.beq (world-runs c) 0)
            (Bool.and (Nat.beq (List.length (:cleanup c)) 0) (Nat.beq (List.length (:res c)) 0))))
;; the merge entry point refuses unless the seals admit it (`seals-ok`: the child sealed, the parent not) and the
;; child is settled and not released (the engine releases a merged child, `sys-merge-release`)
(a/defn merge-guard [c :- World, sealed :- Bool] Bool
  (Bool.and sealed (Bool.and (Bool.not (:released c)) (settled c))))
;; Z#74: a sealed parent refuses the merge as well: its writes are host writes, which its seal refuses one by one
(a/defn seals-ok [cp :- Cell, cc :- Cell] Bool (Bool.and (:sealed cc) (Bool.not (:sealed cp))))

(a/defn merge-out [rv :- (=> Nat Nat Nat Nat (Option Nat)), p :- World, c :- World, b :- World, sealed :- Bool] Outcome
  (if (merge-guard c sealed)
      (match (merge-writes rv p c b (diff c b)) none (Outcome.mk p false) (some its) (items-run p its))
      (Outcome.mk p false)))

;; the items a merge runs in the parent (none when refused before any write)
(a/defn merge-its [rv :- (=> Nat Nat Nat Nat (Option Nat)), p :- World, c :- World, b :- World, sealed :- Bool] (List Item)
  (if (merge-guard c sealed)
      (match (merge-writes rv p c b (diff c b)) none (List.nil Item) (some its) its)
      (List.nil Item)))

(a/defn merge-ok [p :- World, c :- World, b :- World, rv :- (=> Nat Nat Nat Nat (Option Nat)), sealed :- Bool] Bool
  (:accepted (merge-out rv p c b sealed)))

(a/defn merge-world [p :- World, c :- World, b :- World, rv :- (=> Nat Nat Nat Nat (Option Nat)), sealed :- Bool] World
  (if (merge-ok p c b rv sealed) (:world (merge-out rv p c b sealed)) p))

;; the merged world is the parent after the merge's items
(a/theorem merge-out-world [rv :- (=> Nat Nat Nat Nat (Option Nat)), p :- World, c :- World, b :- World, sealed :- Bool]
  (= (:world (merge-out rv p c b sealed)) (:world (items-run p (merge-its rv p c b sealed))))
  (cases hg (merge-guard c sealed))
  (case [false] (simp only [merge-out merge-its hg items-run]))
  (case [true]
    (cases hw (merge-writes rv p c b (diff c b)))
    (case [none] (simp only [merge-out merge-its hg hw items-run]))
    (case [some its] (simp only [merge-out merge-its hg hw]))))

(a/theorem chain-to-marks-waiting-items-run [its :- (List Item)]
  (forall [p :- World] (=> (= (chain-to-marks-waiting p) true) (= (chain-to-marks-waiting (:world (items-run p its))) true)))
  (induction its)
  (case [nil] (intros p h) (simp only [items-run]) (exact h))
  (case [cons it t ih]
    (intros p h)
    (cases ha (:accepted (world-step p it)))
    (case [false] (simp only [items-run ha]) (exact h))
    (case [true] (simp only [items-run ha]) (exact (ih _ (step-chain-to-marks-waiting p it h))))))
(a/theorem inv-items-run [its :- (List Item)]
  (forall [p :- World] (=> (= (inv p) true) (= (inv (:world (items-run p its))) true)))
  (induction its)
  (case [nil] (intros p h) (simp only [items-run]) (exact h))
  (case [cons it t ih]
    (intros p h)
    (cases ha (:accepted (world-step p it)))
    (case [false] (simp only [items-run ha]) (exact h))
    (case [true] (simp only [items-run ha]) (exact (ih _ (inv-step p it h))))))

(a/theorem chain-to-marks-waiting-merge-world [p :- World, c :- World, b :- World, rv :- (=> Nat Nat Nat Nat (Option Nat)), sealed :- Bool]
  (=> (= (chain-to-marks-waiting p) true) (= (chain-to-marks-waiting (merge-world p c b rv sealed)) true))
  (intro h)
  (cases hm (merge-ok p c b rv sealed))
  (case [false] (simp only [merge-world hm]) (exact h))
  (case [true] (simp only [merge-world hm merge-out-world]) (exact (chain-to-marks-waiting-items-run _ p h))))
(a/theorem inv-merge-world [p :- World, c :- World, b :- World, rv :- (=> Nat Nat Nat Nat (Option Nat)), sealed :- Bool]
  (=> (= (inv p) true) (= (inv (merge-world p c b rv sealed)) true))
  (intro h)
  (cases hm (merge-ok p c b rv sealed))
  (case [false] (simp only [merge-world hm]) (exact h))
  (case [true] (simp only [merge-world hm merge-out-world]) (exact (inv-items-run _ p h))))

;; a refused merge changes nothing (the resolver's refusal included)
(a/theorem merge-refused [p :- World, c :- World, b :- World, rv :- (=> Nat Nat Nat Nat (Option Nat)), sealed :- Bool]
  (=> (= (merge-ok p c b rv sealed) false) (= (merge-world p c b rv sealed) p))
  (intro hm) (simp only [merge-world hm]))

;; an unsealed child is never merged
(a/theorem merge-unsealed [p :- World, c :- World, b :- World, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (= (merge-ok p c b rv false) false)
  (simp only [merge-ok merge-out merge-guard Bool.false_and]))

;; a resolver refusal on a conflicting changed source refuses the merge
(a/theorem writes-refused [rv :- (=> Nat Nat Nat Nat (Option Nat)), p :- World, c :- World, b :- World, x :- Nat, ds :- (List Nat)]
  (=> (= (pick rv p c b x) (Option.none Nat)) (= (merge-writes rv p c b (List.cons Nat x ds)) (Option.none (List Item))))
  (intro h) (simp only [merge-writes h]))

;; a child that wrote no inherited source has an empty diff, so its merge changes nothing
(a/theorem diff-ids-self [w :- World, xs :- (List Nat)]
  (= (diff-ids w w xs) (List.nil Nat))
  (induction xs)
  (case [nil] (simp only [diff-ids]))
  (case [cons x t ih] (simp only [diff-ids Nat.beq_refl ih])))

(a/theorem merge-unchanged [p :- World, b :- World, rv :- (=> Nat Nat Nat Nat (Option Nat)), sealed :- Bool]
  (= (merge-world p b b rv sealed) p)
  (cases hm (merge-ok p b b rv sealed))
  (case [false] (simp only [merge-world hm]))
  (case [true] (simp only [merge-world hm merge-out-world merge-its diff diff-ids-self merge-writes])))

;; ---- the default resolver is today's L12: no conflict, and every write accepted
(a/defn wr [c :- World, ds :- (List Nat)] (List Item)
  (match ds nil (List.nil Item) (cons x t) (List.cons Item (Item.write x (state-of c x)) (wr c t))))

(a/theorem writes-default-ok [p :- World, c :- World, b :- World, ds :- (List Nat)]
  (=> (= (no-conflict p b ds) true) (= (merge-writes refuse-all p c b ds) (Option.some (List Item) (wr c ds))))
  (induction ds)
  (case [nil] (intro h) (simp only [merge-writes wr]))
  (case [cons x t ih]
    (intro h)
    (simp only [no-conflict Bool.and_eq_true] at h)
    (simp only [merge-writes pick (And.left h) (ih (And.right h)) wr])))

(a/theorem writes-default-no [p :- World, c :- World, b :- World, ds :- (List Nat)]
  (=> (= (no-conflict p b ds) false) (= (merge-writes refuse-all p c b ds) (Option.none (List Item))))
  (induction ds)
  (case [nil] (intro h) (simp only [no-conflict] at h) (cases h))
  (case [cons x t ih]
    (intro h)
    (cases hx (Nat.beq (version-of p x) (version-of b x)))
    (case [false] (simp only [merge-writes pick hx refuse-all]))
    (case [true]
      (simp only [no-conflict hx Bool.true_and] at h)
      (simp only [merge-writes pick hx (ih h)]))))

(a/theorem run-wr [c :- World, ds :- (List Nat)]
  (forall [p :- World] (= (items-run p (wr c ds)) (apply-diff p c ds)))
  (induction ds)
  (case [nil] (intro p) (simp only [items-run wr apply-diff]))
  (case [cons x t ih]
    (intro p)
    (cases ha (:accepted (world-step p (Item.write x (state-of c x)))))
    (case [false] (simp only [items-run wr apply-diff ha]))
    (case [true] (simp only [items-run wr apply-diff ha (ih _)]))))

(a/theorem merge-default [p :- World, c :- World, b :- World, sealed :- Bool]
  (= (merge-ok p c b refuse-all sealed)
     (Bool.and (merge-guard c sealed) (Bool.and (no-conflict p b (diff c b)) (:accepted (apply-diff p c (diff c b))))))
  (cases hg (merge-guard c sealed))
  (case [false] (simp only [merge-ok merge-out hg Bool.false_and]))
  (case [true]
    (cases hn (no-conflict p b (diff c b)))
    (case [false] (simp only [merge-ok merge-out hg hn (writes-default-no p c b (diff c b) hn) Bool.false_and Bool.and_false]))
    (case [true] (simp only [merge-ok merge-out hg hn (writes-default-ok p c b (diff c b) hn) run-wr Bool.true_and]))))

(a/defn merge-cell [c :- Cell, w :- World] Cell
  (Cell.mk w (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))

(a/defn merge-parent-ok [cells :- (=> Nat Cell), k :- Nat, m :- Nat] Bool
  (Bool.and (:mergeable (cells m))
    (Bool.and (Nat.beq k (:parent (cells m)))
      (Bool.and (Bool.not (Nat.beq k m))
        (Bool.and (:live (cells k))
          (Bool.and (:live (cells m)) (Bool.not (:unborn (cells m)))))))))

(a/defn merge-admission [cells :- (=> Nat Cell), k :- Nat, m :- Nat] Bool
  (Bool.and (merge-parent-ok cells k m) (seals-ok (cells k) (cells m))))

;; the parent side of a merge of child cell m into cell k
(a/defn sys-merge [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))] (=> Nat Cell)
  (fupd cells k (merge-cell (cells k) (merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m)))))

(a/theorem merge-frame [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat)), j :- Nat]
  (=> (Not (= j k)) (= (sys-merge cells k m rv j) (cells j)))
  (intro hne)
  (simp only [sys-merge fupd (nbeq-ne j k hne)]))

(a/theorem sinv-merge [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (sinv cells) (sinv (sys-merge cells k m rv)))
  (intro hs)
  (have hc (=> (= (:live (merge-cell (cells k) (merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m)))) true)
               (= (inv (:world (merge-cell (cells k) (merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m))))) true)))
  (intro hl)
  (simp only [merge-cell] at hl)
  (simp only [merge-cell])
  (exact (inv-merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m) (sinv-live-inv cells k hs hl)))
  (simp only [sys-merge])
  (exact (sinv-put cells k (merge-cell (cells k) (merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m))) hs hc)))

;; the engine's merge!: the parent side, then the child is released (T21 in it); refused (k = m included:
;; merge! of a world into itself is refused), the system is unchanged
(a/defn merge-acc [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))] Bool
  (merge-ok (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m)))
(a/defn sys-merge-release [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> Nat Cell)
  (if (merge-acc cells k m rv) (sys-step (sys-merge cells k m rv) m (Item.release-world)) cells))

(a/theorem merge-release-refused [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (= (merge-acc cells k m rv) false) (= (sys-merge-release cells k m rv) cells))
  (intro h) (simp only [sys-merge-release h]))

(a/theorem merge-wrong-parent-refused [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (= (Nat.beq k (:parent (cells m))) false) (= (sys-merge-release cells k m rv) cells))
  (intro h)
  (apply (merge-release-refused cells k m rv))
  (simp only [merge-acc merge-admission merge-parent-ok h Bool.false_and Bool.and_false merge-ok merge-out merge-guard]))

(a/theorem sinv-merge-release [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (sinv cells) (sinv (sys-merge-release cells k m rv)))
  (intro hs)
  (cases h (merge-acc cells k m rv))
  (case [false] (simp only [sys-merge-release h]) (exact hs))
  (case [true] (simp only [sys-merge-release h]) (exact (sinv-step _ m _ (sinv-merge cells k m rv hs)))))

;; C2 seal (spec §9) of cell k: irreversible; the sealed cell refuses `seal-item`s outside a slice (`cstep`)
(a/defn seal-cell [c :- Cell] Cell
  (Cell.mk (:world c) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) true (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-seal [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell) (fupd cells k (seal-cell (cells k))))

(a/theorem sinv-seal [cells :- (=> Nat Cell), k :- Nat] (=> (sinv cells) (sinv (sys-seal cells k)))
  (intro hs)
  (have hc (=> (= (:live (seal-cell (cells k))) true) (= (inv (:world (seal-cell (cells k)))) true)))
  (intro hl) (simp only [seal-cell] at hl) (simp only [seal-cell]) (exact (sinv-live-inv cells k hs hl))
  (simp only [sys-seal]) (exact (sinv-put cells k (seal-cell (cells k)) hs hc)))

;; a sealed cell refuses a host write: its diff is as sealed
(a/theorem sealed-write [c :- Cell, x :- Nat, v :- Nat]
  (=> (= (:sealed c) true) (= (slice-held (:world c)) false) (= (:world (cell-step c (Item.write x v))) (:world c)))
  (intros hs hn) (simp only [cell-step cstep seal-shut seal-item hs hn Bool.not_false Bool.and_self]))

;; ---------------------------------------------------------------------------
;; L11: idle release. A world with nothing that can act in it or observe it may leave at any time:
;; dropping it commutes with every step of every other world.

(a/defn no-handle-c [c :- CompRow] Bool (Nat.beq (:handles c) 0))
(a/defn no-handle-k [k :- TaskRow] Bool (Nat.beq (:handles k) 0))
(a/defn no-handle-x [x :- SourceRow] Bool (Nat.beq (:handles x) 0))
(a/defn not-host-edge [e :- EdgeRow] Bool (Bool.not (host-cred e)))
(a/defn not-explicit-open [s :- ScopeRow] Bool (Bool.not (Bool.and (Nat.beq (:kind s) scope-explicit) (:open s))))

(a/defn idle-world [w :- World] Bool
  (Bool.and (nats-empty (tbl-ids run-id (:runs w)))
    (Bool.and (nats-empty (:pins w))
      (Bool.and (tbl-all not-host-edge (:edges w))
        (Bool.and (tbl-all not-explicit-open (:scopes w))
          (Bool.and (tbl-all no-handle-c (:comps w))
            (Bool.and (tbl-all no-handle-k (:tasks w)) (tbl-all no-handle-x (:sources w)))))))))

(a/defn idle-cell [c :- Cell] Bool
  (Bool.and (idle-world (:world c)) (Bool.and (Bool.not (:unborn c)) (Nat.beq (:pending c) 0))))

(a/defn sys-idle-release [cells :- (=> Nat Cell), m :- Nat] (=> Nat Cell)
  (if (idle-cell (cells m)) (sys-drop cells m) cells))

(a/theorem sinv-idle-release [cells :- (=> Nat Cell), m :- Nat]
  (=> (sinv cells) (sinv (sys-idle-release cells m)))
  (intro hs)
  (cases hi (idle-cell (cells m)))
  (case [false] (simp only [sys-idle-release hi]) (exact hs))
  (case [true] (simp only [sys-idle-release hi]) (exact (sinv-drop cells m hs))))

(a/theorem drop-step-comm [cells :- (=> Nat Cell), k :- Nat, m :- Nat, it :- Item, j :- Nat]
  (=> (Not (= k m)) (= (sys-drop (sys-step cells k it) m j) (sys-step (sys-drop cells m) k it j)))
  (intro hne)
  (have hkm := (nbeq-ne k m hne))
  (have hmk (= (Nat.beq m k) false)) (apply nbeq-ne) (intro e) (exact (hne (Eq.symm e)))
  (cases hjm (Nat.beq j m))
  (case [false]
    (cases hjk (Nat.beq j k))
    (case [false] (simp only [sys-drop sys-step fupd hjm hjk]))
    (case [true] (simp only [sys-drop sys-step fupd hjm hjk hkm])))
  (case [true]
    (have e (= j m)) (exact (Nat.eq_of_beq_eq_true hjm))
    (rw [e])
    (simp only [sys-drop sys-step fupd hmk Nat.beq_refl])))

;; the start: every live cell holds the empty world
(a/theorem sinv-init [cells :- (=> Nat Cell)]
  (=> (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (:world (cells k)) empty-world)))
      (sinv cells))
  (intro h0)
  (simp only [sinv])
  (intros k hl)
  (rw [(h0 k hl)]))

;; ---------------------------------------------------------------------------
;; C1 completion soundness (W1): a live complete cell is ready (released and: unborn, or no run left
;; and every accepted child complete or collected), through every system operation. The layer-1
;; part a step needs is `wq`: a step keeps a released world released and a quiet world quiet
;; (`HQ`, the premise named in notes/history/PLAN.md C1).

(a/defn wq [w :- World, w2 :- World] Prop
  (And (=> (= (:released w) true) (= (:released w2) true))
       (=> (= (world-quiet w) true) (= (world-quiet w2) true))))

(a/theorem wq-refl [w :- World] (wq w w)
  (simp only [wq]) (apply And.intro) (intro h) (exact h) (intro h) (exact h))
(a/theorem wq-trans [w :- World, w2 :- World, w3 :- World] (=> (wq w w2) (wq w2 w3) (wq w w3))
  (intros h1 h2)
  (simp only [wq] at h1) (simp only [wq] at h2) (simp only [wq])
  (apply And.intro)
  (intro h) (exact ((And.left h2) ((And.left h1) h)))
  (intro h) (exact ((And.right h2) ((And.right h1) h))))

;; ---- the invariant
(a/defn cinv [cells :- (=> Nat Cell)] Prop
  (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (:complete (cells k)) true) (= (complete-ready cells k) true))))
(a/defn kid-done-c [c :- Cell] Bool (Bool.or (Bool.not (:live c)) (:complete c)))
(a/defn nat-ne [m :- Nat, x :- Nat] Bool (Bool.not (Nat.beq x m)))

(a/theorem kids-mono [cells :- (=> Nat Cell), cells2 :- (=> Nat Cell),
                      hm :- (forall [x :- Nat] (=> (= (kid-done cells x) true) (= (kid-done cells2 x) true))), xs :- (List Nat)]
  (=> (= (tbl-all (kid-done cells) xs) true) (= (tbl-all (kid-done cells2) xs) true))
  (induction xs)
  (case [nil] (intro h) (simp only [tbl-all]))
  (case [cons x t ih]
    (intro h) (simp only [tbl-all Bool.and_eq_true] at h)
    (simp only [tbl-all (hm x (And.left h)) (ih (And.right h)) Bool.and_self])))

;; one cell k is replaced by c2: kid-done can only become true (it does not undo a child's
;; completion or collection), and a live complete c2 is ready in the new system
(a/theorem cinv-put [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (cinv cells)
      (=> (= (kid-done-c (cells k)) true) (= (kid-done-c c2) true))
      (=> (= (:live c2) true) (= (:complete c2) true) (= (complete-ready (fupd cells k c2) k) true))
      (cinv (fupd cells k c2)))
  (intros hc hd hr)
  (have hm (forall [x :- Nat] (=> (= (kid-done cells x) true) (= (kid-done (fupd cells k c2) x) true))))
  (intros x hx)
  (cases hxk (Nat.beq x k))
  (case [false] (simp only [kid-done fupd hxk]) (simp only [kid-done] at hx) (exact hx))
  (case [true]
    (have e (= x k)) (exact (Nat.eq_of_beq_eq_true hxk))
    (rw [e] at hx) (rw [e])
    (simp only [kid-done fupd-same]) (simp only [kid-done] at hx)
    (exact (hd hx)))
  (simp only [cinv] at hc) (simp only [cinv])
  (intros j hl hj)
  (cases hjk (Nat.beq j k))
  (case [true]
    (have e (= j k)) (exact (Nat.eq_of_beq_eq_true hjk))
    (rw [e] at hl hj) (rw [e])
    (simp only [fupd-same] at hl hj)
    (exact (hr hl hj)))
  (case [false]
    (simp only [fupd hjk] at hl hj)
    (have r0 := (hc j hl hj))
    (simp only [complete-ready fupd hjk])
    (simp only [complete-ready Bool.and_eq_true Bool.or_eq_true] at r0)
    (have r1 := (And.right r0))
    (cases r1)
    (case [inl u] (simp only [(And.left r0) u Bool.true_or Bool.and_self]))
    (case [inr q]
      (have k2 := (kids-mono cells (fupd cells k c2) hm (:kids (cells j)) (And.left (And.right q))))
      (simp only [(And.left r0) (And.left q) k2 (And.right (And.right q)) Bool.and_self Bool.or_true]))))

(a/theorem kd-put-mono [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (=> (= (kid-done-c (cells k)) true) (= (kid-done-c c2) true))
      (forall [x :- Nat] (=> (= (kid-done cells x) true) (= (kid-done (fupd cells k c2) x) true))))
  (intros hd x hx)
  (cases hxk (Nat.beq x k))
  (case [false] (simp only [kid-done fupd hxk]) (simp only [kid-done] at hx) (exact hx))
  (case [true]
    (have e (= x k)) (exact (Nat.eq_of_beq_eq_true hxk))
    (rw [e] at hx) (rw [e])
    (simp only [kid-done fupd-same]) (simp only [kid-done] at hx)
    (exact (hd hx))))

;; a ready cell stays ready when it is replaced by c2 with the same unborn flag and kids, a world
;; that `wq` relates to its own, and a kid-done that does not regress
(a/theorem ready-put [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (= (complete-ready cells k) true) (wq (:world (cells k)) (:world c2))
      (= (:unborn c2) (:unborn (cells k))) (= (:kids c2) (:kids (cells k)))
      (=> (= (kid-done-c (cells k)) true) (= (kid-done-c c2) true))
      (= (complete-ready (fupd cells k c2) k) true))
  (intros r0 hw hu hk hd)
  (simp only [wq] at hw)
  (simp only [complete-ready Bool.and_eq_true Bool.or_eq_true] at r0)
  (have rel := ((And.left hw) (And.left r0)))
  (simp only [complete-ready fupd-same hu hk rel Bool.true_and])
  (have r1 := (And.right r0))
  (cases r1)
  (case [inl u] (simp only [u Bool.true_or]))
  (case [inr q]
    (have hq0 (= (world-quiet (:world (cells k))) true)) (simp only [world-quiet (And.left r0) (And.left q) (no-markers-nil _ (And.right (And.right q))) Bool.and_self])
    (have hq2 := ((And.right hw) hq0))
    (simp only [world-quiet Bool.and_eq_true] at hq2)
    (have k2 := (kids-mono cells (fupd cells k c2) (kd-put-mono cells k c2 hd) (:kids (cells k)) (And.left (And.right q))))
    (simp only [(And.left (And.right hq2)) k2 (nil-no-markers _ (And.right (And.right hq2))) Bool.and_self Bool.or_true])))

;; a world change of a cell that keeps its other fields
(a/theorem cinv-world [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (cinv cells) (= (:live c2) (:live (cells k))) (= (:complete c2) (:complete (cells k)))
      (= (:unborn c2) (:unborn (cells k))) (= (:kids c2) (:kids (cells k)))
      (=> (= (:live (cells k)) true) (wq (:world (cells k)) (:world c2)))
      (cinv (fupd cells k c2)))
  (intros hc hl hcp hu hk hw)
  (have hd (=> (= (kid-done-c (cells k)) true) (= (kid-done-c c2) true)))
  (intro h) (simp only [kid-done-c hl hcp]) (simp only [kid-done-c] at h) (exact h)
  (apply (cinv-put cells k c2 hc hd))
  (intros l2 c2t)
  (have l1 (= (:live (cells k)) true)) (rw [← hl]) (exact l2)
  (have c1 (= (:complete (cells k)) true)) (rw [← hcp]) (exact c2t)
  (have hc2 := hc) (simp only [cinv] at hc2)
  (exact (ready-put cells k c2 (hc2 k l1 c1) (hw l1) hu hk hd)))

(a/theorem kids-fresh [cells :- (=> Nat Cell), m :- Nat, c2 :- Cell, xs :- (List Nat)]
  (=> (= (tbl-all (nat-ne m) xs) true) (= (tbl-all (kid-done cells) xs) true) (= (tbl-all (kid-done (fupd cells m c2)) xs) true))
  (induction xs)
  (case [nil] (intros h1 h2) (simp only [tbl-all]))
  (case [cons x t ih]
    (intros h1 h2)
    (simp only [tbl-all Bool.and_eq_true] at h1 h2)
    (have ne (= (Nat.beq x m) false)) (have z := (And.left h1)) (simp only [nat-ne] at z) (exact (bnot-true _ z))
    (simp only [tbl-all kid-done fupd ne])
    (have z2 := (And.left h2)) (simp only [kid-done] at z2)
    (simp only [z2 (ih (And.right h1) (And.right h2)) Bool.and_self])))

;; a new cell at an id no cell has accepted, not complete
(a/theorem cinv-fresh [cells :- (=> Nat Cell), m :- Nat, c2 :- Cell]
  (=> (cinv cells) (forall [j :- Nat] (= (tbl-all (nat-ne m) (:kids (cells j))) true)) (= (:complete c2) false)
      (cinv (fupd cells m c2)))
  (intros hc hf hn)
  (simp only [cinv] at hc) (simp only [cinv])
  (intros j hl hj)
  (cases hjm (Nat.beq j m))
  (case [true]
    (have e (= j m)) (exact (Nat.eq_of_beq_eq_true hjm))
    (rw [e] at hj) (simp only [fupd-same hn] at hj) (cases hj))
  (case [false]
    (simp only [fupd hjm] at hl hj)
    (have r0 := (hc j hl hj))
    (simp only [complete-ready fupd hjm])
    (simp only [complete-ready Bool.and_eq_true Bool.or_eq_true] at r0)
    (have r1 := (And.right r0))
    (cases r1)
    (case [inl u] (simp only [(And.left r0) u Bool.true_or Bool.and_self]))
    (case [inr q]
      (have k2 := (kids-fresh cells m c2 (:kids (cells j)) (hf j) (And.left (And.right q))))
      (simp only [(And.left r0) (And.left q) k2 (And.right (And.right q)) Bool.and_self Bool.or_true]))))

;; ---- cinv through the operations that need no layer-1 fact (fork, fork effect and instance take an id no
;; cell has accepted). The step, wake, resume, merge, publish and abandon are the `-q` theorems below, under
;; qsinv/qpinv: their earlier forms under the premise HQ ("a chain-to-marks-waiting step keeps a quiet world quiet") were vacuous,
;; HQ being false (notes/history/PLAN.md, C1 quiet half), and are deleted.
(a/theorem cinv-drop [cells :- (=> Nat Cell), k :- Nat]
  (=> (cinv cells) (cinv (sys-drop cells k)))
  (intro hc)
  (simp only [sys-drop])
  (apply (cinv-put cells k (drop-cell (cells k)) hc))
  (intro h) (simp only [kid-done-c drop-cell Bool.not_false Bool.true_or])
  (intros hl hj) (simp only [drop-cell] at hl) (cases hl))

(a/theorem cinv-idle-release [cells :- (=> Nat Cell), m :- Nat]
  (=> (cinv cells) (cinv (sys-idle-release cells m)))
  (intro hc)
  (cases hi (idle-cell (cells m)))
  (case [false] (simp only [sys-idle-release hi]) (exact hc))
  (case [true] (simp only [sys-idle-release hi]) (exact (cinv-drop cells m hc))))

(a/theorem cinv-accept [cells :- (=> Nat Cell), k :- Nat, m :- Nat]
  (=> (cinv cells) (cinv (sys-accept cells k m)))
  (intro hc)
  (cases hk (:complete (cells k)))
  (case [true] (simp only [sys-accept hk]) (exact hc))
  (case [false]
    (simp only [sys-accept hk])
    (apply (cinv-put cells k (accept-cell (cells k) m) hc))
    (intro h) (simp only [kid-done-c accept-cell]) (simp only [kid-done-c] at h) (exact h)
    (intros hl hj) (simp only [accept-cell hk] at hj) (cases hj)))

(a/theorem cinv-complete [cells :- (=> Nat Cell), k :- Nat]
  (=> (cinv cells) (cinv (sys-complete cells k)))
  (intro hc)
  (cases hr (complete-ready cells k))
  (case [false] (simp only [sys-complete hr]) (exact hc))
  (case [true]
    (simp only [sys-complete hr])
    (have hd (=> (= (kid-done-c (cells k)) true) (= (kid-done-c (complete-cell (cells k))) true)))
    (intro h) (simp only [kid-done-c complete-cell Bool.or_true])
    (apply (cinv-put cells k (complete-cell (cells k)) hc hd))
    (intros hl hj)
    (exact (ready-put cells k (complete-cell (cells k)) hr (wq-refl (:world (cells k))) (rfl) (rfl) hd))))

;; a complete cell is released (cinv), so the E4 release and an activation never touch one
(a/theorem complete-released [cells :- (=> Nat Cell), k :- Nat]
  (=> (cinv cells) (= (:live (cells k)) true) (= (:complete (cells k)) true) (= (:released (:world (cells k))) true))
  (intros hc hl hk)
  (simp only [cinv] at hc)
  (have r := (hc k hl hk))
  (simp only [complete-ready Bool.and_eq_true] at r)
  (exact (And.left r)))

(a/theorem cinv-release-unborn [cells :- (=> Nat Cell), k :- Nat]
  (=> (cinv cells) (cinv (sys-release-unborn cells k)))
  (intro hc)
  (cases hg (Bool.and (:unborn (cells k)) (Bool.not (:released (:world (cells k))))))
  (case [false] (simp only [sys-release-unborn hg]) (exact hc))
  (case [true]
    (simp only [sys-release-unborn hg])
    (simp only [Bool.and_eq_true] at hg)
    (have nr := (bnot-true _ (And.right hg)))
    (apply (cinv-put cells k (release-unborn-cell (cells k)) hc))
    (intro h) (simp only [kid-done-c release-unborn-cell]) (simp only [kid-done-c] at h) (exact h)
    (intros hl hj)
    (simp only [release-unborn-cell] at hl hj)
    (have z := (complete-released cells k hc hl hj))
    (rw [nr] at z) (cases z)))

(a/theorem cinv-activate [cells :- (=> Nat Cell), m :- Nat, v :- Nat]
  (=> (cinv cells) (cinv (sys-activate cells m v)))
  (intro hc)
  (cases hg (act-ok (cells m)))
  (case [false] (simp only [sys-activate hg]) (exact hc))
  (case [true]
    (simp only [sys-activate hg])
    (simp only [act-ok Bool.and_eq_true] at hg)
    (have nr := (bnot-true _ (And.right (And.right hg))))
    (apply (cinv-put cells m (act-cell (cells m) v) hc))
    (intro h) (simp only [kid-done-c act-cell]) (simp only [kid-done-c] at h) (exact h)
    (intros hl hj)
    (simp only [act-cell] at hl hj)
    (have z := (complete-released cells m hc hl hj))
    (rw [nr] at z) (cases z)))

(a/theorem cinv-fork [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner :- Nat, mergeable :- Bool]
  (=> (cinv cells) (forall [j :- Nat] (= (tbl-all (nat-ne m) (:kids (cells j))) true)) (cinv (sys-fork cells k m owner mergeable)))
  (intros hc hf)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork hu]) (exact hc))
  (case [false] (simp only [sys-fork hu]) (exact (cinv-fresh cells m (fork-cell (cells k) k owner mergeable) hc hf (rfl)))))

(a/theorem cinv-fork-effect [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (cinv cells) (forall [j :- Nat] (= (tbl-all (nat-ne m) (:kids (cells j))) true))
      (cinv (sys-fork-effect cells k m st kont v)))
  (intros hc hf)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork-effect hu]) (exact hc))
  (case [false]
    (simp only [sys-fork-effect hu])
    (exact (cinv-fresh cells m (fork-effect-cell (cells k) k st kont v) hc hf (rfl)))))

(a/theorem cinv-instantiate [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (cinv cells) (forall [j :- Nat] (= (tbl-all (nat-ne m) (:kids (cells j))) true))
      (cinv (sys-instantiate cells pubs p m owner)))
  (intros hc hf) (simp only [sys-instantiate]) (exact (cinv-fresh cells m (inst-cell (pubs p) owner) hc hf (rfl))))

;; a system whose cells are all not complete satisfies cinv (e.g. a fresh system)
(a/theorem cinv-none [cells :- (=> Nat Cell)]
  (=> (forall [k :- Nat] (= (:complete (cells k)) false)) (cinv cells))
  (intro h) (simp only [cinv]) (intros k hl hk) (rw [(h k)] at hk) (cases hk))

;; ---- E4: the release of an unborn instance keeps the system invariant (`inv-release-unborn`, spindel.top: only I10's
;; E2 reads the `released` flag, and setting it only weakens E2).

(a/theorem sinv-release-unborn [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (sinv (sys-release-unborn cells k)))
  (intro hs)
  (cases hg (Bool.and (:unborn (cells k)) (Bool.not (:released (:world (cells k))))))
  (case [false] (simp only [sys-release-unborn hg]) (exact hs))
  (case [true]
    (simp only [sys-release-unborn hg])
    (have hc (=> (= (:live (release-unborn-cell (cells k))) true) (= (inv (:world (release-unborn-cell (cells k)))) true)))
    (intro hl)
    (simp only [release-unborn-cell] at hl)
    (simp only [release-unborn-cell])
    (exact (inv-release-unborn _ (sinv-live-inv cells k hs hl)))
    (exact (sinv-put cells k (release-unborn-cell (cells k)) hs hc))))

;; ---------------------------------------------------------------------------
;; C1 completion stability without `hq` (spindel.completion.quiet, spindel.completion.quiet-world): every live cell is an
;; E4-released unborn instance or holds `quiet-world-inv` (K, cleanup-runs-exist, I3 besides chain-to-marks-waiting), and every live publication's
;; basis is released or holds quiet-world-inv. A layer-1 step (and every composite of steps) keeps a released
;; world released (`step-released`) and leaves a quiet quiet-world-inv world as it is (`quiet-step`); an unborn
;; cell is ready by its flag, so it needs only the released half (`wqc`).

(a/defn cq [c :- Cell] Bool (Bool.or (Bool.and (:unborn c) (:released (:world c))) (quiet-world-inv (:world c))))
(a/defn qsinv [cells :- (=> Nat Cell)] Prop
  (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (cq (cells k)) true))))
(a/defn qpinv [pubs :- (=> Nat Pub)] Prop
  (forall [p :- Nat] (=> (= (:live (pubs p)) true) (= (Bool.or (:released (:basis (pubs p))) (quiet-world-inv (:basis (pubs p)))) true))))

(a/theorem qsinv-live [cells :- (=> Nat Cell), k :- Nat]
  (=> (qsinv cells) (= (:live (cells k)) true) (= (cq (cells k)) true))
  (intros hs hl) (simp only [qsinv] at hs) (exact (hs k hl)))
(a/theorem qsinv-put [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (qsinv cells) (=> (= (:live c2) true) (= (cq c2) true)) (qsinv (fupd cells k c2)))
  (intros hs hc)
  (simp only [qsinv] at hs) (simp only [qsinv])
  (intros j hl)
  (cases hjk (Nat.beq j k))
  (case [false] (simp only [fupd hjk] at hl) (simp only [fupd hjk]) (exact (hs j hl)))
  (case [true]
    (have e (= j k)) (exact (Nat.eq_of_beq_eq_true hjk))
    (rw [e] at hl) (rw [e]) (simp only [fupd-same] at hl) (simp only [fupd-same]) (exact (hc hl))))
(a/theorem cq-born [c :- Cell] (=> (= (cq c) true) (= (:unborn c) false) (= (quiet-world-inv (:world c)) true))
  (intros h hu) (simp only [cq hu Bool.false_and Bool.false_or] at h) (exact h))
(a/theorem cq-trans [c :- Cell, c2 :- Cell]
  (=> (= (:unborn c2) (:unborn c)) (=> (= (:released (:world c)) true) (= (:released (:world c2)) true))
      (=> (= (quiet-world-inv (:world c)) true) (= (quiet-world-inv (:world c2)) true)) (= (cq c) true) (= (cq c2) true))
  (intros hu hr hq h)
  (simp only [cq Bool.or_eq_true Bool.and_eq_true] at h)
  (cases h)
  (case [inl a] (simp only [cq hu (And.left a) (hr (And.right a)) Bool.and_self Bool.true_or]))
  (case [inr b] (simp only [cq (hq b) Bool.or_true])))
(a/theorem qacc [w :- World, it :- Item] (=> (= (qh w) true) (= (:accepted (world-step w it)) false))
  (intro h) (rw [(step-refuse w it (quiet-refused w it h))]))

;; ---- released stays through the composites
(a/theorem rel-step [w :- World, it :- Item]
  (=> (= (chain-to-marks-waiting w) true) (= (:released w) true) (= (:released (:world (world-step w it))) true))
  (intros h hr) (exact (step-released w it (chain-to-marks-waiting-implies-chain-start w h) hr)))
(a/theorem rel-fire-ack [w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (chain-to-marks-waiting w) true) (= (:released w) true) (= (:released (fire-ack w z tag v)) true))
  (intros h hr) (simp only [fire-ack])
  (exact (rel-step _ (Item.resource-ack z) (step-chain-to-marks-waiting w (Item.resource-fire z tag v) h) (rel-step w (Item.resource-fire z tag v) h hr))))
(a/theorem rel-wake-one [w :- World, z :- Nat]
  (=> (= (chain-to-marks-waiting w) true) (= (:released w) true) (= (:released (wake-one w z)) true))
  (intros h hr)
  (cases hf (resource-find w z))
  (case [none] (simp only [wake-one hf]) (exact hr))
  (case [some r]
    (cases hk (timer-kept r))
    (case [true] (simp only [wake-one hf hk]) (exact hr))
    (case [false] (simp only [wake-one hf hk]) (exact (rel-fire-ack w z res-err err-forked h hr)))))
(a/theorem rel-wake-all [zs :- (List Nat)]
  (forall [w :- World] (=> (= (chain-to-marks-waiting w) true) (= (:released w) true) (= (:released (wake-all w zs)) true)))
  (induction zs)
  (case [nil] (intros w h hr) (simp only [wake-all]) (exact hr))
  (case [cons z t ih] (intros w h hr) (simp only [wake-all]) (exact (ih (wake-one w z) (chain-to-marks-waiting-wake-one w z h) (rel-wake-one w z h hr)))))
(a/theorem rel-cstep [sealed :- Bool, w :- World, it :- Item]
  (=> (= (chain-to-marks-waiting w) true) (= (:released w) true) (= (:released (cstep sealed w it)) true))
  (intros h hr)
  (cases hs (seal-shut sealed w it))
  (case [false] (simp only [cstep hs]) (exact (rel-step w it h hr)))
  (case [true] (simp only [cstep hs]) (exact hr)))
(a/theorem rel-items-run [its :- (List Item)]
  (forall [p :- World] (=> (= (chain-to-marks-waiting p) true) (= (:released p) true) (= (:released (:world (items-run p its))) true)))
  (induction its)
  (case [nil] (intros p h hr) (simp only [items-run]) (exact hr))
  (case [cons it t ih]
    (intros p h hr)
    (cases ha (:accepted (world-step p it)))
    (case [false] (simp only [items-run ha]) (exact hr))
    (case [true]
      (simp only [items-run ha])
      (exact (ih _ (step-chain-to-marks-waiting p it h) (rel-step p it h hr))))))
(a/theorem rel-merge-world [p :- World, c :- World, b :- World, rv :- (=> Nat Nat Nat Nat (Option Nat)), sealed :- Bool]
  (=> (= (chain-to-marks-waiting p) true) (= (:released p) true) (= (:released (merge-world p c b rv sealed)) true))
  (intros h hr)
  (cases hm (merge-ok p c b rv sealed))
  (case [false] (simp only [merge-world hm]) (exact hr))
  (case [true] (simp only [merge-world hm merge-out-world]) (exact (rel-items-run _ p h hr))))

;; ---- a quiet quiet-world-inv world: every composite is the identity
(a/theorem qid-fire-ack [w :- World, z :- Nat, tag :- Nat, v :- Nat] (=> (= (qh w) true) (= (fire-ack w z tag v) w))
  (intro h) (simp only [fire-ack])
  (rw [(quiet-step w (Item.resource-fire z tag v) h)]) (exact (quiet-step w (Item.resource-ack z) h)))
(a/theorem qid-wake-one [w :- World, z :- Nat] (=> (= (qh w) true) (= (wake-one w z) w))
  (intro h)
  (cases hf (resource-find w z))
  (case [none] (simp only [wake-one hf]))
  (case [some r]
    (cases hk (timer-kept r))
    (case [true] (simp only [wake-one hf hk]))
    (case [false] (simp only [wake-one hf hk]) (exact (qid-fire-ack w z res-err err-forked h)))))
(a/theorem qid-wake-all [zs :- (List Nat)] (forall [w :- World] (=> (= (qh w) true) (= (wake-all w zs) w)))
  (induction zs)
  (case [nil] (intros w h) (simp only [wake-all]))
  (case [cons z t ih] (intros w h) (simp only [wake-all]) (rw [(qid-wake-one w z h)]) (exact (ih w h))))
(a/theorem qid-cstep [sealed :- Bool, w :- World, it :- Item] (=> (= (qh w) true) (= (cstep sealed w it) w))
  (intro h)
  (cases hs (seal-shut sealed w it))
  (case [false] (simp only [cstep hs]) (exact (quiet-step w it h)))
  (case [true] (simp only [cstep hs])))
(a/theorem qid-items-run [p :- World, its :- (List Item)] (=> (= (qh p) true) (= (:world (items-run p its)) p))
  (intro h)
  (cases its)
  (case [nil] (simp only [items-run]))
  (case [cons it t] (simp only [items-run (qacc p it h)])))
(a/theorem qid-merge-world [p :- World, c :- World, b :- World, rv :- (=> Nat Nat Nat Nat (Option Nat)), sealed :- Bool] (=> (= (qh p) true) (= (merge-world p c b rv sealed) p))
  (intro h)
  (cases hm (merge-ok p c b rv sealed))
  (case [false] (simp only [merge-world hm]))
  (case [true] (simp only [merge-world hm merge-out-world]) (exact (qid-items-run p _ h))))

;; ---- quiet-world-inv through the composites
(a/theorem quiet-world-inv-fire-ack [w :- World, z :- Nat, tag :- Nat, v :- Nat] (=> (= (quiet-world-inv w) true) (= (quiet-world-inv (fire-ack w z tag v)) true))
  (intro h) (simp only [fire-ack]) (exact (step-quiet-world-inv _ (Item.resource-ack z) (step-quiet-world-inv w (Item.resource-fire z tag v) h))))
(a/theorem quiet-world-inv-wake-one [w :- World, z :- Nat] (=> (= (quiet-world-inv w) true) (= (quiet-world-inv (wake-one w z)) true))
  (intro h)
  (cases hf (resource-find w z))
  (case [none] (simp only [wake-one hf]) (exact h))
  (case [some r]
    (cases hk (timer-kept r))
    (case [true] (simp only [wake-one hf hk]) (exact h))
    (case [false] (simp only [wake-one hf hk]) (exact (quiet-world-inv-fire-ack w z res-err err-forked h)))))
(a/theorem quiet-world-inv-wake-all [zs :- (List Nat)] (forall [w :- World] (=> (= (quiet-world-inv w) true) (= (quiet-world-inv (wake-all w zs)) true)))
  (induction zs)
  (case [nil] (intros w h) (simp only [wake-all]) (exact h))
  (case [cons z t ih] (intros w h) (simp only [wake-all]) (exact (ih (wake-one w z) (quiet-world-inv-wake-one w z h)))))
(a/theorem quiet-world-inv-cstep [sealed :- Bool, w :- World, it :- Item] (=> (= (quiet-world-inv w) true) (= (quiet-world-inv (cstep sealed w it)) true))
  (intro h)
  (cases hs (seal-shut sealed w it))
  (case [false] (simp only [cstep hs]) (exact (step-quiet-world-inv w it h)))
  (case [true] (simp only [cstep hs]) (exact h)))
(a/theorem quiet-world-inv-items-run [its :- (List Item)]
  (forall [p :- World] (=> (= (quiet-world-inv p) true) (= (quiet-world-inv (:world (items-run p its))) true)))
  (induction its)
  (case [nil] (intros p h) (simp only [items-run]) (exact h))
  (case [cons it t ih]
    (intros p h)
    (cases ha (:accepted (world-step p it)))
    (case [false] (simp only [items-run ha]) (exact h))
    (case [true] (simp only [items-run ha]) (exact (ih _ (step-quiet-world-inv p it h))))))
(a/theorem quiet-world-inv-merge-world [p :- World, c :- World, b :- World, rv :- (=> Nat Nat Nat Nat (Option Nat)), sealed :- Bool] (=> (= (quiet-world-inv p) true) (= (quiet-world-inv (merge-world p c b rv sealed)) true))
  (intro h)
  (cases hm (merge-ok p c b rv sealed))
  (case [false] (simp only [merge-world hm]) (exact h))
  (case [true] (simp only [merge-world hm merge-out-world]) (exact (quiet-world-inv-items-run _ p h))))
(a/theorem quiet-world-inv-fork-effect-world [w :- World, st :- Nat, kont :- Nat, v :- Nat]
  (=> (= (quiet-world-inv w) true) (= (quiet-world-inv (fork-effect-world w st kont v)) true))
  (intro h) (simp only [fork-effect-world])
  (exact (quiet-world-inv-fire-ack _ (:next-id w) res-ok v (step-quiet-world-inv w (Item.arm st rk-offload kont (:next-id w)) h))))

;; ---- the cell-level relation: released stays; a born cell's quiet world stays quiet
(a/defn wqc [c :- Cell, w2 :- World] Prop
  (And (=> (= (:released (:world c)) true) (= (:released w2) true))
       (=> (= (:unborn c) false) (= (world-quiet (:world c)) true) (= (world-quiet w2) true))))
(a/theorem wqc-of [c :- Cell, w2 :- World]
  (=> (= (cq c) true) (=> (= (:released (:world c)) true) (= (:released w2) true))
      (=> (= (qh (:world c)) true) (= w2 (:world c))) (wqc c w2))
  (intros hc hr hid)
  (simp only [wqc])
  (apply And.intro)
  (exact hr)
  (intros hu hq)
  (have e := (hid (qh-of _ (cq-born c hc hu) hq)))
  (rw [e]) (exact hq))

(a/theorem ready-put-q [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (= (complete-ready cells k) true) (wqc (cells k) (:world c2))
      (= (:unborn c2) (:unborn (cells k))) (= (:kids c2) (:kids (cells k)))
      (=> (= (kid-done-c (cells k)) true) (= (kid-done-c c2) true))
      (= (complete-ready (fupd cells k c2) k) true))
  (intros r0 hw hu hk hd)
  (simp only [wqc] at hw)
  (simp only [complete-ready Bool.and_eq_true Bool.or_eq_true] at r0)
  (have rel := ((And.left hw) (And.left r0)))
  (simp only [complete-ready fupd-same hu hk rel Bool.true_and])
  (cases hub (:unborn (cells k)))
  (case [true] (simp only [Bool.true_or]))
  (case [false]
    (have r1 := (And.right r0))
    (cases r1)
    (case [inl u] (rw [hub] at u) (cases u))
    (case [inr q]
      (have hq0 (= (world-quiet (:world (cells k))) true)) (simp only [world-quiet (And.left r0) (And.left q) (no-markers-nil _ (And.right (And.right q))) Bool.and_self])
      (have hq2 := ((And.right hw) hub hq0))
      (simp only [world-quiet Bool.and_eq_true] at hq2)
      (have k2 := (kids-mono cells (fupd cells k c2) (kd-put-mono cells k c2 hd) (:kids (cells k)) (And.left (And.right q))))
      (simp only [(And.left (And.right hq2)) k2 (nil-no-markers _ (And.right (And.right hq2))) Bool.and_self Bool.or_true]))))

(a/theorem cinv-world-q [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (cinv cells) (= (:live c2) (:live (cells k))) (= (:complete c2) (:complete (cells k)))
      (= (:unborn c2) (:unborn (cells k))) (= (:kids c2) (:kids (cells k)))
      (=> (= (:live (cells k)) true) (wqc (cells k) (:world c2)))
      (cinv (fupd cells k c2)))
  (intros hc hl hcp hu hk hw)
  (have hd (=> (= (kid-done-c (cells k)) true) (= (kid-done-c c2) true)))
  (intro h) (simp only [kid-done-c hl hcp]) (simp only [kid-done-c] at h) (exact h)
  (apply (cinv-put cells k c2 hc hd))
  (intros l2 c2t)
  (have l1 (= (:live (cells k)) true)) (rw [← hl]) (exact l2)
  (have c1 (= (:complete (cells k)) true)) (rw [← hcp]) (exact c2t)
  (have hc2 := hc) (simp only [cinv] at hc2)
  (exact (ready-put-q cells k c2 (hc2 k l1 c1) (hw l1) hu hk hd)))

;; ---- completion stability with no premise beyond the system invariants sinv and qsinv
(a/theorem cinv-step-q [cells :- (=> Nat Cell), k :- Nat, it :- Item]
  (=> (sinv cells) (qsinv cells) (cinv cells) (cinv (sys-step cells k it)))
  (intros hs hq hc)
  (simp only [sys-step])
  (exact (cinv-world-q cells k (cell-step (cells k) it) hc (rfl) (rfl) (rfl) (rfl)
           (fn [hl :- (= (:live (cells k)) true)]
             (wqc-of (cells k) _ (qsinv-live cells k hq hl) (rel-cstep (:sealed (cells k)) (:world (cells k)) it (sinv-live cells k hs hl))
               (fn [h :- (= (qh (:world (cells k))) true)] (qid-cstep (:sealed (cells k)) (:world (cells k)) it h)))))))

(a/theorem cinv-wake-q [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (qsinv cells) (cinv cells) (cinv (sys-wake cells k)))
  (intros hs hq hc)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-wake hu]) (exact hc))
  (case [false]
    (simp only [sys-wake hu])
    (exact (cinv-world-q cells k (wake-cell (cells k)) hc (rfl) (rfl) (rfl) (rfl)
             (fn [hl :- (= (:live (cells k)) true)]
               (wqc-of (cells k) _ (qsinv-live cells k hq hl) (rel-wake-all (:dormant (cells k)) (:world (cells k)) (sinv-live cells k hs hl))
                 (fn [h :- (= (qh (:world (cells k))) true)] (qid-wake-all (:dormant (cells k)) (:world (cells k)) h))))))))
(a/theorem cinv-skip [cells :- (=> Nat Cell), k :- Nat] (=> (cinv cells) (cinv (sys-skip cells k)))
  (intro hc)
  (simp only [sys-skip])
  (exact (cinv-world-q cells k (skip-cell (cells k)) hc (rfl) (rfl) (rfl) (rfl)
           (fn [hl :- (= (:live (cells k)) true)]
             (And.intro (fn [r :- (= (:released (:world (cells k))) true)] r)
                        (fn [hu :- (= (:unborn (cells k)) false), q :- (= (world-quiet (:world (cells k))) true)] q))))))

(a/theorem cinv-resume-q [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, v :- Nat]
  (=> (sinv cells) (qsinv cells) (cinv cells) (cinv (sys-resume cells pubs p v)))
  (intros hs hq hc)
  (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-resume hpp]) (exact hc))
  (simp only [sys-resume hpp])
  (exact (cinv-world-q cells (:cell (pubs p)) (resume-cell (cells (:cell (pubs p))) (:res (pubs p)) v) hc (rfl) (rfl) (rfl) (rfl)
           (fn [hl :- (= (:live (cells (:cell (pubs p)))) true)]
             (wqc-of (cells (:cell (pubs p))) _ (qsinv-live cells (:cell (pubs p)) hq hl)
               (rel-fire-ack (:world (cells (:cell (pubs p)))) (:res (pubs p)) res-ok v (sinv-live cells (:cell (pubs p)) hs hl))
               (fn [h :- (= (qh (:world (cells (:cell (pubs p))))) true)] (qid-fire-ack (:world (cells (:cell (pubs p)))) (:res (pubs p)) res-ok v h)))))))

(a/theorem cinv-merge-q [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (sinv cells) (qsinv cells) (cinv cells) (cinv (sys-merge cells k m rv)))
  (intros hs hq hc)
  (simp only [sys-merge])
  (exact (cinv-world-q cells k (merge-cell (cells k) (merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m))) hc (rfl) (rfl) (rfl) (rfl)
           (fn [hl :- (= (:live (cells k)) true)]
             (wqc-of (cells k) _ (qsinv-live cells k hq hl) (rel-merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m) (sinv-live cells k hs hl))
               (fn [h :- (= (qh (:world (cells k))) true)] (qid-merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m) h)))))))

(a/theorem cinv-publish-q [cells :- (=> Nat Cell), k :- Nat, st :- Nat, kont :- Nat, fresh :- Nat]
  (=> (sinv cells) (qsinv cells) (cinv cells) (cinv (sys-publish cells k st kont fresh)))
  (intros hs hq hc) (simp only [sys-publish]) (exact (cinv-step-q cells k _ hs hq hc)))

(a/theorem cinv-abandon-q [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat]
  (=> (sinv cells) (qsinv cells) (cinv cells) (cinv (sys-abandon cells pubs p)))
  (intros hs hq hc)
  (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-abandon hpp]) (exact hc))
  (case [true] (simp only [sys-abandon hpp]) (exact (cinv-step-q cells _ _ hs hq hc))))

;; ---- qsinv and qpinv are system invariants
(a/theorem qsinv-init [cells :- (=> Nat Cell)]
  (=> (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (:world (cells k)) empty-world))) (qsinv cells))
  (intro h0) (simp only [qsinv]) (intros k hl) (simp only [cq (h0 k hl) quiet-world-inv-empty Bool.or_true]))
(a/theorem qpinv-none [pubs :- (=> Nat Pub)] (=> (forall [p :- Nat] (= (:live (pubs p)) false)) (qpinv pubs))
  (intro h) (simp only [qpinv]) (intros p hl) (rw [(h p)] at hl) (cases hl))

(a/theorem qsinv-step [cells :- (=> Nat Cell), k :- Nat, it :- Item]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-step cells k it)))
  (intros hs hq)
  (simp only [sys-step])
  (apply (qsinv-put cells k (cell-step (cells k) it) hq))
  (intro hl) (simp only [cell-step] at hl)
  (exact (cq-trans (cells k) (cell-step (cells k) it) (rfl)
           (fn [r :- (= (:released (:world (cells k))) true)] (rel-cstep (:sealed (cells k)) (:world (cells k)) it (sinv-live cells k hs hl) r))
           (fn [q :- (= (quiet-world-inv (:world (cells k))) true)] (quiet-world-inv-cstep (:sealed (cells k)) (:world (cells k)) it q)) (qsinv-live cells k hq hl))))

(a/theorem qsinv-wake [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-wake cells k)))
  (intros hs hq)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-wake hu]) (exact hq))
  (case [false]
    (simp only [sys-wake hu])
    (apply (qsinv-put cells k (wake-cell (cells k)) hq))
    (intro hl) (simp only [wake-cell] at hl)
    (exact (cq-trans (cells k) (wake-cell (cells k)) (rfl)
             (fn [r :- (= (:released (:world (cells k))) true)] (rel-wake-all (:dormant (cells k)) (:world (cells k)) (sinv-live cells k hs hl) r))
             (fn [q :- (= (quiet-world-inv (:world (cells k))) true)] (quiet-world-inv-wake-all (:dormant (cells k)) (:world (cells k)) q)) (qsinv-live cells k hq hl)))))
(a/theorem qsinv-skip [cells :- (=> Nat Cell), k :- Nat] (=> (qsinv cells) (qsinv (sys-skip cells k)))
  (intro hq)
  (simp only [sys-skip])
  (apply (qsinv-put cells k (skip-cell (cells k)) hq))
  (intro hl) (simp only [skip-cell] at hl)
  (exact (cq-trans (cells k) (skip-cell (cells k)) (rfl)
           (fn [r :- (= (:released (:world (cells k))) true)] r)
           (fn [q :- (= (quiet-world-inv (:world (cells k))) true)] (quiet-world-inv-skip (:world (cells k)) q)) (qsinv-live cells k hq hl))))

(a/theorem qsinv-resume [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, v :- Nat]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-resume cells pubs p v)))
  (intros hs hq)
  (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-resume hpp]) (exact hq))
  (simp only [sys-resume hpp])
  (apply (qsinv-put cells (:cell (pubs p)) (resume-cell (cells (:cell (pubs p))) (:res (pubs p)) v) hq))
  (intro hl) (simp only [resume-cell] at hl)
  (exact (cq-trans (cells (:cell (pubs p))) (resume-cell (cells (:cell (pubs p))) (:res (pubs p)) v) (rfl)
           (fn [r :- (= (:released (:world (cells (:cell (pubs p))))) true)]
             (rel-fire-ack (:world (cells (:cell (pubs p)))) (:res (pubs p)) res-ok v (sinv-live cells (:cell (pubs p)) hs hl) r))
           (fn [q :- (= (quiet-world-inv (:world (cells (:cell (pubs p))))) true)] (quiet-world-inv-fire-ack (:world (cells (:cell (pubs p)))) (:res (pubs p)) res-ok v q))
           (qsinv-live cells (:cell (pubs p)) hq hl))))

(a/theorem qsinv-merge [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-merge cells k m rv)))
  (intros hs hq)
  (simp only [sys-merge])
  (apply (qsinv-put cells k (merge-cell (cells k) (merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m))) hq))
  (intro hl) (simp only [merge-cell] at hl)
  (exact (cq-trans (cells k) (merge-cell (cells k) (merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m))) (rfl)
           (fn [r :- (= (:released (:world (cells k))) true)] (rel-merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m) (sinv-live cells k hs hl) r))
           (fn [q :- (= (quiet-world-inv (:world (cells k))) true)] (quiet-world-inv-merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m) q)) (qsinv-live cells k hq hl))))

(a/theorem qsinv-publish [cells :- (=> Nat Cell), k :- Nat, st :- Nat, kont :- Nat, fresh :- Nat]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-publish cells k st kont fresh)))
  (intros hs hq) (simp only [sys-publish]) (exact (qsinv-step cells k _ hs hq)))
(a/theorem qsinv-abandon [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-abandon cells pubs p)))
  (intros hs hq)
  (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-abandon hpp]) (exact hq))
  (case [true] (simp only [sys-abandon hpp]) (exact (qsinv-step cells _ _ hs hq))))

(a/theorem qsinv-accept [cells :- (=> Nat Cell), k :- Nat, m :- Nat]
  (=> (qsinv cells) (qsinv (sys-accept cells k m)))
  (intro hq)
  (cases hc (:complete (cells k)))
  (case [true] (simp only [sys-accept hc]) (exact hq))
  (case [false]
    (simp only [sys-accept hc])
    (apply (qsinv-put cells k (accept-cell (cells k) m) hq))
    (intro hl) (simp only [accept-cell] at hl) (simp only [cq accept-cell]) (exact (qsinv-live cells k hq hl))))
(a/theorem qsinv-complete [cells :- (=> Nat Cell), k :- Nat]
  (=> (qsinv cells) (qsinv (sys-complete cells k)))
  (intro hq)
  (cases hr (complete-ready cells k))
  (case [false] (simp only [sys-complete hr]) (exact hq))
  (case [true]
    (simp only [sys-complete hr])
    (apply (qsinv-put cells k (complete-cell (cells k)) hq))
    (intro hl) (simp only [complete-cell] at hl) (simp only [cq complete-cell]) (exact (qsinv-live cells k hq hl))))
(a/theorem qsinv-drop [cells :- (=> Nat Cell), k :- Nat]
  (=> (qsinv cells) (qsinv (sys-drop cells k)))
  (intro hq) (simp only [sys-drop])
  (apply (qsinv-put cells k (drop-cell (cells k)) hq))
  (intro hl) (simp only [drop-cell] at hl) (cases hl))
(a/theorem qsinv-idle-release [cells :- (=> Nat Cell), m :- Nat]
  (=> (qsinv cells) (qsinv (sys-idle-release cells m)))
  (intro hq)
  (cases hi (idle-cell (cells m)))
  (case [false] (simp only [sys-idle-release hi]) (exact hq))
  (case [true] (simp only [sys-idle-release hi]) (exact (qsinv-drop cells m hq))))
;; E4: the released unborn instance is the first disjunct of cq
(a/theorem qsinv-release-unborn [cells :- (=> Nat Cell), k :- Nat]
  (=> (qsinv cells) (qsinv (sys-release-unborn cells k)))
  (intro hq)
  (cases hg (Bool.and (:unborn (cells k)) (Bool.not (:released (:world (cells k))))))
  (case [false] (simp only [sys-release-unborn hg]) (exact hq))
  (case [true]
    (simp only [sys-release-unborn hg])
    (simp only [Bool.and_eq_true] at hg)
    (apply (qsinv-put cells k (release-unborn-cell (cells k)) hq))
    (intro hl)
    (have e (= (:released (release-unborn (:world (cells k)))) true)) (simp only [release-unborn set-released])
    (simp only [cq release-unborn-cell (And.left hg) e Bool.and_self Bool.true_or])))
;; activation: the instance is not released (act-ok), so it holds quiet-world-inv; it is born after
(a/theorem qsinv-activate [cells :- (=> Nat Cell), m :- Nat, v :- Nat]
  (=> (qsinv cells) (qsinv (sys-activate cells m v)))
  (intro hq)
  (cases hg (act-ok (cells m)))
  (case [false] (simp only [sys-activate hg]) (exact hq))
  (case [true]
    (simp only [sys-activate hg])
    (simp only [act-ok Bool.and_eq_true] at hg)
    (have nr := (bnot-true _ (And.right (And.right hg))))
    (apply (qsinv-put cells m (act-cell (cells m) v) hq))
    (intro hl) (simp only [act-cell] at hl)
    (have c := (qsinv-live cells m hq hl))
    (simp only [cq nr Bool.and_false Bool.false_or] at c)
    (simp only [cq act-cell act-world Bool.false_and Bool.false_or])
    (exact (quiet-world-inv-wake-all (:dormant (cells m)) _ (quiet-world-inv-inherit-world _ 0 (quiet-world-inv-fire-ack (:world (cells m)) (:pending (cells m)) res-ok v c))))))
;; a fork (value copy) or a fork effect: refused from an unborn cell (the guard), so the source is
;; born and its cq is quiet-world-inv (`cq-born`)
(a/theorem qsinv-fork [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner :- Nat, mergeable :- Bool]
  (=> (qsinv cells) (= (:live (cells k)) true) (qsinv (sys-fork cells k m owner mergeable)))
  (intros hq hlk)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork hu]) (exact hq))
  (case [false]
    (simp only [sys-fork hu])
    (apply (qsinv-put cells m (fork-cell (cells k) k owner mergeable) hq))
    (intro hl)
    (have c := (cq-born (cells k) (qsinv-live cells k hq hlk) hu))
    (simp only [cq fork-cell (quiet-world-inv-derive-world _ 0 c) Bool.false_and Bool.false_or])))
(a/theorem qsinv-fork-effect [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (qsinv cells) (= (:live (cells k)) true) (qsinv (sys-fork-effect cells k m st kont v)))
  (intros hq hlk)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork-effect hu]) (exact hq))
  (case [false]
    (simp only [sys-fork-effect hu])
    (apply (qsinv-put cells m (fork-effect-cell (cells k) k st kont v) hq))
    (intro hl)
    (have c := (cq-born (cells k) (qsinv-live cells k hq hlk) hu))
    (simp only [cq fork-effect-cell fork-effect-child Bool.false_and Bool.false_or])
    (exact (quiet-world-inv-derive-world _ 0 (quiet-world-inv-fork-effect-world (:world (cells k)) st kont v c)))))
(a/theorem qsinv-instantiate [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (qsinv cells) (qpinv pubs) (= (:live (pubs p)) true) (qsinv (sys-instantiate cells pubs p m owner)))
  (intros hq hp hlp)
  (simp only [qpinv] at hp)
  (simp only [sys-instantiate])
  (apply (qsinv-put cells m (inst-cell (pubs p) owner) hq))
  (intro hl)
  (have hb := (hp p hlp))
  (cases hr (:released (:basis (pubs p))))
  (case [false]
    (simp only [hr Bool.false_or] at hb)
    (simp only [cq inst-cell inst-world (quiet-world-inv-derive-world _ _ hb) Bool.or_true]))
  (case [true] (simp only [cq inst-cell inst-world (derive-world-released _ _ hr) hr Bool.true_and Bool.true_or])))
(a/theorem qpinv-publish [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), k :- Nat, p :- Nat, st :- Nat, kont :- Nat, fresh :- Nat]
  (=> (sinv cells) (qsinv cells) (= (:live (cells k)) true) (qpinv pubs) (qpinv (pubs-publish cells pubs k p st kont fresh)))
  (intros hs hq hlk hp)
  (cases ha (:accepted (world-step (:world (cells k)) (publish-item st kont fresh))))
  (case [false] (simp only [pubs-publish ha]) (exact hp))
  (case [true]
    (simp only [qpinv] at hp) (simp only [qpinv])
    (intros q hl)
    (cases hqp (Nat.beq q p))
    (case [false]
      (simp only [pubs-publish ha fupd hqp] at hl) (simp only [pubs-publish ha fupd hqp]) (exact (hp q hl)))
    (case [true]
      (have e (= q p)) (exact (Nat.eq_of_beq_eq_true hqp))
      (rw [e]) (simp only [pubs-publish ha fupd-same])
      (have c := (qsinv-live cells k hq hlk))
      (simp only [cq Bool.or_eq_true Bool.and_eq_true] at c)
      (cases c)
      (case [inl a]
        (simp only [(rel-step (:world (cells k)) (publish-item st kont fresh) (sinv-live cells k hs hlk) (And.right a)) Bool.true_or]))
      (case [inr b]
        (simp only [(step-quiet-world-inv (:world (cells k)) (publish-item st kont fresh) b) Bool.or_true])))))
(a/theorem qpinv-dispose [pubs :- (=> Nat Pub), p :- Nat]
  (=> (qpinv pubs) (qpinv (pubs-dispose pubs p)))
  (intro hp)
  (simp only [qpinv] at hp) (simp only [qpinv])
  (intros q hl)
  (cases hqp (Nat.beq q p))
  (case [false] (simp only [pubs-dispose fupd hqp] at hl) (simp only [pubs-dispose fupd hqp]) (exact (hp q hl)))
  (case [true]
    (have e (= q p)) (exact (Nat.eq_of_beq_eq_true hqp))
    (rw [e] at hl) (simp only [pubs-dispose fupd-same] at hl) (simp at hl)))


;; ===========================================================================
;; C1c stage A, the proof stage: host joins (Z#70, questions 10, 12, 14)
;; ===========================================================================
;;   jinv       every live cell: complete -> no pending join; join ids distinct and below the number admitted;
;;              targets are not 0. Kept by every system operation (`jinv-*`), from `jinv-init`.
;;   delivery   after sys-deliver every pending join's target is incomplete (`deliver-pending`).
;;   frames     sys-join / sys-deliver / sys-withdraw keep sinv, cinv, qsinv (the world is untouched; qpinv reads
;;              only publications, which they do not touch).
;;   once       a join that is not pending stays in the list as it is through sys-deliver, sys-withdraw,
;;              sys-complete and sys-join (`once-*`), and join ids are distinct (jinv), so it is delivered at
;;              most once and a withdrawn join never (`final-stays`).
;;   Q10/Q14    a complete born cell has every task (id /= 0) and every non-root scope complete
;;              (`complete-born-ledger`); at a born cell's completion every join is delivered already by
;;              sys-deliver, so abandonment (`complete-cell`) changes no join (`born-complete-delivered`,
;;              `born-abandon-none`): abandonment is only ever needed for an unborn instance.

(a/theorem sx-not-intro [b :- Bool] (=> (= b false) (= (Bool.not b) true)) (intro h) (rw [h]))
(a/theorem sx-not-of [b :- Bool] (=> (= (Bool.not b) true) (= b false)) (intro h) (cases b) (rfl) (simp at h))
(a/defn jnp [j :- Join] Bool (Bool.not (jpend j)))
(a/defn jids [js :- (List Join)] (List Nat) (tbl-ids join-id js))
(a/defn jl-one [n :- Nat, j :- Join] Bool (Bool.and (Nat.blt (:id j) n) (Nat.blt 0 (:target j))))
(a/defn jl-ok [js :- (List Join)] Bool (Bool.and (nat-nodup (jids js)) (tbl-all (jl-one (List.length js)) js)))
(a/defn jok [c :- Cell] Bool (Bool.and (Bool.or (Bool.not (:complete c)) (tbl-all jnp (:joins c))) (jl-ok (:joins c))))
(a/defn jinv [cells :- (=> Nat Cell)] Prop (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (jok (cells k)) true))))

(a/theorem jinv-live [cells :- (=> Nat Cell), k :- Nat] (=> (jinv cells) (= (:live (cells k)) true) (= (jok (cells k)) true))
  (intros h hl) (simp only [jinv] at h) (exact (h k hl)))
(a/theorem jinv-put [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (jinv cells) (=> (= (:live c2) true) (= (jok c2) true)) (jinv (fupd cells k c2)))
  (intros hs hc)
  (simp only [jinv] at hs) (simp only [jinv])
  (intros j hl)
  (cases hjk (Nat.beq j k))
  (case [false] (simp only [fupd hjk] at hl) (simp only [fupd hjk]) (exact (hs j hl)))
  (case [true]
    (have e (= j k)) (exact (Nat.eq_of_beq_eq_true hjk))
    (rw [e] at hl) (rw [e]) (simp only [fupd-same] at hl) (simp only [fupd-same]) (exact (hc hl))))
(a/theorem jinv-same [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (jinv cells) (= (:live c2) (:live (cells k))) (= (:complete c2) (:complete (cells k))) (= (:joins c2) (:joins (cells k)))
      (jinv (fupd cells k c2)))
  (intros h hl hc hj)
  (apply (jinv-put cells k c2 h))
  (intro l2) (rw [hl] at l2)
  (have o := (jinv-live cells k h l2))
  (simp only [jok hc hj]) (simp only [jok] at o) (exact o))
(a/theorem jok-nil [c :- Cell] (=> (= (:joins c) (List.nil Join)) (= (jok c) true))
  (intro h) (simp only [jok jl-ok jids h tbl-ids tbl-all nat-nodup Bool.or_true Bool.and_self]))
(a/theorem jinv-init [cells :- (=> Nat Cell)]
  (=> (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (:joins (cells k)) (List.nil Join)))) (jinv cells))
  (intro h0) (simp only [jinv]) (intros k hl) (exact (jok-nil (cells k) (h0 k hl))))

;; ---- the join list transformers
(a/theorem jmap-len [f :- (=> Join Join), js :- (List Join)] (= (List.length (joins-map f js)) (List.length js))
  (induction js) (case [nil] (simp only [joins-map List.length])) (case [cons h t ih] (simp only [joins-map List.length ih])))
(a/theorem jmap-ids [f :- (=> Join Join), hf :- (forall [j :- Join] (= (:id (f j)) (:id j))), js :- (List Join)]
  (= (jids (joins-map f js)) (jids js))
  (induction js)
  (case [nil] (simp only [joins-map jids tbl-ids]))
  (case [cons h t ih] (simp only [jids] at ih) (simp only [joins-map jids tbl-ids join-id (hf h) ih])))
(a/theorem jmap-all [f :- (=> Join Join), P :- (=> Join Bool), Q :- (=> Join Bool),
                     hpq :- (forall [j :- Join] (=> (= (P j) true) (= (Q (f j)) true))), js :- (List Join)]
  (=> (= (tbl-all P js) true) (= (tbl-all Q (joins-map f js)) true))
  (induction js)
  (case [nil] (intro h) (simp only [joins-map tbl-all]))
  (case [cons h t ih]
    (intro hp) (simp only [tbl-all Bool.and_eq_true] at hp)
    (simp only [joins-map tbl-all (hpq h (And.left hp)) (ih (And.right hp)) Bool.and_self])))
(a/theorem jl-ok-map [f :- (=> Join Join), hid :- (forall [j :- Join] (= (:id (f j)) (:id j))),
                      htg :- (forall [j :- Join] (= (:target (f j)) (:target j))), js :- (List Join)]
  (=> (= (jl-ok js) true) (= (jl-ok (joins-map f js)) true))
  (intro h)
  (simp only [jl-ok Bool.and_eq_true] at h)
  (simp only [jl-ok (jmap-ids f hid js) (jmap-len f js) (And.left h) Bool.true_and])
  (apply (jmap-all f (jl-one (List.length js)) (jl-one (List.length js)) _ js (And.right h)))
  (intros j q) (simp only [jl-one (hid j) (htg j)]) (simp only [jl-one] at q) (exact q))

(a/theorem hj-done-id [j :- Join] (= (:id (hj-done j)) (:id j)) (cases hp (jpend j)) (all_goals (simp only [hj-done hp])))
(a/theorem hj-done-tg [j :- Join] (= (:target (hj-done j)) (:target j)) (cases hp (jpend j)) (all_goals (simp only [hj-done hp])))
(a/theorem hj-drop-id [j :- Join] (= (join-id (hj-drop j)) (join-id j)) (cases hp (jpend j)) (all_goals (simp only [hj-drop join-id hp])))
(a/theorem hj-drop-tg [j :- Join] (= (:target (hj-drop j)) (:target j)) (cases hp (jpend j)) (all_goals (simp only [hj-drop hp])))
(a/theorem hj-due-id [w :- World, j :- Join] (= (:id (hj-due w j)) (:id j))
  (cases ht (task-complete w (:target j))) (all_goals (simp only [hj-due ht hj-done-id])))
(a/theorem hj-due-tg [w :- World, j :- Join] (= (:target (hj-due w j)) (:target j))
  (cases ht (task-complete w (:target j))) (all_goals (simp only [hj-due ht hj-done-tg])))
(a/theorem done-np [j :- Join] (= (jnp (hj-done j)) true)
  (cases hp (jpend j))
  (case [true] (simp only [hj-done hp]) (try (rfl)))
  (case [false] (simp only [hj-done hp]) (simp only [jnp hp Bool.not_false])))
(a/theorem done-fix [j :- Join] (=> (= (jpend j) false) (= (hj-done j) j)) (intro hp) (simp only [hj-done hp]))
(a/theorem drop-fix [j :- Join] (=> (= (jpend j) false) (= (hj-drop j) j)) (intro hp) (simp only [hj-drop hp]))
(a/theorem due-fix [w :- World, j :- Join] (=> (= (jpend j) false) (= (hj-due w j) j))
  (intro hp) (cases ht (task-complete w (:target j))) (all_goals (simp only [hj-due ht (done-fix j hp)])))
(a/theorem np-of [j :- Join] (=> (= (jnp j) true) (= (jpend j) false))
  (intro h) (cases hp (jpend j)) (rfl) (simp only [jnp hp Bool.not_true] at h) (cases h))
(a/theorem jall-done [js :- (List Join)] (= (tbl-all jnp (joins-map hj-done js)) true)
  (induction js) (case [nil] (simp only [joins-map tbl-all])) (case [cons h t ih] (simp only [joins-map tbl-all done-np ih Bool.and_self])))
(a/theorem upd-len [A :- Type, idf :- (=> A Nat), x :- Nat, f :- (=> A A), xs :- (List A)] (= (List.length (tbl-upd idf x f xs)) (List.length xs))
  (induction xs)
  (case [nil] (simp only [tbl-upd List.length]))
  (case [cons h t ih] (cases hx (Nat.beq (idf h) x)) (all_goals (simp only [tbl-upd hx List.length ih]))))
(a/theorem lt-mem [n :- Nat, js :- (List Join)] (=> (= (tbl-all (jl-one n) js) true) (= (nat-mem n (jids js)) false))
  (induction js)
  (case [nil] (intro h) (simp only [jids tbl-ids nat-mem]))
  (case [cons h t ih]
    (intro hp) (simp only [tbl-all jl-one Bool.and_eq_true Nat.blt_eq] at hp)
    (have hb (= (Nat.beq (:id h) n) false))
    (cases e (Nat.beq (:id h) n)) (rfl) (have e2 := (Nat.eq_of_beq_eq_true e)) (have l := (And.left (And.left hp))) (omega)
    (have i := (ih (tbl-all-mono Join _ _ (fn [j :- Join, q :- (= (jl-one n j) true)] q) t (And.right hp))))
    (simp only [jids] at i)
    (simp only [jids tbl-ids nat-mem join-id hb i])))
(a/theorem jl-one-up [n :- Nat, j :- Join] (=> (= (jl-one n j) true) (= (jl-one (+ n 1) j) true))
  (intro h) (simp only [jl-one Bool.and_eq_true Nat.blt_eq] at h) (simp only [jl-one Bool.and_eq_true Nat.blt_eq])
  (have l := (And.left h)) (have l2 (< (:id j) (+ n 1))) (omega) (exact (And.intro l2 (And.right h))))

;; ---- jinv through every system operation
(a/theorem jinv-join [cells :- (=> Nat Cell), k :- Nat, t :- TaskHandle] (=> (jinv cells) (jinv (sys-join cells k t)))
  (intro h)
  (cases hj (join-ok (cells k) k t))
  (case [false] (simp only [sys-join hj]) (exact h))
  (case [true]
    (simp only [sys-join hj])
    (apply (jinv-put cells k _ h))
    (intro hl)
    (have hl0 (= (:live (cells k)) true)) (exact hl)
    (have o := (jinv-live cells k h hl0))
    (simp only [jok jl-ok Bool.and_eq_true] at o)
    (have ht (= (Nat.blt 0 (:task t)) true))
    (simp only [join-ok Bool.and_eq_true Nat.blt_eq root-scope-id] at hj)
    (simp only [Nat.blt_eq])
    (have hmin := (And.left (And.right hj))) (omega)
    (have nm := (lt-mem (List.length (:joins (cells k))) (:joins (cells k)) (And.right (And.right o))))
    (have a1 (= (jl-ok (List.cons Join (join-new (cells k) (:task t)) (:joins (cells k)))) true))
    (simp only [jl-ok jids tbl-ids nat-nodup tbl-all List.length join-id join-new Bool.and_eq_true])
    (simp only [jids] at nm)
    (apply And.intro)
    (exact (And.intro (sx-not-intro _ nm) (And.left (And.right o))))
    (apply And.intro)
    (simp only [jl-one ht Nat.blt_eq Bool.and_true]) (try (omega))
    (exact (tbl-all-mono Join _ _ (jl-one-up (List.length (:joins (cells k)))) _ (And.right (And.right o))))
    (have a0 (= (Bool.or (Bool.not (:complete (cells k))) (tbl-all jnp (List.cons Join (join-new (cells k) (:task t)) (:joins (cells k))))) true))
    (cases hc (:complete (cells k)))
    (case [false] (simp only [Bool.not_false Bool.true_or]))
    (case [true]
      (have a2 := (And.left o)) (simp only [hc Bool.not_true Bool.false_or] at a2)
      (simp only [tbl-all jnp join-new hc Bool.true_or jpend js-delivered js-pending a2 Bool.not_true Bool.false_or Bool.and_true])
      (try (rfl)))
    (simp only [jok join-cell a0 a1 Bool.and_self])))
(a/theorem jinv-deliver [cells :- (=> Nat Cell), k :- Nat] (=> (jinv cells) (jinv (sys-deliver cells k)))
  (intro h)
  (simp only [sys-deliver])
  (apply (jinv-put cells k _ h))
  (intro hl)
  (have hl0 (= (:live (cells k)) true)) (exact hl)
  (have o := (jinv-live cells k h hl0))
  (simp only [jok Bool.and_eq_true] at o)
  (cases hc (:complete (cells k)))
  (case [true]
    (simp only [jok deliver-cell hc jall-done Bool.not_true Bool.false_or Bool.true_and])
    (exact (jl-ok-map hj-done hj-done-id hj-done-tg _ (And.right o))))
  (case [false]
    (simp only [jok deliver-cell hc Bool.not_false Bool.true_or Bool.true_and])
    (exact (jl-ok-map (hj-due (:world (cells k))) (hj-due-id (:world (cells k))) (hj-due-tg (:world (cells k))) _ (And.right o)))))
(a/theorem jinv-withdraw [cells :- (=> Nat Cell), k :- Nat, x :- Nat] (=> (jinv cells) (jinv (sys-withdraw cells k x)))
  (intro h)
  (simp only [sys-withdraw])
  (apply (jinv-put cells k _ h))
  (intro hl)
  (have hl0 (= (:live (cells k)) true)) (exact hl)
  (have o := (jinv-live cells k h hl0))
  (simp only [jok jl-ok Bool.and_eq_true] at o)
  (have a0 (= (Bool.or (Bool.not (:complete (cells k))) (tbl-all jnp (tbl-upd join-id x hj-drop (:joins (cells k))))) true))
  (cases hc (:complete (cells k)))
  (case [false] (simp only [Bool.not_false Bool.true_or]))
  (case [true]
    (have a2 := (And.left o)) (simp only [hc Bool.not_true Bool.false_or] at a2)
    (simp only [Bool.not_true Bool.false_or])
    (apply (tbl-all-upd Join join-id x hj-drop jnp jnp _ _ _ a2))
    (intros j q e) (rw [(drop-fix j (np-of j q))]) (exact q)
    (intros j q e) (exact q))
  (have nd := (And.left (And.right o))) (simp only [jids] at nd)
  (have a1 (= (jl-ok (tbl-upd join-id x hj-drop (:joins (cells k)))) true))
  (simp only [jl-ok jids (tbl-ids-upd Join join-id x hj-drop hj-drop-id (:joins (cells k))) (upd-len Join join-id x hj-drop (:joins (cells k)))
              nd Bool.true_and])
  (apply (tbl-all-upd Join join-id x hj-drop (jl-one (List.length (:joins (cells k)))) (jl-one (List.length (:joins (cells k)))) _ _ _ (And.right (And.right o))))
  (intros j q e) (simp only [jl-one hj-drop-tg]) (have i := (hj-drop-id j)) (simp only [join-id] at i) (rw [i]) (simp only [jl-one] at q) (exact q)
  (intros j q e) (exact q)
  (simp only [jok withdraw-cell a0 a1 Bool.and_self]))
(a/theorem jinv-complete [cells :- (=> Nat Cell), k :- Nat] (=> (jinv cells) (jinv (sys-complete cells k)))
  (intro h)
  (cases hr (complete-ready cells k))
  (case [false] (simp only [sys-complete hr]) (exact h))
  (case [true]
    (simp only [sys-complete hr])
    (apply (jinv-put cells k _ h))
    (intro hl)
    (have hl0 (= (:live (cells k)) true)) (exact hl)
    (have o := (jinv-live cells k h hl0))
    (simp only [jok Bool.and_eq_true] at o)
    (simp only [jok complete-cell jall-done Bool.not_true Bool.false_or Bool.true_and])
    (exact (jl-ok-map hj-done hj-done-id hj-done-tg _ (And.right o)))))
(a/theorem jinv-step [cells :- (=> Nat Cell), k :- Nat, it :- Item] (=> (jinv cells) (jinv (sys-step cells k it)))
  (intro h) (simp only [sys-step]) (exact (jinv-same cells k (cell-step (cells k) it) h (rfl) (rfl) (rfl))))
(a/theorem jinv-publish [cells :- (=> Nat Cell), k :- Nat, st :- Nat, kont :- Nat, fresh :- Nat]
  (=> (jinv cells) (jinv (sys-publish cells k st kont fresh)))
  (intro h) (simp only [sys-publish]) (exact (jinv-step cells k _ h)))
(a/theorem jinv-abandon [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat] (=> (jinv cells) (jinv (sys-abandon cells pubs p)))
  (intro h)
  (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-abandon hpp]) (exact h))
  (case [true] (simp only [sys-abandon hpp]) (exact (jinv-step cells _ _ h))))
(a/theorem jinv-wake [cells :- (=> Nat Cell), k :- Nat] (=> (jinv cells) (jinv (sys-wake cells k)))
  (intro h)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-wake hu]) (exact h))
  (case [false] (simp only [sys-wake hu]) (exact (jinv-same cells k (wake-cell (cells k)) h (rfl) (rfl) (rfl)))))
(a/theorem jinv-skip [cells :- (=> Nat Cell), k :- Nat] (=> (jinv cells) (jinv (sys-skip cells k)))
  (intro h) (simp only [sys-skip]) (exact (jinv-same cells k (skip-cell (cells k)) h (rfl) (rfl) (rfl))))
(a/theorem jinv-accept [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (=> (jinv cells) (jinv (sys-accept cells k m)))
  (intro h)
  (cases hc (:complete (cells k)))
  (case [true] (simp only [sys-accept hc]) (exact h))
  (case [false] (simp only [sys-accept hc]) (exact (jinv-same cells k (accept-cell (cells k) m) h (rfl) (rfl) (rfl)))))
(a/theorem jinv-release-unborn [cells :- (=> Nat Cell), k :- Nat] (=> (jinv cells) (jinv (sys-release-unborn cells k)))
  (intro h)
  (cases hr (Bool.and (:unborn (cells k)) (Bool.not (:released (:world (cells k))))))
  (case [false] (simp only [sys-release-unborn hr]) (exact h))
  (case [true] (simp only [sys-release-unborn hr]) (exact (jinv-same cells k (release-unborn-cell (cells k)) h (rfl) (rfl) (rfl)))))
(a/theorem jinv-drop [cells :- (=> Nat Cell), k :- Nat] (=> (jinv cells) (jinv (sys-drop cells k)))
  (intro h) (simp only [sys-drop]) (apply (jinv-put cells k _ h)) (intro hl) (simp only [drop-cell] at hl) (cases hl))
(a/theorem jinv-idle-release [cells :- (=> Nat Cell), m :- Nat] (=> (jinv cells) (jinv (sys-idle-release cells m)))
  (intro h)
  (cases hi (idle-cell (cells m)))
  (case [false] (simp only [sys-idle-release hi]) (exact h))
  (case [true] (simp only [sys-idle-release hi]) (exact (jinv-drop cells m h))))
(a/theorem jinv-resume [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, v :- Nat] (=> (jinv cells) (jinv (sys-resume cells pubs p v)))
  (intro h)
  (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-resume hpp]) (exact h))
  (case [true] (simp only [sys-resume hpp]) (exact (jinv-same cells (:cell (pubs p)) (resume-cell (cells (:cell (pubs p))) (:res (pubs p)) v) h (rfl) (rfl) (rfl)))))
(a/theorem jinv-activate [cells :- (=> Nat Cell), m :- Nat, v :- Nat] (=> (jinv cells) (jinv (sys-activate cells m v)))
  (intro h)
  (cases ha (act-ok (cells m)))
  (case [false] (simp only [sys-activate ha]) (exact h))
  (case [true] (simp only [sys-activate ha]) (exact (jinv-same cells m (act-cell (cells m) v) h (rfl) (rfl) (rfl)))))
(a/theorem jinv-merge [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))] (=> (jinv cells) (jinv (sys-merge cells k m rv)))
  (intro h) (simp only [sys-merge]) (exact (jinv-same cells k (merge-cell (cells k) (merge-world (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m))) h (rfl) (rfl) (rfl))))
(a/theorem jinv-fork [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner :- Nat, mergeable :- Bool] (=> (jinv cells) (jinv (sys-fork cells k m owner mergeable)))
  (intro h)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork hu]) (exact h))
  (case [false] (simp only [sys-fork hu]) (apply (jinv-put cells m _ h)) (intro hl) (exact (jok-nil (fork-cell (cells k) k owner mergeable) (rfl)))))
(a/theorem jinv-fork-effect [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (jinv cells) (jinv (sys-fork-effect cells k m st kont v)))
  (intro h)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork-effect hu]) (exact h))
  (case [false] (simp only [sys-fork-effect hu]) (apply (jinv-put cells m _ h)) (intro hl) (exact (jok-nil (fork-effect-cell (cells k) k st kont v) (rfl)))))
(a/theorem jinv-instantiate [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (jinv cells) (jinv (sys-instantiate cells pubs p m owner)))
  (intro h) (simp only [sys-instantiate]) (apply (jinv-put cells m _ h)) (intro hl) (exact (jok-nil (inst-cell (pubs p) owner) (rfl))))

;; ---- delivery: after sys-deliver every pending join waits on an incomplete target
(a/defn jdp [w :- World, j :- Join] Bool (Bool.or (jnp j) (Bool.not (task-complete w (:target j)))))
(a/theorem due-jdp [w :- World, j :- Join] (= (jdp w (hj-due w j)) true)
  (cases ht (task-complete w (:target j)))
  (case [true] (simp only [jdp hj-due ht done-np Bool.true_or]))
  (case [false] (simp only [jdp hj-due ht Bool.not_false Bool.or_true])))
(a/theorem jall-of [f :- (=> Join Join), Q :- (=> Join Bool), hq :- (forall [j :- Join] (= (Q (f j)) true)), js :- (List Join)]
  (= (tbl-all Q (joins-map f js)) true)
  (induction js) (case [nil] (simp only [joins-map tbl-all])) (case [cons h t ih] (simp only [joins-map tbl-all (hq h) ih Bool.and_self])))
(a/theorem deliver-pending [cells :- (=> Nat Cell), k :- Nat, j :- Join]
  (=> (List.Mem j (:joins ((sys-deliver cells k) k))) (= (jpend j) true)
      (= (task-complete (:world (cells k)) (:target j)) false))
  (intros m hp)
  (simp only [sys-deliver fupd-same deliver-cell] at m)
  (cases hc (:complete (cells k)))
  (case [true]
    (simp only [hc] at m)
    (have a := (tbl-all-mem Join jnp j _ (jall-done (:joins (cells k))) m))
    (simp only [jnp hp Bool.not_true] at a) (cases a))
  (case [false]
    (simp only [hc] at m)
    (have a := (tbl-all-mem Join (jdp (:world (cells k))) j _ (jall-of (hj-due (:world (cells k))) _ (due-jdp (:world (cells k))) (:joins (cells k))) m))
    (simp only [jdp jnp hp Bool.not_true Bool.false_or] at a)
    (exact (sx-not-of _ a))))

;; ---- frames: the world and every flag but the joins are untouched
(a/theorem sinv-join [cells :- (=> Nat Cell), k :- Nat, t :- TaskHandle] (=> (sinv cells) (sinv (sys-join cells k t)))
  (intro h)
  (cases hj (join-ok (cells k) k t))
  (case [false] (simp only [sys-join hj]) (exact h))
  (case [true] (simp only [sys-join hj]) (exact (sinv-put cells k _ h (fn [hl :- (= (:live (join-cell (cells k) (:task t))) true)] (sinv-live-inv cells k h hl))))))
(a/theorem sinv-deliver [cells :- (=> Nat Cell), k :- Nat] (=> (sinv cells) (sinv (sys-deliver cells k)))
  (intro h) (simp only [sys-deliver]) (exact (sinv-put cells k _ h (fn [hl :- (= (:live (deliver-cell (cells k))) true)] (sinv-live-inv cells k h hl)))))
(a/theorem sinv-withdraw [cells :- (=> Nat Cell), k :- Nat, x :- Nat] (=> (sinv cells) (sinv (sys-withdraw cells k x)))
  (intro h) (simp only [sys-withdraw]) (exact (sinv-put cells k _ h (fn [hl :- (= (:live (withdraw-cell (cells k) x)) true)] (sinv-live-inv cells k h hl)))))
(a/theorem qsinv-join [cells :- (=> Nat Cell), k :- Nat, t :- TaskHandle] (=> (qsinv cells) (qsinv (sys-join cells k t)))
  (intro h)
  (cases hj (join-ok (cells k) k t))
  (case [false] (simp only [sys-join hj]) (exact h))
  (case [true] (simp only [sys-join hj]) (exact (qsinv-put cells k _ h (fn [hl :- (= (:live (join-cell (cells k) (:task t))) true)] (qsinv-live cells k h hl))))))
(a/theorem qsinv-deliver [cells :- (=> Nat Cell), k :- Nat] (=> (qsinv cells) (qsinv (sys-deliver cells k)))
  (intro h) (simp only [sys-deliver]) (exact (qsinv-put cells k _ h (fn [hl :- (= (:live (deliver-cell (cells k))) true)] (qsinv-live cells k h hl)))))
(a/theorem qsinv-withdraw [cells :- (=> Nat Cell), k :- Nat, x :- Nat] (=> (qsinv cells) (qsinv (sys-withdraw cells k x)))
  (intro h) (simp only [sys-withdraw]) (exact (qsinv-put cells k _ h (fn [hl :- (= (:live (withdraw-cell (cells k) x)) true)] (qsinv-live cells k h hl)))))
(a/theorem cinv-join [cells :- (=> Nat Cell), k :- Nat, t :- TaskHandle] (=> (cinv cells) (cinv (sys-join cells k t)))
  (intro h)
  (cases hj (join-ok (cells k) k t))
  (case [false] (simp only [sys-join hj]) (exact h))
  (case [true] (simp only [sys-join hj])
    (exact (cinv-world cells k (join-cell (cells k) (:task t)) h (rfl) (rfl) (rfl) (rfl) (fn [hl :- (= (:live (cells k)) true)] (wq-refl (:world (cells k))))))))
(a/theorem cinv-deliver [cells :- (=> Nat Cell), k :- Nat] (=> (cinv cells) (cinv (sys-deliver cells k)))
  (intro h) (simp only [sys-deliver])
  (exact (cinv-world cells k (deliver-cell (cells k)) h (rfl) (rfl) (rfl) (rfl) (fn [hl :- (= (:live (cells k)) true)] (wq-refl (:world (cells k)))))))
(a/theorem cinv-withdraw [cells :- (=> Nat Cell), k :- Nat, x :- Nat] (=> (cinv cells) (cinv (sys-withdraw cells k x)))
  (intro h) (simp only [sys-withdraw])
  (exact (cinv-world cells k (withdraw-cell (cells k) x) h (rfl) (rfl) (rfl) (rfl) (fn [hl :- (= (:live (cells k)) true)] (wq-refl (:world (cells k)))))))

;; ---- delivery at most once: a join that is not pending stays as it is, and join ids are distinct
(a/defn jkeep [js :- (List Join), js2 :- (List Join)] Prop
  (forall [j :- Join] (=> (List.Mem j js) (= (jpend j) false) (List.Mem j js2))))
(a/theorem jmem-cases [a :- Join, b :- Join, l :- (List Join), P :- Prop]
  (=> (List.Mem a (List.cons Join b l)) (=> (= a b) P) (=> (List.Mem a l) P) P)
  (intros m h1 h2)
  (cases m)
  (case [head] (exact (h1 (rfl))))
  (case [tail m2] (exact (h2 m2))))
(a/theorem map-keep [f :- (=> Join Join), hf :- (forall [j :- Join] (=> (= (jpend j) false) (= (f j) j))), js :- (List Join)]
  (jkeep js (joins-map f js))
  (simp only [jkeep])
  (induction js)
  (case [nil] (intros j m p) (cases m))
  (case [cons h t ih]
    (intros j m p)
    (apply (jmem-cases j h t _ m))
    (intro e) (rw [e] at p) (rw [e]) (simp only [joins-map (hf h p)]) (exact (List.Mem.head _))
    (intro m2) (simp only [joins-map]) (exact (List.Mem.tail _ (ih j m2 p)))))
(a/theorem upd-keep-head [x :- Nat, f :- (=> Join Join), hf :- (forall [j :- Join] (=> (= (jpend j) false) (= (f j) j))),
                          h :- Join, t :- (List Join)]
  (=> (= (jpend h) false) (List.Mem h (tbl-upd join-id x f (List.cons Join h t))))
  (intro p)
  (cases hx (Nat.beq (join-id h) x))
  (all_goals (simp only [tbl-upd hx (hf h p)]))
  (all_goals (exact (List.Mem.head _))))
(a/theorem upd-keep [x :- Nat, f :- (=> Join Join), hf :- (forall [j :- Join] (=> (= (jpend j) false) (= (f j) j))), js :- (List Join)]
  (jkeep js (tbl-upd join-id x f js))
  (simp only [jkeep])
  (induction js)
  (case [nil] (intros j m p) (cases m))
  (case [cons h t ih]
    (intros j m p)
    (apply (jmem-cases j h t _ m))
    (intro e) (rw [e] at p) (rw [e]) (exact (upd-keep-head x f hf h t p))
    (intro m2) (cases hx (Nat.beq (join-id h) x)) (all_goals (simp only [tbl-upd hx])) (all_goals (exact (List.Mem.tail _ (ih j m2 p))))))
(a/theorem once-deliver [cells :- (=> Nat Cell), k :- Nat] (jkeep (:joins (cells k)) (:joins ((sys-deliver cells k) k)))
  (simp only [sys-deliver fupd-same deliver-cell])
  (cases hc (:complete (cells k)))
  (case [true] (simp only [hc]) (exact (map-keep hj-done done-fix _)))
  (case [false] (simp only [hc]) (exact (map-keep (hj-due (:world (cells k))) (due-fix (:world (cells k))) _))))
(a/theorem once-withdraw [cells :- (=> Nat Cell), k :- Nat, x :- Nat] (jkeep (:joins (cells k)) (:joins ((sys-withdraw cells k x) k)))
  (simp only [sys-withdraw fupd-same withdraw-cell]) (exact (upd-keep x hj-drop drop-fix _)))
(a/theorem once-complete [cells :- (=> Nat Cell), k :- Nat] (jkeep (:joins (cells k)) (:joins ((sys-complete cells k) k)))
  (cases hr (complete-ready cells k))
  (case [false] (simp only [sys-complete hr jkeep]) (intros j m p) (exact m))
  (case [true] (simp only [sys-complete hr fupd-same complete-cell]) (exact (map-keep hj-done done-fix _))))
(a/theorem once-join [cells :- (=> Nat Cell), k :- Nat, t :- TaskHandle] (jkeep (:joins (cells k)) (:joins ((sys-join cells k t) k)))
  (cases hj (join-ok (cells k) k t))
  (case [false] (simp only [sys-join hj jkeep]) (intros j m p) (exact m))
  (case [true] (simp only [sys-join hj fupd-same join-cell jkeep]) (intros j m p) (exact (List.Mem.tail _ m))))
(a/theorem jmem-uniq [js :- (List Join), j :- Join, j2 :- Join]
  (=> (= (nat-nodup (jids js)) true) (List.Mem j js) (List.Mem j2 js) (= (:id j2) (:id j)) (= j2 j))
  (intros hn m m2 e)
  (cases hf (tbl-find join-id (:id j) js))
  (case [none]
    (have z := (tbl-find-none-has Join join-id (:id j) js hf))
    (have hh := (mem-ids-has Join join-id j js m))
    (rw [(nat-mem-ids Join join-id (join-id j) js)] at hh)
    (have hh2 (= (tbl-has join-id (:id j) js) true)) (exact hh)
    (rw [z] at hh2) (cases hh2))
  (case [some r]
    (have a := (find-uniq Join join-id js j r hn m hf))
    (have hf2 (= (tbl-find join-id (join-id j2) js) (Option.some Join r))) (simp only [join-id e]) (exact hf)
    (have b := (find-uniq Join join-id js j2 r hn m2 hf2))
    (rw [a b])))
;; Theorem: a join that is not pending (delivered or withdrawn) is the only join with its id after any of the
;; operations that change joins (the race's winner is final; no second delivery)
(a/theorem final-stays [js :- (List Join), js2 :- (List Join), j :- Join, j2 :- Join]
  (=> (jkeep js js2) (= (nat-nodup (jids js2)) true) (List.Mem j js) (= (jpend j) false)
      (List.Mem j2 js2) (= (:id j2) (:id j)) (= j2 j))
  (intros hk hn m p m2 e)
  (simp only [jkeep] at hk)
  (exact (jmem-uniq js2 j j2 hn (hk j m p) m2 e)))

;; ---- questions 10 and 14: a complete born cell
(a/theorem ready-born-quiet [cells :- (=> Nat Cell), k :- Nat]
  (=> (qsinv cells) (= (:live (cells k)) true) (= (:unborn (cells k)) false) (= (complete-ready cells k) true)
      (= (qh (:world (cells k))) true))
  (intros hq hl hu hr)
  (have qi := (cq-born (cells k) (qsinv-live cells k hq hl) hu))
  (simp only [complete-ready hu Bool.false_or Bool.and_eq_true] at hr)
  (apply (qh-of _ qi))
  (simp only [world-quiet (And.left hr) (And.left (And.right hr)) (no-markers-nil _ (And.right (And.right (And.right hr)))) Bool.and_self]))
;; Theorem (question 10): a complete born world has every task (id /= 0) and every non-root scope complete
(a/theorem complete-born-ledger [cells :- (=> Nat Cell), k :- Nat]
  (=> (qsinv cells) (cinv cells) (= (:live (cells k)) true) (= (:complete (cells k)) true) (= (:unborn (cells k)) false)
      (And (forall [t :- Nat] (=> (= (Nat.beq t 0) false) (= (task-complete (:world (cells k)) t) true)))
           (forall [s :- Nat] (=> (= (Nat.beq s root-scope-id) false) (= (scope-complete (:world (cells k)) s) true)))))
  (intros hq hc hl hk hu)
  (simp only [cinv] at hc)
  (have qh0 := (ready-born-quiet cells k hq hl hu (hc k hl hk)))
  (exact (And.intro (fn [t :- Nat, ht :- (= (Nat.beq t 0) false)] (quiet-task-complete _ t qh0 ht))
                    (fn [s :- Nat, hs :- (= (Nat.beq s root-scope-id) false)] (quiet-scope-complete _ s qh0 hs)))))
(a/theorem due-all-done [w :- World, js :- (List Join)]
  (=> (= (tbl-all (fn [j :- Join] (task-complete w (:target j))) js) true) (= (tbl-all jnp (joins-map (hj-due w) js)) true))
  (induction js)
  (case [nil] (intro h) (simp only [joins-map tbl-all]))
  (case [cons h t ih]
    (intro hp) (simp only [tbl-all Bool.and_eq_true] at hp)
    (simp only [joins-map tbl-all hj-due (And.left hp) done-np (ih (And.right hp)) Bool.and_self])))
;; Theorem (question 14): at a born cell's completion (complete-ready) every join target is complete, so after
;; sys-deliver nothing is pending
(a/theorem born-complete-delivered [cells :- (=> Nat Cell), k :- Nat]
  (=> (qsinv cells) (jinv cells) (= (:live (cells k)) true) (= (:unborn (cells k)) false) (= (complete-ready cells k) true)
      (= (tbl-all jnp (:joins ((sys-deliver cells k) k))) true))
  (intros hq hj hl hu hr)
  (have qh0 := (ready-born-quiet cells k hq hl hu hr))
  (have o := (jinv-live cells k hj hl))
  (simp only [jok jl-ok Bool.and_eq_true] at o)
  (have tc (= (tbl-all (fn [j :- Join] (task-complete (:world (cells k)) (:target j))) (:joins (cells k))) true))
  (apply (tbl-all-mono Join (jl-one (List.length (:joins (cells k)))) _ _ (:joins (cells k)) (And.right (And.right o))))
  (intros j q)
  (simp only [jl-one Bool.and_eq_true Nat.blt_eq] at q)
  (have t0 (= (Nat.beq (:target j) 0) false)) (cases e (Nat.beq (:target j) 0)) (rfl) (have e2 := (Nat.eq_of_beq_eq_true e)) (have l := (And.right q)) (omega)
  (exact (quiet-task-complete _ (:target j) qh0 t0))
  (simp only [sys-deliver fupd-same deliver-cell])
  (cases hc (:complete (cells k)))
  (case [true] (simp only [hc jall-done]))
  (case [false] (simp only [hc]) (exact (due-all-done _ _ tc))))
;; ... so the abandonment delivery of complete-cell changes no join of a born cell
(a/theorem all-np-fix [js :- (List Join)] (=> (= (tbl-all jnp js) true) (= (joins-map hj-done js) js))
  (induction js)
  (case [nil] (intro h) (simp only [joins-map]))
  (case [cons h t ih]
    (intro hp) (simp only [tbl-all Bool.and_eq_true] at hp)
    (simp only [joins-map (done-fix h (np-of h (And.left hp))) (ih (And.right hp))])))
(a/theorem born-abandon-none [cells :- (=> Nat Cell), k :- Nat]
  (=> (qsinv cells) (jinv cells) (= (:live (cells k)) true) (= (:unborn (cells k)) false) (= (complete-ready cells k) true)
      (= (:joins (complete-cell ((sys-deliver cells k) k))) (:joins ((sys-deliver cells k) k))))
  (intros hq hj hl hu hr)
  (simp only [complete-cell])
  (exact (all-np-fix _ (born-complete-delivered cells k hq hj hl hu hr))))

;; ---------------------------------------------------------------------------
;; C1c stage B, proof stage: the owned-fork operations at layer 2. They are layer-1 items (spindel.owned), so the
;; layer-1 facts (`hb-world`: chain-to-marks-waiting, quiet-world-inv and released kept) are those of every step: step-chain-to-marks-waiting, step-quiet-world-inv, step-released.

(a/defn hb-world [w :- World, w2 :- World] Prop
  (And (=> (= (chain-to-marks-waiting w) true) (= (chain-to-marks-waiting w2) true))
       (And (=> (= (quiet-world-inv w) true) (= (quiet-world-inv w2) true))
            (=> (= (chain-to-marks-waiting w) true) (= (:released w) true) (= (:released w2) true)))))
(a/theorem hb-step [w :- World, it :- Item] (hb-world w (:world (world-step w it)))
  (simp only [hb-world]) (apply And.intro)
  (intro h) (exact (step-chain-to-marks-waiting w it h))
  (apply And.intro)
  (intro h) (exact (step-quiet-world-inv w it h))
  (intros h r) (exact (step-released w it (chain-to-marks-waiting-implies-chain-start w h) r)))
(a/theorem hb-own [w :- World, s :- Nat, m :- Nat] (hb-world w (own-world w s m))
  (simp only [own-world]) (exact (hb-step w (Item.own s m))))
(a/theorem hb-owned-done [w :- World, s :- Nat, c :- Nat] (hb-world w (owned-done-world w s c))
  (simp only [owned-done-world]) (exact (hb-step w (Item.owned-done s c))))
(a/theorem hb-drain [w :- World, ids :- (List Nat)] (hb-world w (drain-world w ids))
  (simp only [drain-world]) (exact (hb-step w (Item.drain ids))))
;; the owned-fork operations are system steps with the items (sys-owned-done and sys-drain then maybe-complete!)
(a/theorem own-is-step [cells :- (=> Nat Cell), k :- Nat, s :- Nat, m :- Nat]
  (= (sys-own cells k s m) (sys-step cells k (Item.own s m)))
  (simp only [sys-own sys-step cell-step cstep seal-shut seal-item Bool.false_and Bool.and_false world-cell own-world]))
(a/theorem owned-done-is-step [cells :- (=> Nat Cell), k :- Nat, s :- Nat, c :- Nat]
  (= (sys-owned-done cells k s c) (sys-complete (sys-step cells k (Item.owned-done s c)) k))
  (simp only [sys-owned-done sys-step cell-step cstep seal-shut seal-item Bool.false_and Bool.and_false world-cell owned-done-world]))
(a/theorem hbw-chain-to-marks-waiting [w :- World, w2 :- World] (=> (hb-world w w2) (= (chain-to-marks-waiting w) true) (= (chain-to-marks-waiting w2) true))
  (intros h p) (simp only [hb-world] at h) (exact ((And.left h) p)))
(a/theorem hbw-quiet-world-inv [w :- World, w2 :- World] (=> (hb-world w w2) (= (quiet-world-inv w) true) (= (quiet-world-inv w2) true))
  (intros h p) (simp only [hb-world] at h) (exact ((And.left (And.right h)) p)))
(a/theorem hbw-released [w :- World, w2 :- World] (=> (hb-world w w2) (= (chain-to-marks-waiting w) true) (= (:released w) true) (= (:released w2) true))
  (intros h p r) (simp only [hb-world] at h) (exact ((And.right (And.right h)) p r)))

;; a quiet world (no marker) is left as it is
(a/theorem quiet-forks-nil [w :- World] (=> (= (world-quiet w) true) (= (forks-nil (:forks w)) true))
  (intro h) (simp only [world-quiet Bool.and_eq_true] at h) (exact (And.right (And.right h))))
(a/theorem quiet-released [w :- World] (=> (= (world-quiet w) true) (= (:released w) true))
  (intro h) (simp only [world-quiet Bool.and_eq_true] at h) (exact (And.left h)))

;; ---- sinv
(a/theorem inv-own [w :- World, s :- Nat, m :- Nat] (=> (= (inv w) true) (= (inv (own-world w s m)) true))
  (intro h) (simp only [own-world]) (exact (inv-step w (Item.own s m) h)))
(a/theorem inv-owned-done [w :- World, s :- Nat, c :- Nat] (=> (= (inv w) true) (= (inv (owned-done-world w s c)) true))
  (intro h) (simp only [owned-done-world]) (exact (inv-step w (Item.owned-done s c) h)))
(a/theorem inv-drain [w :- World, ids :- (List Nat)] (=> (= (inv w) true) (= (inv (drain-world w ids)) true))
  (intro h) (simp only [drain-world]) (exact (inv-step w (Item.drain ids) h)))
(a/theorem sinv-world-cell [cells :- (=> Nat Cell), k :- Nat, w2 :- World]
  (=> (sinv cells) (=> (= (:live (cells k)) true) (= (inv w2) true)) (sinv (fupd cells k (world-cell (cells k) w2))))
  (intros hs hw)
  (apply (sinv-put cells k (world-cell (cells k) w2) hs))
  (intro hl) (simp only [world-cell] at hl) (simp only [world-cell]) (exact (hw hl)))
(a/theorem sinv-own [cells :- (=> Nat Cell), k :- Nat, s :- Nat, m :- Nat]
  (=> (sinv cells) (sinv (sys-own cells k s m)))
  (intro hs) (simp only [sys-own])
  (exact (sinv-world-cell cells k _ hs (fn [hl :- (= (:live (cells k)) true)] (inv-own _ s m (sinv-live-inv cells k hs hl))))))
(a/theorem sinv-owned-done [cells :- (=> Nat Cell), k :- Nat, s :- Nat, c :- Nat]
  (=> (sinv cells) (sinv (sys-owned-done cells k s c)))
  (intro hs) (simp only [sys-owned-done])
  (exact (sinv-complete _ k (sinv-world-cell cells k _ hs
           (fn [hl :- (= (:live (cells k)) true)] (inv-owned-done _ s c (sinv-live-inv cells k hs hl)))))))
(a/theorem sinv-drain [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (sinv (sys-drain cells k)))
  (intro hs)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-drain hu]) (exact hs))
  (case [false]
    (simp only [sys-drain hu])
    (apply (sinv-complete _ k))
    (apply (sinv-put cells k (drain-cell (cells k)) hs))
    (intro hl) (simp only [drain-cell] at hl) (simp only [drain-cell])
    (exact (inv-drain _ (:norm (cells k)) (sinv-live-inv cells k hs hl)))))

;; ---- qsinv (with sinv: an unborn released cell's world stays released)
(a/theorem cq-world [c :- Cell, c2 :- Cell]
  (=> (= (chain-to-marks-waiting (:world c)) true) (= (cq c) true) (= (:unborn c2) (:unborn c)) (hb-world (:world c) (:world c2)) (= (cq c2) true))
  (intros hs hq hu hw)
  (simp only [cq Bool.or_eq_true Bool.and_eq_true] at hq)
  (simp only [cq Bool.or_eq_true Bool.and_eq_true hu])
  (cases hq)
  (case [inl a] (exact (Or.inl (And.intro (And.left a) (hbw-released _ _ hw hs (And.right a))))))
  (case [inr b] (exact (Or.inr (hbw-quiet-world-inv _ _ hw b)))))
(a/theorem qsinv-own [cells :- (=> Nat Cell), k :- Nat, s :- Nat, m :- Nat]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-own cells k s m)))
  (intros hs hq) (simp only [sys-own])
  (apply (qsinv-put cells k _ hq))
  (intro hl) (simp only [world-cell] at hl)
  (exact (cq-world (cells k) (world-cell (cells k) (own-world (:world (cells k)) s m)) (sinv-live cells k hs hl) (qsinv-live cells k hq hl) (rfl) (hb-own _ s m))))
(a/theorem qsinv-owned-done [cells :- (=> Nat Cell), k :- Nat, s :- Nat, c :- Nat]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-owned-done cells k s c)))
  (intros hs hq) (simp only [sys-owned-done])
  (apply (qsinv-complete _ k))
  (apply (qsinv-put cells k _ hq))
  (intro hl) (simp only [world-cell] at hl)
  (exact (cq-world (cells k) (world-cell (cells k) (owned-done-world (:world (cells k)) s c)) (sinv-live cells k hs hl) (qsinv-live cells k hq hl) (rfl) (hb-owned-done _ s c))))
(a/theorem qsinv-drain [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-drain cells k)))
  (intros hs hq)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-drain hu]) (exact hq))
  (case [false]
    (simp only [sys-drain hu])
    (apply (qsinv-complete _ k))
    (apply (qsinv-put cells k _ hq))
    (intro hl) (simp only [drain-cell] at hl)
    (exact (cq-world (cells k) (drain-cell (cells k)) (sinv-live cells k hs hl) (qsinv-live cells k hq hl) (rfl) (hb-drain _ (:norm (cells k)))))))

;; ---- cinv: own leaves a released world as it is; owned-done and the drain leave a world without markers (every
;; quiet world) as it is and keep a released one released (HB)
(a/theorem wq-own [w :- World, s :- Nat, m :- Nat] (wq w (own-world w s m))
  (simp only [wq]) (apply And.intro)
  (intro h) (rw [(own-released w s m h)]) (exact h)
  (intro h) (rw [(own-released w s m (quiet-released w h))]) (exact h))
(a/theorem wq-owned-done [w :- World, s :- Nat, c :- Nat] (=> (= (chain-to-marks-waiting w) true) (wq w (owned-done-world w s c)))
  (intro hp) (simp only [wq]) (apply And.intro)
  (intro h) (exact (hbw-released _ _ (hb-owned-done w s c) hp h))
  (intro h) (rw [(owned-done-none w s c (quiet-forks-nil w h))]) (exact h))
(a/theorem wq-drain [w :- World, ids :- (List Nat)] (=> (= (chain-to-marks-waiting w) true) (wq w (drain-world w ids)))
  (intro hp) (simp only [wq]) (apply And.intro)
  (intro h) (exact (hbw-released _ _ (hb-drain w ids) hp h))
  (intro h) (rw [(drain-none w ids (quiet-forks-nil w h))]) (exact h))
(a/theorem cinv-own [cells :- (=> Nat Cell), k :- Nat, s :- Nat, m :- Nat]
  (=> (cinv cells) (cinv (sys-own cells k s m)))
  (intro hc) (simp only [sys-own])
  (exact (cinv-world cells k (world-cell (cells k) (own-world (:world (cells k)) s m)) hc (rfl) (rfl) (rfl) (rfl) (fn [hl :- (= (:live (cells k)) true)] (wq-own (:world (cells k)) s m)))))
(a/theorem cinv-owned-done [cells :- (=> Nat Cell), k :- Nat, s :- Nat, c :- Nat]
  (=> (sinv cells) (cinv cells) (cinv (sys-owned-done cells k s c)))
  (intros hs hc) (simp only [sys-owned-done])
  (exact (cinv-complete _ k (cinv-world cells k (world-cell (cells k) (owned-done-world (:world (cells k)) s c)) hc (rfl) (rfl) (rfl) (rfl)
           (fn [hl :- (= (:live (cells k)) true)] (wq-owned-done (:world (cells k)) s c (sinv-live cells k hs hl)))))))
(a/theorem cinv-drain [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (cinv cells) (cinv (sys-drain cells k)))
  (intros hs hc)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-drain hu]) (exact hc))
  (case [false]
    (simp only [sys-drain hu])
    (exact (cinv-complete _ k (cinv-world cells k (drain-cell (cells k)) hc (rfl) (rfl) (rfl) (rfl)
             (fn [hl :- (= (:live (cells k)) true)] (wq-drain (:world (cells k)) (:norm (cells k)) (sinv-live cells k hs hl))))))))

;; ---- jinv
(a/theorem jinv-own [cells :- (=> Nat Cell), k :- Nat, s :- Nat, m :- Nat] (=> (jinv cells) (jinv (sys-own cells k s m)))
  (intro h) (simp only [sys-own]) (exact (jinv-same cells k (world-cell (cells k) (own-world (:world (cells k)) s m)) h (rfl) (rfl) (rfl))))
(a/theorem jinv-owned-done [cells :- (=> Nat Cell), k :- Nat, s :- Nat, c :- Nat] (=> (jinv cells) (jinv (sys-owned-done cells k s c)))
  (intro h) (simp only [sys-owned-done]) (exact (jinv-complete _ k (jinv-same cells k (world-cell (cells k) (owned-done-world (:world (cells k)) s c)) h (rfl) (rfl) (rfl)))))
(a/theorem jinv-drain [cells :- (=> Nat Cell), k :- Nat] (=> (jinv cells) (jinv (sys-drain cells k)))
  (intro h)
  (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-drain hu]) (exact h))
  (case [false] (simp only [sys-drain hu]) (exact (jinv-complete _ k (jinv-same cells k (drain-cell (cells k)) h (rfl) (rfl) (rfl))))))

;; Theorem (questions 15, 16): a live complete born cell holds no marker (W-OWNED-N all zero, W-NORMALIZE drained)
(a/theorem complete-no-markers [cells :- (=> Nat Cell), k :- Nat]
  (=> (cinv cells) (= (:live (cells k)) true) (= (:complete (cells k)) true) (= (:unborn (cells k)) false)
      (= (no-markers (:world (cells k))) true))
  (intros hc hl hk hu)
  (simp only [cinv] at hc)
  (have r := (hc k hl hk))
  (simp only [complete-ready hu Bool.false_or Bool.and_eq_true] at r)
  (exact (And.right (And.right (And.right r)))))

;; Theorem (normalization, layer 2): after the drain of a live born cell its world holds none of the inherited
;; markers and nothing is left to drain
(a/theorem sys-drain-clean [cells :- (=> Nat Cell), k :- Nat]
  (=> (sinv cells) (= (:live (cells k)) true) (= (:unborn (cells k)) false)
      (And (= (:norm ((sys-drain cells k) k)) (List.nil Nat))
           (= (tbl-all (fork-out (:norm (cells k))) (:forks (:world ((sys-drain cells k) k)))) true)))
  (intros hs hl hu)
  (have c := (drain-clean (:world (cells k)) (:norm (cells k)) (sinv-live cells k hs hl)))
  (cases hr (complete-ready (fupd cells k (drain-cell (cells k))) k))
  (all_goals (simp only [sys-drain hu sys-complete hr]))
  (all_goals (simp only [fupd-same]))
  (all_goals (exact (And.intro (rfl) c))))

;; ---------------------------------------------------------------------------
;; C2 R6: transfer of a fork to another owner (dvergr `transfer-fork!`): its kid token moves; its lineage
;; (`parent`) stays, so merge still targets its parent and `descendant` is unchanged. Only a root-owned fork
;; (a host fork or one with `:owner`, uncounted) transfers, into the new owner's root scope (uncounted): a
;; counted `(fork)`-effect child never leaves its scope. The engine's protocol, `sys-xfer-reserve` then
;; `sys-xfer-move`, is below; these are its parts.
(a/defn disown-cell [c :- Cell, m :- Nat] Cell
  (Cell.mk (:world c) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (nat-del m (:kids c))
           (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-disown [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (=> Nat Cell) (fupd cells k (disown-cell (cells k) m)))
(a/defn reown-cell [c :- Cell, k :- Nat] Cell
  (Cell.mk (:world c) (:live c) (:parent c) k (:dormant c) (:unborn c) (:pending c) (:kids c)
           (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-reown [cells :- (=> Nat Cell), m :- Nat, k :- Nat] (=> Nat Cell) (fupd cells m (reown-cell (cells m) k)))

;; x is m or owned by m within the fuel (one step per element)
(a/defn owned-under [cells :- (=> Nat Cell), m :- Nat, x :- Nat, n :- (List Nat)] Bool
  (match n nil (Nat.beq x m)
         (cons h t) (Bool.or (Nat.beq x m) (owned-under cells m (:owner (cells x)) t))))

(a/defn live-open [c :- Cell] Bool
  (Bool.and (:live c) (Bool.and (Bool.not (:complete c)) (Bool.not (:released (:world c))))))
;; ---- invariants of the parts
(a/theorem sinv-disown [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (=> (sinv cells) (sinv (sys-disown cells k m)))
  (intro hs)
  (have hc (=> (= (:live (disown-cell (cells k) m)) true) (= (inv (:world (disown-cell (cells k) m))) true)))
  (intro hl) (simp only [disown-cell] at hl) (simp only [disown-cell]) (exact (sinv-live-inv cells k hs hl))
  (simp only [sys-disown]) (exact (sinv-put cells k (disown-cell (cells k) m) hs hc)))
(a/theorem sinv-reown [cells :- (=> Nat Cell), m :- Nat, k :- Nat] (=> (sinv cells) (sinv (sys-reown cells m k)))
  (intro hs)
  (have hc (=> (= (:live (reown-cell (cells m) k)) true) (= (inv (:world (reown-cell (cells m) k))) true)))
  (intro hl) (simp only [reown-cell] at hl) (simp only [reown-cell]) (exact (sinv-live-inv cells m hs hl))
  (simp only [sys-reown]) (exact (sinv-put cells m (reown-cell (cells m) k) hs hc)))

;; a complete owner never gives a token back (the transfer requires k1 not complete)
(a/theorem cinv-disown [cells :- (=> Nat Cell), k :- Nat, m :- Nat]
  (=> (cinv cells) (= (:complete (cells k)) false) (cinv (sys-disown cells k m)))
  (intros hc hk)
  (simp only [sys-disown])
  (apply (cinv-put cells k (disown-cell (cells k) m) hc))
  (intro h) (simp only [kid-done-c disown-cell]) (simp only [kid-done-c] at h) (exact h)
  (intros hl hj) (simp only [disown-cell hk] at hj) (cases hj))
(a/theorem cinv-reown [cells :- (=> Nat Cell), m :- Nat, k :- Nat]
  (=> (cinv cells) (cinv (sys-reown cells m k)))
  (intro hc)
  (simp only [sys-reown])
  (exact (cinv-world cells m (reown-cell (cells m) k) hc (rfl) (rfl) (rfl) (rfl) (fn [hl :- (= (:live (cells m)) true)] (wq-refl (:world (cells m)))))))

(a/theorem qsinv-disown [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (=> (qsinv cells) (qsinv (sys-disown cells k m)))
  (intro hq) (simp only [sys-disown])
  (apply (qsinv-put cells k (disown-cell (cells k) m) hq))
  (intro hl) (simp only [disown-cell] at hl) (simp only [cq disown-cell]) (exact (qsinv-live cells k hq hl)))
(a/theorem qsinv-reown [cells :- (=> Nat Cell), m :- Nat, k :- Nat] (=> (qsinv cells) (qsinv (sys-reown cells m k)))
  (intro hq) (simp only [sys-reown])
  (apply (qsinv-put cells m (reown-cell (cells m) k) hq))
  (intro hl) (simp only [reown-cell] at hl) (simp only [cq reown-cell]) (exact (qsinv-live cells m hq hl)))

(a/theorem jinv-disown [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (=> (jinv cells) (jinv (sys-disown cells k m)))
  (intro h) (simp only [sys-disown]) (exact (jinv-same cells k (disown-cell (cells k) m) h (rfl) (rfl) (rfl))))
(a/theorem jinv-reown [cells :- (=> Nat Cell), m :- Nat, k :- Nat] (=> (jinv cells) (jinv (sys-reown cells m k)))
  (intro h) (simp only [sys-reown]) (exact (jinv-same cells m (reown-cell (cells m) k) h (rfl) (rfl) (rfl))))

;; ---------------------------------------------------------------------------
;; C2 R2: `descendant?` over lineage: d is a or a fork (transitively) of a, within the fuel (one parent
;; step per element). Ownership is not lineage: a transfer changes no `parent`, so no answer.
(a/defn descendant [cells :- (=> Nat Cell), a :- Nat, d :- Nat, n :- (List Nat)] Bool
  (match n nil (Nat.beq d a)
         (cons h t) (Bool.or (Nat.beq d a) (descendant cells a (:parent (cells d)) t))))

(a/theorem descendant-refl [cells :- (=> Nat Cell), a :- Nat, n :- (List Nat)] (= (descendant cells a a n) true)
  (cases n)
  (case [nil] (simp only [descendant Nat.beq_refl]))
  (case [cons h t] (simp only [descendant Nat.beq_refl Bool.true_or])))

;; the fork is a descendant of the forking world
(a/theorem descendant-fork [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner :- Nat, mergeable :- Bool, h :- Nat, n :- (List Nat)]
  (=> (= (:unborn (cells k)) false)
      (= (descendant (sys-fork cells k m owner mergeable) k m (List.cons Nat h n)) true))
  (intro hu)
  (simp only [descendant sys-fork hu fupd-same fork-cell descendant-refl Bool.or_true]))

;; lineage only: two systems with the same parents answer alike
(a/theorem descendant-par [cells :- (=> Nat Cell), cells2 :- (=> Nat Cell), a :- Nat, n :- (List Nat)]
  (=> (forall [j :- Nat] (= (:parent (cells2 j)) (:parent (cells j))))
      (forall [d :- Nat] (= (descendant cells2 a d n) (descendant cells a d n))))
  (intro hp)
  (induction n)
  (case [nil] (intro d) (simp only [descendant]))
  (case [cons h t ih] (intro d) (simp only [descendant (hp d) (ih (:parent (cells d)))])))

(a/theorem par-put [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (= (:parent c2) (:parent (cells k))) (forall [j :- Nat] (= (:parent (fupd cells k c2 j)) (:parent (cells j)))))
  (intros h j)
  (cases hj (Nat.beq j k))
  (case [false] (simp only [fupd hj]))
  (case [true]
    (have e (= j k)) (exact (Nat.eq_of_beq_eq_true hj))
    (rw [e]) (simp only [fupd-same]) (exact h)))

(a/theorem par-complete [cells :- (=> Nat Cell), k :- Nat] (forall [j :- Nat] (= (:parent (sys-complete cells k j)) (:parent (cells j))))
  (intro j)
  (cases hr (complete-ready cells k))
  (case [false] (simp only [sys-complete hr]))
  (case [true] (simp only [sys-complete hr]) (exact (par-put cells k (complete-cell (cells k)) (rfl) j))))
(a/theorem par-accept [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (forall [j :- Nat] (= (:parent (sys-accept cells k m j)) (:parent (cells j))))
  (intro j)
  (cases hc (:complete (cells k)))
  (case [true] (simp only [sys-accept hc]))
  (case [false] (simp only [sys-accept hc]) (exact (par-put cells k (accept-cell (cells k) m) (rfl) j))))

(a/theorem par-disown [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (forall [j :- Nat] (= (:parent (sys-disown cells k m j)) (:parent (cells j))))
  (intro j) (simp only [sys-disown]) (exact (par-put cells k (disown-cell (cells k) m) (rfl) j)))
(a/theorem par-reown [cells :- (=> Nat Cell), m :- Nat, k :- Nat] (forall [j :- Nat] (= (:parent (sys-reown cells m k j)) (:parent (cells j))))
  (intro j) (simp only [sys-reown]) (exact (par-put cells m (reown-cell (cells m) k) (rfl) j)))
;; ---------------------------------------------------------------------------
;; C2: seal and merge! keep every system invariant
(a/theorem cinv-seal [cells :- (=> Nat Cell), k :- Nat] (=> (cinv cells) (cinv (sys-seal cells k)))
  (intro hc) (simp only [sys-seal])
  (exact (cinv-world cells k (seal-cell (cells k)) hc (rfl) (rfl) (rfl) (rfl) (fn [hl :- (= (:live (cells k)) true)] (wq-refl (:world (cells k)))))))
(a/theorem qsinv-seal [cells :- (=> Nat Cell), k :- Nat] (=> (qsinv cells) (qsinv (sys-seal cells k)))
  (intro hq) (simp only [sys-seal])
  (apply (qsinv-put cells k (seal-cell (cells k)) hq))
  (intro hl) (simp only [seal-cell] at hl) (simp only [cq seal-cell]) (exact (qsinv-live cells k hq hl)))
(a/theorem jinv-seal [cells :- (=> Nat Cell), k :- Nat] (=> (jinv cells) (jinv (sys-seal cells k)))
  (intro h) (simp only [sys-seal]) (exact (jinv-same cells k (seal-cell (cells k)) h (rfl) (rfl) (rfl))))

(a/theorem cinv-merge-release-q [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (sinv cells) (qsinv cells) (cinv cells) (cinv (sys-merge-release cells k m rv)))
  (intros hs hq hc)
  (cases h (merge-acc cells k m rv))
  (case [false] (simp only [sys-merge-release h]) (exact hc))
  (case [true]
    (simp only [sys-merge-release h])
    (exact (cinv-step-q _ m _ (sinv-merge cells k m rv hs) (qsinv-merge cells k m rv hs hq) (cinv-merge-q cells k m rv hs hq hc)))))
(a/theorem qsinv-merge-release [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-merge-release cells k m rv)))
  (intros hs hq)
  (cases h (merge-acc cells k m rv))
  (case [false] (simp only [sys-merge-release h]) (exact hq))
  (case [true]
    (simp only [sys-merge-release h])
    (exact (qsinv-step _ m _ (sinv-merge cells k m rv hs) (qsinv-merge cells k m rv hs hq)))))
(a/theorem jinv-merge-release [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (jinv cells) (jinv (sys-merge-release cells k m rv)))
  (intro hj)
  (cases h (merge-acc cells k m rv))
  (case [false] (simp only [sys-merge-release h]) (exact hj))
  (case [true] (simp only [sys-merge-release h]) (exact (jinv-step _ m _ (jinv-merge cells k m rv hj)))))

;; ---------------------------------------------------------------------------
;; C2 R6, the engine's protocol: reserve in the new owner first, then move. Each is its own operation, so
;; anything may run between them (the fork's completion included); each keeps every system invariant.
;;   sys-xfer-reserve  the new owner k2 takes the token (kids +1, into its root scope: uncounted), refused unless
;;                     k2 is live, open, not the current owner (with a token list, reserve then move into the same
;;                     owner would drop it) and not owned by m (a cycle: neither world could complete).
;;   sys-xfer-move     under the old owner's and m's gates: if m is live, open and not counted in k1 (no marker),
;;                     k1 live and not complete, and the reservation holds, k1 gives its token back (then
;;                     maybe-complete!) and m's owner is k2; otherwise the reservation is undone (k2 gives the
;;                     token back, complete or not: a token of a complete child is done anyway).
;; No layer-1 item: the move is layer-2 state (owner, kids), as an acceptance is.
(a/defn marks-child [m :- Nat, f :- ForkRow] Bool (Nat.beq (:child f) m))
(a/defn counted-in [w :- World, m :- Nat] Bool (tbl-any (marks-child m) (:forks w)))
;; Follow the close dependencies of the moved world. Cell.owner includes
;; the designated owner of an unborn cell. Only a live local T24 that
;; installed a join contributes an extra edge (fork copies and observations
;; of already terminal/cached operations do not).
(a/defn cleanup-edge [src :- Nat, dst :- Nat, f :- Finalizer] Bool
  (match (:boundary f) (inactive) false (executing b) false
    (waiting b q) (Bool.and (:joining q)
                   (Bool.and (Nat.beq src (:origin (:token q))) (Nat.beq dst (:owner-world q))))))

(a/defn close-edge [cells :- (=> Nat Cell), dst :- Nat, src :- Nat] Bool
  (Bool.or (Bool.and (Bool.not (:complete (cells dst))) (Nat.beq (:owner (cells dst)) src))
    (tbl-any (fn [r :- RunRow] (tbl-any (cleanup-edge src dst) (:finalizers r))) (:runs (:world (cells src))))))

(a/defn reached-world [cells :- (=> Nat Cell), reached :- (List Nat), dst :- Nat] Bool
  (Bool.or (nat-mem dst reached)
           (Bool.and (:live (cells dst)) (tbl-any (close-edge cells dst) reached))))

(a/defn close-reaches [cells :- (=> Nat Cell), dst :- Nat, worlds :- (List Nat), reached :- (List Nat), fuel :- (List Nat)] Bool
  (match fuel nil (nat-mem dst reached)
    (cons h t) (if (nat-mem dst reached) true
      (close-reaches cells dst worlds
        (tbl-scan (fn [id :- Nat] id) (reached-world cells reached) worlds) t))))

(a/defn owner-installable [cells :- (=> Nat Cell), m :- Nat, owner :- Nat, worlds :- (List Nat)] Bool
  (Bool.not (close-reaches cells owner worlds (List.cons Nat m (List.nil Nat)) worlds)))

(a/defn family-enumerated [cells :- (=> Nat Cell), worlds :- (List Nat)] Prop
  (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (nat-mem k worlds) true))))

(a/defn xfer-reserve-ok [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, n :- (List Nat)] Bool
  (Bool.and (live-open (cells k2))
            (Bool.and (Bool.not (Nat.beq k2 (:owner (cells m)))) (owner-installable cells m k2 n))))
(a/defn sys-xfer-reserve [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, n :- (List Nat)] (=> Nat Cell)
  (if (xfer-reserve-ok cells m k2 n) (sys-accept cells k2 m) cells))
(a/defn xfer-move-ok [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, worlds :- (List Nat)] Bool
  (Bool.and (owner-installable cells m k2 worlds)
    (Bool.and (live-open (cells m))
    (Bool.and (:live (cells (:owner (cells m))))
      (Bool.and (Bool.not (:complete (cells (:owner (cells m)))))
        (Bool.and (Bool.not (Nat.beq k2 (:owner (cells m))))
          (Bool.and (Bool.not (counted-in (:world (cells (:owner (cells m)))) m)) (nat-mem m (:kids (cells k2))))))))))
;; the old side: k1 gives the token back, then maybe-complete!
(a/defn xfer-old [cells :- (=> Nat Cell), m :- Nat] (=> Nat Cell)
  (sys-complete (sys-disown cells (:owner (cells m)) m) (:owner (cells m))))
(a/defn sys-xfer-move [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, worlds :- (List Nat)] (=> Nat Cell)
  (if (xfer-move-ok cells m k2 worlds) (sys-reown (xfer-old cells m) m k2) (sys-disown cells k2 m)))

(a/theorem cyclic-transfer-repays-reservation [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, worlds :- (List Nat)]
  (=> (= (owner-installable cells m k2 worlds) false)
      (= (sys-xfer-move cells m k2 worlds) (sys-disown cells k2 m)))
  (intro h) (simp only [sys-xfer-move xfer-move-ok h Bool.false_and]))

(a/theorem tbl-all-nat-del [p :- (=> Nat Bool), m :- Nat, xs :- (List Nat)]
  (=> (= (tbl-all p xs) true) (= (tbl-all p (nat-del m xs)) true))
  (induction xs)
  (case [nil] (intro h) (simp only [nat-del tbl-all]))
  (case [cons x t ih]
    (intro h)
    (simp only [tbl-all Bool.and_eq_true] at h)
    (cases hx (Nat.beq x m))
    (case [true] (simp only [nat-del hx]) (exact (ih (And.right h))))
    (case [false] (simp only [nat-del hx tbl-all (And.left h) (ih (And.right h)) Bool.and_self]))))

;; giving a token back keeps cinv, also in a complete owner (its other children are still done)
(a/theorem cinv-disown-any [cells :- (=> Nat Cell), k :- Nat, m :- Nat]
  (=> (cinv cells) (cinv (sys-disown cells k m)))
  (intro hc)
  (simp only [sys-disown])
  (have hd (=> (= (kid-done-c (cells k)) true) (= (kid-done-c (disown-cell (cells k) m)) true)))
  (intro h) (simp only [kid-done-c disown-cell]) (simp only [kid-done-c] at h) (exact h)
  (apply (cinv-put cells k (disown-cell (cells k) m) hc hd))
  (intros hl hj)
  (simp only [disown-cell] at hl hj)
  (have hc2 := hc) (simp only [cinv] at hc2)
  (have r0 := (hc2 k hl hj))
  (simp only [complete-ready Bool.and_eq_true Bool.or_eq_true] at r0)
  (simp only [complete-ready fupd-same disown-cell (And.left r0) Bool.true_and])
  (have r1 := (And.right r0))
  (cases r1)
  (case [inl u] (simp only [u Bool.true_or]))
  (case [inr q]
    (have k2 := (kids-mono cells (fupd cells k (disown-cell (cells k) m)) (kd-put-mono cells k (disown-cell (cells k) m) hd)
                  (nat-del m (:kids (cells k))) (tbl-all-nat-del (kid-done cells) m (:kids (cells k)) (And.left (And.right q)))))
    (simp only [disown-cell] at k2)
    (simp only [(And.left q) k2 (And.right (And.right q)) Bool.and_self Bool.or_true])))

(a/theorem sinv-xfer-reserve [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, n :- (List Nat)]
  (=> (sinv cells) (sinv (sys-xfer-reserve cells m k2 n)))
  (intro hs) (cases h (xfer-reserve-ok cells m k2 n))
  (case [false] (simp only [sys-xfer-reserve h]) (exact hs))
  (case [true] (simp only [sys-xfer-reserve h]) (exact (sinv-accept cells k2 m hs))))
(a/theorem cinv-xfer-reserve [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, n :- (List Nat)]
  (=> (cinv cells) (cinv (sys-xfer-reserve cells m k2 n)))
  (intro hc) (cases h (xfer-reserve-ok cells m k2 n))
  (case [false] (simp only [sys-xfer-reserve h]) (exact hc))
  (case [true] (simp only [sys-xfer-reserve h]) (exact (cinv-accept cells k2 m hc))))
(a/theorem qsinv-xfer-reserve [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, n :- (List Nat)]
  (=> (qsinv cells) (qsinv (sys-xfer-reserve cells m k2 n)))
  (intro hq) (cases h (xfer-reserve-ok cells m k2 n))
  (case [false] (simp only [sys-xfer-reserve h]) (exact hq))
  (case [true] (simp only [sys-xfer-reserve h]) (exact (qsinv-accept cells k2 m hq))))
(a/theorem jinv-xfer-reserve [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, n :- (List Nat)]
  (=> (jinv cells) (jinv (sys-xfer-reserve cells m k2 n)))
  (intro hj) (cases h (xfer-reserve-ok cells m k2 n))
  (case [false] (simp only [sys-xfer-reserve h]) (exact hj))
  (case [true] (simp only [sys-xfer-reserve h]) (exact (jinv-accept cells k2 m hj))))

(a/theorem sinv-xfer-move [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, worlds :- (List Nat)]
  (=> (sinv cells) (sinv (sys-xfer-move cells m k2 worlds)))
  (intro hs) (cases h (xfer-move-ok cells m k2 worlds))
  (case [false] (simp only [sys-xfer-move h]) (exact (sinv-disown cells k2 m hs)))
  (case [true] (simp only [sys-xfer-move h xfer-old])
    (exact (sinv-reown _ m k2 (sinv-complete _ (:owner (cells m)) (sinv-disown cells (:owner (cells m)) m hs))))))
(a/theorem cinv-xfer-move [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, worlds :- (List Nat)]
  (=> (sinv cells) (cinv cells) (cinv (sys-xfer-move cells m k2 worlds)))
  (intros hs hc) (cases h (xfer-move-ok cells m k2 worlds))
  (case [false] (simp only [sys-xfer-move h]) (exact (cinv-disown-any cells k2 m hc)))
  (case [true]
    (simp only [sys-xfer-move h xfer-old])
    (exact (cinv-reown _ m k2 (cinv-complete _ (:owner (cells m))
             (cinv-disown-any cells (:owner (cells m)) m hc))))))
(a/theorem qsinv-xfer-move [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, worlds :- (List Nat)]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-xfer-move cells m k2 worlds)))
  (intros hs hq) (cases h (xfer-move-ok cells m k2 worlds))
  (case [false] (simp only [sys-xfer-move h]) (exact (qsinv-disown cells k2 m hq)))
  (case [true]
    (simp only [sys-xfer-move h xfer-old])
    (exact (qsinv-reown _ m k2 (qsinv-complete _ (:owner (cells m))
             (qsinv-disown cells (:owner (cells m)) m hq))))))
(a/theorem jinv-xfer-move [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, worlds :- (List Nat)]
  (=> (jinv cells) (jinv (sys-xfer-move cells m k2 worlds)))
  (intro hj) (cases h (xfer-move-ok cells m k2 worlds))
  (case [false] (simp only [sys-xfer-move h]) (exact (jinv-disown cells k2 m hj)))
  (case [true]
    (simp only [sys-xfer-move h xfer-old])
    (exact (jinv-reown _ m k2 (jinv-complete _ (:owner (cells m)) (jinv-disown cells (:owner (cells m)) m hj))))))

;; R2 x R6: neither part changes a parent, so no lineage answer
(a/theorem par-xfer-reserve [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, n :- (List Nat)]
  (forall [j :- Nat] (= (:parent (sys-xfer-reserve cells m k2 n j)) (:parent (cells j))))
  (intro j) (cases h (xfer-reserve-ok cells m k2 n))
  (case [false] (simp only [sys-xfer-reserve h]))
  (case [true] (simp only [sys-xfer-reserve h]) (exact (par-accept cells k2 m j))))
(a/theorem par-xfer-move [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, worlds :- (List Nat)]
  (forall [j :- Nat] (= (:parent (sys-xfer-move cells m k2 worlds j)) (:parent (cells j))))
  (intro j) (cases h (xfer-move-ok cells m k2 worlds))
  (case [false] (simp only [sys-xfer-move h]) (exact (par-disown cells k2 m j)))
  (case [true] (simp only [sys-xfer-move h xfer-old])
    (rw [(par-reown _ m k2 j) (par-complete _ _ j) (par-disown cells _ m j)])))
(a/theorem descendant-xfer-reserve [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, n :- (List Nat), a :- Nat, d :- Nat, f :- (List Nat)]
  (= (descendant (sys-xfer-reserve cells m k2 n) a d f) (descendant cells a d f))
  (exact (descendant-par cells (sys-xfer-reserve cells m k2 n) a f (par-xfer-reserve cells m k2 n) d)))
(a/theorem descendant-xfer-move [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, worlds :- (List Nat), a :- Nat, d :- Nat, f :- (List Nat)]
  (= (descendant (sys-xfer-move cells m k2 worlds) a d f) (descendant cells a d f))
  (exact (descendant-par cells (sys-xfer-move cells m k2 worlds) a f (par-xfer-move cells m k2 worlds) d)))

;; C2 unseal (dvergr merge-room aborts on a conflict and keeps working in the fork): the flag only gates
;; host items and merge, so clearing it keeps every invariant. Refused in a released world (a merged one
;; is released).
(a/defn unseal-cell [c :- Cell] Cell
  (Cell.mk (:world c) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) false (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-unseal [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell)
  (if (:released (:world (cells k))) cells (fupd cells k (unseal-cell (cells k)))))
(a/theorem sinv-unseal [cells :- (=> Nat Cell), k :- Nat] (=> (sinv cells) (sinv (sys-unseal cells k)))
  (intro hs) (cases h (:released (:world (cells k))))
  (case [true] (simp only [sys-unseal h]) (exact hs))
  (case [false]
    (have hc (=> (= (:live (unseal-cell (cells k))) true) (= (inv (:world (unseal-cell (cells k)))) true)))
    (intro hl) (simp only [unseal-cell] at hl) (simp only [unseal-cell]) (exact (sinv-live-inv cells k hs hl))
    (simp only [sys-unseal h]) (exact (sinv-put cells k (unseal-cell (cells k)) hs hc))))
(a/theorem cinv-unseal [cells :- (=> Nat Cell), k :- Nat] (=> (cinv cells) (cinv (sys-unseal cells k)))
  (intro hc) (cases h (:released (:world (cells k))))
  (case [true] (simp only [sys-unseal h]) (exact hc))
  (case [false] (simp only [sys-unseal h])
    (exact (cinv-world cells k (unseal-cell (cells k)) hc (rfl) (rfl) (rfl) (rfl) (fn [hl :- (= (:live (cells k)) true)] (wq-refl (:world (cells k))))))))
(a/theorem qsinv-unseal [cells :- (=> Nat Cell), k :- Nat] (=> (qsinv cells) (qsinv (sys-unseal cells k)))
  (intro hq) (cases h (:released (:world (cells k))))
  (case [true] (simp only [sys-unseal h]) (exact hq))
  (case [false] (simp only [sys-unseal h])
    (apply (qsinv-put cells k (unseal-cell (cells k)) hq))
    (intro hl) (simp only [unseal-cell] at hl) (simp only [cq unseal-cell]) (exact (qsinv-live cells k hq hl))))
(a/theorem jinv-unseal [cells :- (=> Nat Cell), k :- Nat] (=> (jinv cells) (jinv (sys-unseal cells k)))
  (intro hj) (cases h (:released (:world (cells k))))
  (case [true] (simp only [sys-unseal h]) (exact hj))
  (case [false] (simp only [sys-unseal h]) (exact (jinv-same cells k (unseal-cell (cells k)) hj (rfl) (rfl) (rfl)))))

;; Q2: merge! sealing the child in its own item: the seal changes no world, so the merge reads the
;; same child, as sealed
(a/theorem merge-seal-same [cells :- (=> Nat Cell), k :- Nat, m :- Nat, b :- World, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (Not (= k m))
      (= (merge-world (:world (sys-seal cells m k)) (:world (sys-seal cells m m)) b rv (seals-ok (sys-seal cells m k) (sys-seal cells m m)))
         (merge-world (:world (cells k)) (:world (cells m)) b rv (Bool.not (:sealed (cells k))))))
  (intro hne)
  (simp only [sys-seal fupd-same seal-cell fupd (nbeq-ne k m hne) Nat.beq_refl seals-ok Bool.true_and]))

;; ===========================================================================
;; Z#77 fork-local tasks, layer 2 (`fork-local-design.md` §3, §7; spec F6, T28)
;; ===========================================================================
;; A fork, fork effect or instance of a world that holds runs of fork-local tasks starts with `rpend` (`has-local`
;; of its world, the engine's W-RETIRE), and `rworld`, its world at creation: that world unchanged (`derive-world`).
;; `sys-retire` is its first entry (spec §8.1 F6): the layer-1 item `[:retire-local v]` (T28), then `inherit` with
;; its pending activation (0 for a fork; the derived world's collection follows the retirement), then `rpend` is
;; clear. Every operation that enters a cell's gate (an
;; item, wake, own/owned-done/drain, publish/resume/abandon, activate, release of an unborn instance, merge on
;; both sides, seal and unseal, a host fork) requires `rpend` clear: those are premises of `SysReach`
;; (spindel.layer2.top), as the other guards the model leaves to the caller; a drop and an idle release (collection,
;; nothing runs) and the cell-only operations (accept, complete, joins, ownership moves) do not enter. LOC3 (`rinv`):
;; while `rpend`, the world is the one the cell was made with, so no item has been applied (`sys-reach-rinv`).
;; Refusals (the engine raises into the body, or throws on the host, with no item; Z#77): the `(fork)` effect of a
;; fork-local run (`sys-fork-effect-g`), `instantiate` of a publication whose run is fork-local (`sys-instantiate-g`;
;; `consume` is not a layer-2 operation of this model). In-place resume (S2) stays allowed (Q5).

(a/defn retire-world [sealed :- Bool, w :- World, v :- Nat, z :- Nat] World
  (inherit-world (cstep sealed w (Item.retire-local v)) z))
(a/defn retire-cell [c :- Cell, v :- Nat] Cell
  (Cell.mk (retire-world (:sealed c) (:world c) v (:pending c)) (:live c) (:parent c) (:owner c) (:dormant c)
           (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) false (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-retire [cells :- (=> Nat Cell), k :- Nat, v :- Nat] (=> Nat Cell)
  (if (:rpend (cells k)) (fupd cells k (retire-cell (cells k) v)) cells))

(a/theorem retire-clears [cells :- (=> Nat Cell), k :- Nat, v :- Nat] (= (:rpend (sys-retire cells k v k)) false)
  (cases hr (:rpend (cells k)))
  (case [false] (simp only [sys-retire hr]))
  (case [true] (simp only [sys-retire hr fupd-same retire-cell])))
(a/theorem retire-frame [cells :- (=> Nat Cell), k :- Nat, v :- Nat, j :- Nat]
  (=> (Not (= j k)) (= (sys-retire cells k v j) (cells j)))
  (intro hne)
  (cases hr (:rpend (cells k)))
  (case [false] (simp only [sys-retire hr]))
  (case [true] (simp only [sys-retire hr fupd (nbeq-ne j k hne)])))
;; the retirement is the layer-1 item in the cell's world, then `inherit` with the cell's pending activation
(a/theorem retire-is-step [cells :- (=> Nat Cell), k :- Nat, v :- Nat]
  (=> (= (:rpend (cells k)) true)
      (= (:world (sys-retire cells k v k)) (inherit-world (:world (sys-step cells k (Item.retire-local v) k)) (:pending (cells k)))))
  (intro hr) (simp only [sys-retire hr sys-step fupd-same retire-cell retire-world cell-step]))

(a/theorem inv-retire-world [sealed :- Bool, w :- World, v :- Nat, z :- Nat]
  (=> (= (inv w) true) (= (inv (retire-world sealed w v z)) true))
  (intro h) (simp only [retire-world]) (exact (inv-inherit-world _ z (inv-cstep sealed w (Item.retire-local v) h))))
(a/theorem rel-retire-world [sealed :- Bool, w :- World, v :- Nat, z :- Nat]
  (=> (= (chain-to-marks-waiting w) true) (= (:released w) true) (= (:released (retire-world sealed w v z)) true))
  (intros h hr) (simp only [retire-world inherit-world])
  (exact (rel-step _ (Item.inherit z) (chain-to-marks-waiting-cstep sealed w (Item.retire-local v) h)
           (rel-cstep sealed w (Item.retire-local v) h hr))))
(a/theorem qid-retire-world [sealed :- Bool, w :- World, v :- Nat, z :- Nat]
  (=> (= (qh w) true) (= (retire-world sealed w v z) w))
  (intro h) (simp only [retire-world inherit-world]) (rw [(qid-cstep sealed w (Item.retire-local v) h)])
  (exact (quiet-step w (Item.inherit z) h)))
(a/theorem quiet-world-inv-retire-world [sealed :- Bool, w :- World, v :- Nat, z :- Nat]
  (=> (= (quiet-world-inv w) true) (= (quiet-world-inv (retire-world sealed w v z)) true))
  (intro h) (simp only [retire-world])
  (exact (quiet-world-inv-inherit-world _ z (quiet-world-inv-cstep sealed w (Item.retire-local v) h))))

(a/theorem sinv-retire [cells :- (=> Nat Cell), k :- Nat, v :- Nat] (=> (sinv cells) (sinv (sys-retire cells k v)))
  (intro hs)
  (cases hr (:rpend (cells k)))
  (case [false] (simp only [sys-retire hr]) (exact hs))
  (case [true]
    (have hc (=> (= (:live (retire-cell (cells k) v)) true) (= (inv (:world (retire-cell (cells k) v))) true)))
    (intro hl) (simp only [retire-cell] at hl) (simp only [retire-cell])
    (exact (inv-retire-world (:sealed (cells k)) (:world (cells k)) v (:pending (cells k)) (sinv-live-inv cells k hs hl)))
    (simp only [sys-retire hr])
    (exact (sinv-put cells k (retire-cell (cells k) v) hs hc))))
(a/theorem cinv-retire-q [cells :- (=> Nat Cell), k :- Nat, v :- Nat]
  (=> (sinv cells) (qsinv cells) (cinv cells) (cinv (sys-retire cells k v)))
  (intros hs hq hc)
  (cases hr (:rpend (cells k)))
  (case [false] (simp only [sys-retire hr]) (exact hc))
  (case [true]
    (simp only [sys-retire hr])
    (exact (cinv-world-q cells k (retire-cell (cells k) v) hc (rfl) (rfl) (rfl) (rfl)
             (fn [hl :- (= (:live (cells k)) true)]
               (wqc-of (cells k) _ (qsinv-live cells k hq hl)
                 (rel-retire-world (:sealed (cells k)) (:world (cells k)) v (:pending (cells k)) (sinv-live cells k hs hl))
                 (fn [h :- (= (qh (:world (cells k))) true)] (qid-retire-world (:sealed (cells k)) (:world (cells k)) v (:pending (cells k)) h))))))))
(a/theorem qsinv-retire [cells :- (=> Nat Cell), k :- Nat, v :- Nat]
  (=> (sinv cells) (qsinv cells) (qsinv (sys-retire cells k v)))
  (intros hs hq)
  (cases hr (:rpend (cells k)))
  (case [false] (simp only [sys-retire hr]) (exact hq))
  (case [true]
    (simp only [sys-retire hr])
    (apply (qsinv-put cells k (retire-cell (cells k) v) hq))
    (intro hl) (simp only [retire-cell] at hl)
    (exact (cq-trans (cells k) (retire-cell (cells k) v) (rfl)
             (fn [r :- (= (:released (:world (cells k))) true)] (rel-retire-world (:sealed (cells k)) (:world (cells k)) v (:pending (cells k)) (sinv-live cells k hs hl) r))
             (fn [q :- (= (quiet-world-inv (:world (cells k))) true)] (quiet-world-inv-retire-world (:sealed (cells k)) (:world (cells k)) v (:pending (cells k)) q)) (qsinv-live cells k hq hl)))))
(a/theorem jinv-retire [cells :- (=> Nat Cell), k :- Nat, v :- Nat] (=> (jinv cells) (jinv (sys-retire cells k v)))
  (intro h)
  (cases hr (:rpend (cells k)))
  (case [false] (simp only [sys-retire hr]) (exact h))
  (case [true] (simp only [sys-retire hr]) (exact (jinv-same cells k (retire-cell (cells k) v) h (rfl) (rfl) (rfl)))))

;; ---- refusals: the `(fork)` effect of a fork-local run; instantiate of a fork-local run's publication
(a/defn fe-local [w :- World, st :- Nat] Bool (match (tok-run w st) none false (some r) (run-of-local w r)))
(a/defn sys-fork-effect-g [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> Nat Cell)
  (if (fe-local (:world (cells k)) st) cells (sys-fork-effect cells k m st kont v)))
(a/defn pub-local [b :- Pub] Bool (match (run-find (:basis b) (:run b)) none false (some r) (run-of-local (:basis b) r)))
(a/defn sys-instantiate-g [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner-world :- Nat] (=> Nat Cell)
  (if (pub-local (pubs p)) cells (sys-instantiate cells pubs p m owner-world)))

(a/theorem fork-effect-local-refused [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (= (fe-local (:world (cells k)) st) true) (= (sys-fork-effect-g cells k m st kont v) cells))
  (intro h) (simp only [sys-fork-effect-g h]))
(a/theorem instantiate-local-refused [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (= (pub-local (pubs p)) true) (= (sys-instantiate-g cells pubs p m owner) cells))
  (intro h) (simp only [sys-instantiate-g h]))
;; the exact-copy statements of the unrefused operations
(a/theorem instantiate-g-copy [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (= (pub-local (pubs p)) false) (= (:world (sys-instantiate-g cells pubs p m owner m)) (inst-world (pubs p))))
  (intro h) (simp only [sys-instantiate-g h]) (exact (instantiate-copy cells pubs p m owner)))

(a/theorem sinv-fork-effect-g [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (sinv cells) (= (:live (cells k)) true) (sinv (sys-fork-effect-g cells k m st kont v)))
  (intros hs hl) (cases h (fe-local (:world (cells k)) st))
  (case [true] (simp only [sys-fork-effect-g h]) (exact hs))
  (case [false] (simp only [sys-fork-effect-g h]) (exact (sinv-fork-effect cells k m st kont v hs hl))))
(a/theorem cinv-fork-effect-g [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (cinv cells) (forall [j :- Nat] (= (tbl-all (nat-ne m) (:kids (cells j))) true)) (cinv (sys-fork-effect-g cells k m st kont v)))
  (intros hc hf) (cases h (fe-local (:world (cells k)) st))
  (case [true] (simp only [sys-fork-effect-g h]) (exact hc))
  (case [false] (simp only [sys-fork-effect-g h]) (exact (cinv-fork-effect cells k m st kont v hc hf))))
(a/theorem qsinv-fork-effect-g [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (qsinv cells) (= (:live (cells k)) true) (qsinv (sys-fork-effect-g cells k m st kont v)))
  (intros hq hl) (cases h (fe-local (:world (cells k)) st))
  (case [true] (simp only [sys-fork-effect-g h]) (exact hq))
  (case [false] (simp only [sys-fork-effect-g h]) (exact (qsinv-fork-effect cells k m st kont v hq hl))))
(a/theorem jinv-fork-effect-g [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (jinv cells) (jinv (sys-fork-effect-g cells k m st kont v)))
  (intro hj) (cases h (fe-local (:world (cells k)) st))
  (case [true] (simp only [sys-fork-effect-g h]) (exact hj))
  (case [false] (simp only [sys-fork-effect-g h]) (exact (jinv-fork-effect cells k m st kont v hj))))
(a/theorem sinv-instantiate-g [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (sinv cells) (pinv pubs) (= (:live (pubs p)) true) (sinv (sys-instantiate-g cells pubs p m owner)))
  (intros hs hp hl) (cases h (pub-local (pubs p)))
  (case [true] (simp only [sys-instantiate-g h]) (exact hs))
  (case [false] (simp only [sys-instantiate-g h]) (exact (sinv-instantiate cells pubs p m owner hs hp hl))))
(a/theorem cinv-instantiate-g [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (cinv cells) (forall [j :- Nat] (= (tbl-all (nat-ne m) (:kids (cells j))) true)) (cinv (sys-instantiate-g cells pubs p m owner)))
  (intros hc hf) (cases h (pub-local (pubs p)))
  (case [true] (simp only [sys-instantiate-g h]) (exact hc))
  (case [false] (simp only [sys-instantiate-g h]) (exact (cinv-instantiate cells pubs p m owner hc hf))))
(a/theorem qsinv-instantiate-g [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (qsinv cells) (qpinv pubs) (= (:live (pubs p)) true) (qsinv (sys-instantiate-g cells pubs p m owner)))
  (intros hq hp hl) (cases h (pub-local (pubs p)))
  (case [true] (simp only [sys-instantiate-g h]) (exact hq))
  (case [false] (simp only [sys-instantiate-g h]) (exact (qsinv-instantiate cells pubs p m owner hq hp hl))))
(a/theorem jinv-instantiate-g [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (jinv cells) (jinv (sys-instantiate-g cells pubs p m owner)))
  (intro hj) (cases h (pub-local (pubs p)))
  (case [true] (simp only [sys-instantiate-g h]) (exact hj))
  (case [false] (simp only [sys-instantiate-g h]) (exact (jinv-instantiate cells pubs p m owner hj))))

;; ---- LOC3: while the retirement is pending, a cell's world is the world it was made with
(a/defn rinv [cells :- (=> Nat Cell)] Prop
  (forall [k :- Nat] (=> (= (:rpend (cells k)) true) (= (:world (cells k)) (:rworld (cells k))))))
(a/theorem rinv-put [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (rinv cells) (=> (= (:rpend c2) true) (= (:world c2) (:rworld c2))) (rinv (fupd cells k c2)))
  (intros hs hc)
  (simp only [rinv] at hs)
  (simp only [rinv])
  (intros j hl)
  (cases hjk (Nat.beq j k))
  (case [false] (simp only [fupd hjk] at hl) (simp only [fupd hjk]) (exact (hs j hl)))
  (case [true]
    (have e (= j k)) (exact (Nat.eq_of_beq_eq_true hjk))
    (rw [e] at hl) (rw [e])
    (simp only [fupd-same] at hl) (simp only [fupd-same])
    (exact (hc hl))))
(a/theorem rinv-off [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (rinv cells) (= (:rpend c2) false) (rinv (fupd cells k c2)))
  (intros h hr) (apply (rinv-put cells k c2 h)) (intro hp) (rw [hr] at hp) (cases hp))
(a/theorem rinv-off2 [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (rinv cells) (= (:rpend c2) (:rpend (cells k))) (= (:rpend (cells k)) false) (rinv (fupd cells k c2)))
  (intros h e g) (exact (rinv-off cells k c2 h (Eq.trans e g))))
(a/theorem rinv-keep [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (rinv cells) (= (:rpend c2) (:rpend (cells k))) (= (:world c2) (:world (cells k))) (= (:rworld c2) (:rworld (cells k)))
      (rinv (fupd cells k c2)))
  (intros h e1 e2 e3) (apply (rinv-put cells k c2 h)) (intro hp)
  (rw [e1] at hp) (rw [e2 e3]) (simp only [rinv] at h) (exact (h k hp)))
(a/theorem rinv-init [cells :- (=> Nat Cell)] (=> (forall [k :- Nat] (= (:rpend (cells k)) false)) (rinv cells))
  (intro h) (simp only [rinv]) (intros k hp) (rw [(h k)] at hp) (cases hp))

(a/theorem rinv-step [cells :- (=> Nat Cell), k :- Nat, it :- Item]
  (=> (rinv cells) (= (:rpend (cells k)) false) (rinv (sys-step cells k it)))
  (intros h g) (simp only [sys-step]) (apply (rinv-off2 cells k _ h)) (rfl) (exact g))
(a/theorem rinv-complete [cells :- (=> Nat Cell), k :- Nat] (=> (rinv cells) (rinv (sys-complete cells k)))
  (intro h) (cases hc (complete-ready cells k))
  (case [false] (simp only [sys-complete hc]) (exact h))
  (case [true] (simp only [sys-complete hc]) (apply (rinv-keep cells k _ h)) (rfl) (rfl) (rfl)))
(a/theorem rinv-fork [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner :- Nat, mergeable :- Bool] (=> (rinv cells) (rinv (sys-fork cells k m owner mergeable)))
  (intro h) (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork hu]) (exact h))
  (case [false] (simp only [sys-fork hu]) (apply (rinv-put cells m _ h)) (intro hp) (rfl)))
(a/theorem rinv-wake [cells :- (=> Nat Cell), k :- Nat] (=> (rinv cells) (= (:rpend (cells k)) false) (rinv (sys-wake cells k)))
  (intros h g) (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-wake hu]) (exact h))
  (case [false] (simp only [sys-wake hu]) (apply (rinv-off2 cells k _ h)) (rfl) (exact g)))
(a/theorem rinv-skip [cells :- (=> Nat Cell), k :- Nat] (=> (rinv cells) (rinv (sys-skip cells k)))
  (intro h) (simp only [sys-skip]) (apply (rinv-put cells k (skip-cell (cells k)) h))
  (intro hp) (simp only [skip-cell] at hp)
  (have h2 := h) (simp only [rinv] at h2)
  (have e := (h2 k hp))
  (simp only [skip-cell hp]) (rw [e]))
(a/theorem rinv-accept [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (=> (rinv cells) (rinv (sys-accept cells k m)))
  (intro h) (cases hc (:complete (cells k)))
  (case [true] (simp only [sys-accept hc]) (exact h))
  (case [false] (simp only [sys-accept hc]) (apply (rinv-keep cells k _ h)) (rfl) (rfl) (rfl)))
(a/theorem rinv-drop [cells :- (=> Nat Cell), k :- Nat] (=> (rinv cells) (rinv (sys-drop cells k)))
  (intro h) (simp only [sys-drop]) (apply (rinv-keep cells k _ h)) (rfl) (rfl) (rfl))
(a/theorem rinv-fork-effect-g [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (rinv cells) (rinv (sys-fork-effect-g cells k m st kont v)))
  (intro h) (cases hl (fe-local (:world (cells k)) st))
  (case [true] (simp only [sys-fork-effect-g hl]) (exact h))
  (case [false] (simp only [sys-fork-effect-g hl]) (cases hu (:unborn (cells k)))
    (case [true] (simp only [sys-fork-effect hu]) (exact h))
    (case [false] (simp only [sys-fork-effect hu])
      (apply (rinv-put cells m _ h)) (intro hp) (rfl))))
(a/theorem rinv-resume [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, v :- Nat]
  (=> (rinv cells) (= (:rpend (cells (:cell (pubs p)))) false) (rinv (sys-resume cells pubs p v)))
  (intros h g)
  (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-resume hpp]) (exact h))
  (case [true] (simp only [sys-resume hpp]) (apply (rinv-off2 cells _ _ h)) (rfl) (exact g)))
(a/theorem rinv-abandon [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat]
  (=> (rinv cells) (= (:rpend (cells (:cell (pubs p)))) false) (rinv (sys-abandon cells pubs p)))
  (intros h g)
  (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-abandon hpp]) (exact h))
  (case [true] (simp only [sys-abandon hpp]) (exact (rinv-step cells _ _ h g))))
(a/theorem rinv-instantiate-g [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (rinv cells) (rinv (sys-instantiate-g cells pubs p m owner)))
  (intro h) (cases hl (pub-local (pubs p)))
  (case [true] (simp only [sys-instantiate-g hl]) (exact h))
  (case [false] (simp only [sys-instantiate-g hl sys-instantiate])
    (apply (rinv-put cells m _ h)) (intro hp) (rfl)))
(a/theorem rinv-activate [cells :- (=> Nat Cell), m :- Nat, v :- Nat] (=> (rinv cells) (= (:rpend (cells m)) false) (rinv (sys-activate cells m v)))
  (intros h g) (cases ha (act-ok (cells m)))
  (case [false] (simp only [sys-activate ha]) (exact h))
  (case [true] (simp only [sys-activate ha]) (apply (rinv-off2 cells m _ h)) (rfl) (exact g)))
(a/theorem rinv-merge [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (rinv cells) (= (:rpend (cells k)) false) (rinv (sys-merge cells k m rv)))
  (intros h g) (simp only [sys-merge]) (apply (rinv-off2 cells k _ h)) (rfl) (exact g))
(a/theorem rinv-merge-release [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (rinv cells) (= (:rpend (cells k)) false) (= (:rpend (cells m)) false) (rinv (sys-merge-release cells k m rv)))
  (intros h gk gm) (cases ha (merge-acc cells k m rv))
  (case [false] (simp only [sys-merge-release ha]) (exact h))
  (case [true] (simp only [sys-merge-release ha])
    (have gm2 (= (:rpend (sys-merge cells k m rv m)) false))
    (cases hmk (Nat.beq m k))
    (case [false] (simp only [sys-merge fupd hmk]) (exact gm))
    (case [true] (simp only [sys-merge fupd hmk merge-cell]) (exact gk))
    (exact (rinv-step _ m _ (rinv-merge cells k m rv h gk) gm2))))
(a/theorem rinv-seal [cells :- (=> Nat Cell), k :- Nat] (=> (rinv cells) (rinv (sys-seal cells k)))
  (intro h) (simp only [sys-seal]) (apply (rinv-keep cells k _ h)) (rfl) (rfl) (rfl))
(a/theorem rinv-unseal [cells :- (=> Nat Cell), k :- Nat] (=> (rinv cells) (rinv (sys-unseal cells k)))
  (intro h) (cases hr (:released (:world (cells k))))
  (case [true] (simp only [sys-unseal hr]) (exact h))
  (case [false] (simp only [sys-unseal hr]) (apply (rinv-keep cells k _ h)) (rfl) (rfl) (rfl)))
(a/theorem rinv-idle-release [cells :- (=> Nat Cell), m :- Nat] (=> (rinv cells) (rinv (sys-idle-release cells m)))
  (intro h) (cases hi (idle-cell (cells m)))
  (case [false] (simp only [sys-idle-release hi]) (exact h))
  (case [true] (simp only [sys-idle-release hi]) (exact (rinv-drop cells m h))))
(a/theorem rinv-release-unborn [cells :- (=> Nat Cell), k :- Nat] (=> (rinv cells) (= (:rpend (cells k)) false) (rinv (sys-release-unborn cells k)))
  (intros h g) (cases hu (Bool.and (:unborn (cells k)) (Bool.not (:released (:world (cells k))))))
  (case [false] (simp only [sys-release-unborn hu]) (exact h))
  (case [true] (simp only [sys-release-unborn hu]) (apply (rinv-off2 cells k _ h)) (rfl) (exact g)))
(a/theorem rinv-join [cells :- (=> Nat Cell), k :- Nat, t :- TaskHandle] (=> (rinv cells) (rinv (sys-join cells k t)))
  (intro h) (cases hj (join-ok (cells k) k t))
  (case [false] (simp only [sys-join hj]) (exact h))
  (case [true] (simp only [sys-join hj]) (apply (rinv-keep cells k _ h)) (rfl) (rfl) (rfl)))
(a/theorem rinv-deliver [cells :- (=> Nat Cell), k :- Nat] (=> (rinv cells) (rinv (sys-deliver cells k)))
  (intro h) (simp only [sys-deliver]) (apply (rinv-keep cells k _ h)) (rfl) (rfl) (rfl))
(a/theorem rinv-withdraw [cells :- (=> Nat Cell), k :- Nat, j :- Nat] (=> (rinv cells) (rinv (sys-withdraw cells k j)))
  (intro h) (simp only [sys-withdraw]) (apply (rinv-keep cells k _ h)) (rfl) (rfl) (rfl))
(a/theorem rinv-reown [cells :- (=> Nat Cell), m :- Nat, k :- Nat] (=> (rinv cells) (rinv (sys-reown cells m k)))
  (intro h) (simp only [sys-reown]) (apply (rinv-keep cells m _ h)) (rfl) (rfl) (rfl))
(a/theorem rinv-disown [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (=> (rinv cells) (rinv (sys-disown cells k m)))
  (intro h) (simp only [sys-disown]) (apply (rinv-keep cells k _ h)) (rfl) (rfl) (rfl))
(a/theorem rinv-xfer-reserve [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, n :- (List Nat)] (=> (rinv cells) (rinv (sys-xfer-reserve cells m k2 n)))
  (intro h) (cases hx (xfer-reserve-ok cells m k2 n))
  (case [false] (simp only [sys-xfer-reserve hx]) (exact h))
  (case [true] (simp only [sys-xfer-reserve hx]) (exact (rinv-accept cells k2 m h))))
(a/theorem rinv-xfer-move [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, worlds :- (List Nat)] (=> (rinv cells) (rinv (sys-xfer-move cells m k2 worlds)))
  (intro h) (cases hx (xfer-move-ok cells m k2 worlds))
  (case [false] (simp only [sys-xfer-move hx]) (exact (rinv-disown cells k2 m h)))
  (case [true] (simp only [sys-xfer-move hx xfer-old])
    (exact (rinv-reown _ m k2 (rinv-complete _ _ (rinv-disown cells _ m h))))))
(a/theorem rinv-own [cells :- (=> Nat Cell), k :- Nat, s :- Nat, m :- Nat] (=> (rinv cells) (= (:rpend (cells k)) false) (rinv (sys-own cells k s m)))
  (intros h g) (simp only [sys-own]) (apply (rinv-off2 cells k _ h)) (rfl) (exact g))
(a/theorem rinv-owned-done [cells :- (=> Nat Cell), k :- Nat, s :- Nat, c :- Nat] (=> (rinv cells) (= (:rpend (cells k)) false) (rinv (sys-owned-done cells k s c)))
  (intros h g) (simp only [sys-owned-done]) (apply (rinv-complete _ k)) (apply (rinv-off2 cells k _ h)) (rfl) (exact g))
(a/theorem rinv-drain [cells :- (=> Nat Cell), k :- Nat] (=> (rinv cells) (= (:rpend (cells k)) false) (rinv (sys-drain cells k)))
  (intros h g) (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-drain hu]) (exact h))
  (case [false] (simp only [sys-drain hu]) (apply (rinv-complete _ k)) (apply (rinv-off2 cells k _ h)) (rfl) (exact g)))
(a/theorem rinv-retire [cells :- (=> Nat Cell), k :- Nat, v :- Nat] (=> (rinv cells) (rinv (sys-retire cells k v)))
  (intro h) (cases hr (:rpend (cells k)))
  (case [false] (simp only [sys-retire hr]) (exact h))
  (case [true] (simp only [sys-retire hr]) (apply (rinv-off cells k _ h)) (rfl)))

;; ---- index freshness. `used` is ghost state, set by the allocating operations (a fork, fork effect or instance; an
;; accepted publish) and copied by every other one, a drop and a dispose included. `cfresh` and `pfresh` are one-state
;; invariants: every live cell has been allocated and is not index 0; index 0 is allocated (so no allocation takes it)
;; and is its own parent, so `parent = 0` means a root world and the lineage walk `descendant` stops there; every live
;; publication has been allocated and was made by a cell other than 0, so an instance's parent is not 0 either. Both
;; hold in every reachable system (`sys-reach-fresh`, spindel.layer2.top), so an unused target (the premise of every
;; allocating `SysReach` constructor) is not live. That a dropped cell's or disposed publication's index is not reused
;; is a property of the history, not of these predicates: it follows from those premises and the sticky flag.
(a/defn cfresh-live [cells :- (=> Nat Cell)] Prop
  (forall [k :- Nat] (=> (= (:live (cells k)) true) (And (= (:used (cells k)) true) (= (Nat.beq k 0) false)))))
(a/defn cfresh-zero [cells :- (=> Nat Cell)] Prop (And (= (:used (cells 0)) true) (= (:parent (cells 0)) 0)))
(a/defn cfresh [cells :- (=> Nat Cell)] Prop (And (cfresh-live cells) (cfresh-zero cells)))
(a/defn pfresh [pubs :- (=> Nat Pub)] Prop
  (forall [p :- Nat] (=> (= (:live (pubs p)) true) (And (= (:used (pubs p)) true) (= (Nat.beq (:cell (pubs p)) 0) false)))))

(a/theorem cfresh-put [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (cfresh cells)
      (=> (= (:live c2) true) (And (= (:used c2) true) (= (Nat.beq k 0) false)))
      (=> (= (Nat.beq 0 k) true) (And (= (:used c2) true) (= (:parent c2) 0)))
      (cfresh (fupd cells k c2)))
  (intros h hc hz)
  (simp only [cfresh] at h)
  (have hl := (And.left h))
  (have h0 := (And.right h))
  (simp only [cfresh-live] at hl)
  (simp only [cfresh-zero] at h0)
  (have A (cfresh-live (fupd cells k c2)))
  (simp only [cfresh-live])
  (intros j hj)
  (cases hjk (Nat.beq j k))
  (case [false] (simp only [fupd hjk] at hj) (simp only [fupd hjk]) (exact (hl j hj)))
  (case [true]
    (have e (= j k)) (exact (Nat.eq_of_beq_eq_true hjk))
    (rw [e] at hj) (rw [e])
    (simp only [fupd-same] at hj) (simp only [fupd-same])
    (exact (hc hj)))
  (have B (cfresh-zero (fupd cells k c2)))
  (simp only [cfresh-zero])
  (cases h0k (Nat.beq 0 k))
  (case [false] (simp only [fupd h0k]) (exact h0))
  (case [true] (simp only [fupd h0k]) (exact (hz h0k)))
  (simp only [cfresh])
  (exact (And.intro A B)))

;; an operation that does not make a cell live and keeps its allocation flag and parent
(a/theorem cfresh-mono [cells :- (=> Nat Cell), k :- Nat, c2 :- Cell]
  (=> (cfresh cells) (=> (= (:live c2) true) (= (:live (cells k)) true)) (= (:used c2) (:used (cells k)))
      (= (:parent c2) (:parent (cells k))) (cfresh (fupd cells k c2)))
  (intros h hm eu ep)
  (have h2 := h)
  (simp only [cfresh] at h2)
  (have hl := (And.left h2))
  (have h0 := (And.right h2))
  (simp only [cfresh-live] at hl)
  (simp only [cfresh-zero] at h0)
  (apply (cfresh-put cells k c2 h))
  (intro hc) (rw [eu]) (exact (hl k (hm hc)))
  (intro hk)
  (have e (= k 0)) (exact (Eq.symm (Nat.eq_of_beq_eq_true hk)))
  (rw [eu ep e]) (exact h0))

;; an allocation: the target index has not been allocated (so it is not 0 and not live)
(a/theorem cfresh-alloc [cells :- (=> Nat Cell), m :- Nat, c2 :- Cell]
  (=> (cfresh cells) (= (:used (cells m)) false) (= (:used c2) true) (cfresh (fupd cells m c2)))
  (intros h hu hu2)
  (have h2 := h)
  (simp only [cfresh] at h2)
  (have h0 := (And.right h2))
  (simp only [cfresh-zero] at h0)
  (have hm (= (Nat.beq m 0) false))
  (cases hb (Nat.beq m 0))
  (case [false] (rfl))
  (case [true]
    (have e (= m 0)) (exact (Nat.eq_of_beq_eq_true hb))
    (rw [e] at hu) (rw [(And.left h0)] at hu) (cases hu))
  (apply (cfresh-put cells m c2 h))
  (intro hc) (exact (And.intro hu2 hm))
  (intro hk)
  (have e (= m 0)) (exact (Eq.symm (Nat.eq_of_beq_eq_true hk)))
  (rw [e] at hm) (simp at hm))

(a/theorem cfresh-init [cells :- (=> Nat Cell)]
  (=> (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (:used (cells k)) true)))
      (= (:used (cells 0)) true) (= (:live (cells 0)) false) (= (:parent (cells 0)) 0) (cfresh cells))
  (intros hu u0 l0 p0)
  (have A (cfresh-live cells))
  (simp only [cfresh-live])
  (intros k hl)
  (have hk (= (Nat.beq k 0) false))
  (cases hb (Nat.beq k 0))
  (case [false] (rfl))
  (case [true]
    (have e (= k 0)) (exact (Nat.eq_of_beq_eq_true hb))
    (rw [e] at hl) (rw [l0] at hl) (cases hl))
  (exact (And.intro (hu k hl) hk))
  (have B (cfresh-zero cells))
  (simp only [cfresh-zero]) (exact (And.intro u0 p0))
  (simp only [cfresh])
  (exact (And.intro A B)))

(a/theorem cfresh-step [cells :- (=> Nat Cell), k :- Nat, it :- Item] (=> (cfresh cells) (cfresh (sys-step cells k it)))
  (intro h) (simp only [sys-step]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl))
(a/theorem cfresh-complete [cells :- (=> Nat Cell), k :- Nat] (=> (cfresh cells) (cfresh (sys-complete cells k)))
  (intro h) (cases hc (complete-ready cells k))
  (case [false] (simp only [sys-complete hc]) (exact h))
  (case [true] (simp only [sys-complete hc]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl)))
(a/theorem cfresh-fork [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner :- Nat, mergeable :- Bool]
  (=> (cfresh cells) (= (:used (cells m)) false) (cfresh (sys-fork cells k m owner mergeable)))
  (intros h hu0) (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-fork hu]) (exact h))
  (case [false] (simp only [sys-fork hu]) (apply (cfresh-alloc cells m _ h hu0)) (rfl)))
(a/theorem cfresh-wake [cells :- (=> Nat Cell), k :- Nat] (=> (cfresh cells) (cfresh (sys-wake cells k)))
  (intro h) (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-wake hu]) (exact h))
  (case [false] (simp only [sys-wake hu]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl)))
(a/theorem cfresh-skip [cells :- (=> Nat Cell), k :- Nat] (=> (cfresh cells) (cfresh (sys-skip cells k)))
  (intro h) (simp only [sys-skip]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl))
(a/theorem cfresh-accept [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (=> (cfresh cells) (cfresh (sys-accept cells k m)))
  (intro h) (cases hc (:complete (cells k)))
  (case [true] (simp only [sys-accept hc]) (exact h))
  (case [false] (simp only [sys-accept hc]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl)))
(a/theorem cfresh-drop [cells :- (=> Nat Cell), k :- Nat] (=> (cfresh cells) (cfresh (sys-drop cells k)))
  (intro h) (simp only [sys-drop]) (apply (cfresh-mono cells k _ h))
  (intro hl) (simp only [drop-cell] at hl) (simp at hl) (rfl) (rfl))
(a/theorem cfresh-fork-effect-g [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> (cfresh cells) (= (:used (cells m)) false) (cfresh (sys-fork-effect-g cells k m st kont v)))
  (intros h hu0) (cases hl (fe-local (:world (cells k)) st))
  (case [true] (simp only [sys-fork-effect-g hl]) (exact h))
  (case [false] (simp only [sys-fork-effect-g hl]) (cases hu (:unborn (cells k)))
    (case [true] (simp only [sys-fork-effect hu]) (exact h))
    (case [false] (simp only [sys-fork-effect hu]) (apply (cfresh-alloc cells m _ h hu0)) (rfl))))
(a/theorem cfresh-resume [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, v :- Nat]
  (=> (cfresh cells) (cfresh (sys-resume cells pubs p v)))
  (intro h) (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-resume hpp]) (exact h))
  (case [true] (simp only [sys-resume hpp]) (apply (cfresh-mono cells _ _ h)) (intro hl) (exact hl) (rfl) (rfl)))
(a/theorem cfresh-abandon [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat]
  (=> (cfresh cells) (cfresh (sys-abandon cells pubs p)))
  (intro h) (cases hpp (pub-pending cells pubs p))
  (case [false] (simp only [sys-abandon hpp]) (exact h))
  (case [true] (simp only [sys-abandon hpp]) (exact (cfresh-step cells _ _ h))))
(a/theorem cfresh-instantiate-g [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner :- Nat]
  (=> (cfresh cells) (= (:used (cells m)) false) (cfresh (sys-instantiate-g cells pubs p m owner)))
  (intros h hu0) (cases hl (pub-local (pubs p)))
  (case [true] (simp only [sys-instantiate-g hl]) (exact h))
  (case [false] (simp only [sys-instantiate-g hl sys-instantiate]) (apply (cfresh-alloc cells m _ h hu0)) (rfl)))
(a/theorem cfresh-activate [cells :- (=> Nat Cell), m :- Nat, v :- Nat] (=> (cfresh cells) (cfresh (sys-activate cells m v)))
  (intro h) (cases ha (act-ok (cells m)))
  (case [false] (simp only [sys-activate ha]) (exact h))
  (case [true] (simp only [sys-activate ha]) (apply (cfresh-mono cells m _ h)) (intro hl) (exact hl) (rfl) (rfl)))
(a/theorem cfresh-merge [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (cfresh cells) (cfresh (sys-merge cells k m rv)))
  (intro h) (simp only [sys-merge]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl))
(a/theorem cfresh-merge-release [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> (cfresh cells) (cfresh (sys-merge-release cells k m rv)))
  (intro h) (cases ha (merge-acc cells k m rv))
  (case [false] (simp only [sys-merge-release ha]) (exact h))
  (case [true] (simp only [sys-merge-release ha]) (exact (cfresh-step _ m _ (cfresh-merge cells k m rv h)))))
(a/theorem cfresh-seal [cells :- (=> Nat Cell), k :- Nat] (=> (cfresh cells) (cfresh (sys-seal cells k)))
  (intro h) (simp only [sys-seal]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl))
(a/theorem cfresh-unseal [cells :- (=> Nat Cell), k :- Nat] (=> (cfresh cells) (cfresh (sys-unseal cells k)))
  (intro h) (cases hr (:released (:world (cells k))))
  (case [true] (simp only [sys-unseal hr]) (exact h))
  (case [false] (simp only [sys-unseal hr]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl)))
(a/theorem cfresh-idle-release [cells :- (=> Nat Cell), m :- Nat] (=> (cfresh cells) (cfresh (sys-idle-release cells m)))
  (intro h) (cases hi (idle-cell (cells m)))
  (case [false] (simp only [sys-idle-release hi]) (exact h))
  (case [true] (simp only [sys-idle-release hi]) (exact (cfresh-drop cells m h))))
(a/theorem cfresh-release-unborn [cells :- (=> Nat Cell), k :- Nat] (=> (cfresh cells) (cfresh (sys-release-unborn cells k)))
  (intro h) (cases hu (Bool.and (:unborn (cells k)) (Bool.not (:released (:world (cells k))))))
  (case [false] (simp only [sys-release-unborn hu]) (exact h))
  (case [true] (simp only [sys-release-unborn hu]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl)))
(a/theorem cfresh-join [cells :- (=> Nat Cell), k :- Nat, t :- TaskHandle] (=> (cfresh cells) (cfresh (sys-join cells k t)))
  (intro h) (cases hj (join-ok (cells k) k t))
  (case [false] (simp only [sys-join hj]) (exact h))
  (case [true] (simp only [sys-join hj]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl)))
(a/theorem cfresh-deliver [cells :- (=> Nat Cell), k :- Nat] (=> (cfresh cells) (cfresh (sys-deliver cells k)))
  (intro h) (simp only [sys-deliver]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl))
(a/theorem cfresh-withdraw [cells :- (=> Nat Cell), k :- Nat, j :- Nat] (=> (cfresh cells) (cfresh (sys-withdraw cells k j)))
  (intro h) (simp only [sys-withdraw]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl))
(a/theorem cfresh-reown [cells :- (=> Nat Cell), m :- Nat, k :- Nat] (=> (cfresh cells) (cfresh (sys-reown cells m k)))
  (intro h) (simp only [sys-reown]) (apply (cfresh-mono cells m _ h)) (intro hl) (exact hl) (rfl) (rfl))
(a/theorem cfresh-disown [cells :- (=> Nat Cell), k :- Nat, m :- Nat] (=> (cfresh cells) (cfresh (sys-disown cells k m)))
  (intro h) (simp only [sys-disown]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl))
(a/theorem cfresh-xfer-reserve [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, n :- (List Nat)] (=> (cfresh cells) (cfresh (sys-xfer-reserve cells m k2 n)))
  (intro h) (cases hx (xfer-reserve-ok cells m k2 n))
  (case [false] (simp only [sys-xfer-reserve hx]) (exact h))
  (case [true] (simp only [sys-xfer-reserve hx]) (exact (cfresh-accept cells k2 m h))))
(a/theorem cfresh-xfer-move [cells :- (=> Nat Cell), m :- Nat, k2 :- Nat, worlds :- (List Nat)] (=> (cfresh cells) (cfresh (sys-xfer-move cells m k2 worlds)))
  (intro h) (cases hx (xfer-move-ok cells m k2 worlds))
  (case [false] (simp only [sys-xfer-move hx]) (exact (cfresh-disown cells k2 m h)))
  (case [true] (simp only [sys-xfer-move hx xfer-old])
    (exact (cfresh-reown _ m k2 (cfresh-complete _ _ (cfresh-disown cells _ m h))))))
(a/theorem cfresh-own [cells :- (=> Nat Cell), k :- Nat, s :- Nat, m :- Nat] (=> (cfresh cells) (cfresh (sys-own cells k s m)))
  (intro h) (simp only [sys-own]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl))
(a/theorem cfresh-owned-done [cells :- (=> Nat Cell), k :- Nat, s :- Nat, c :- Nat] (=> (cfresh cells) (cfresh (sys-owned-done cells k s c)))
  (intro h) (simp only [sys-owned-done]) (apply (cfresh-complete _ k)) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl))
(a/theorem cfresh-drain [cells :- (=> Nat Cell), k :- Nat] (=> (cfresh cells) (cfresh (sys-drain cells k)))
  (intro h) (cases hu (:unborn (cells k)))
  (case [true] (simp only [sys-drain hu]) (exact h))
  (case [false] (simp only [sys-drain hu]) (apply (cfresh-complete _ k)) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl)))
(a/theorem cfresh-retire [cells :- (=> Nat Cell), k :- Nat, v :- Nat] (=> (cfresh cells) (cfresh (sys-retire cells k v)))
  (intro h) (cases hr (:rpend (cells k)))
  (case [false] (simp only [sys-retire hr]) (exact h))
  (case [true] (simp only [sys-retire hr]) (apply (cfresh-mono cells k _ h)) (intro hl) (exact hl) (rfl) (rfl)))

(a/theorem pfresh-none [pubs :- (=> Nat Pub)] (=> (forall [p :- Nat] (= (:live (pubs p)) false)) (pfresh pubs))
  (intro h) (simp only [pfresh]) (intros p hl) (rw [(h p)] at hl) (cases hl))
;; a publication is made by a live cell, which is not index 0
(a/theorem pfresh-publish [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), k :- Nat, p :- Nat, st :- Nat, kont :- Nat, fresh :- Nat]
  (=> (cfresh cells) (= (:live (cells k)) true) (pfresh pubs) (pfresh (pubs-publish cells pubs k p st kont fresh)))
  (intros hc hlk hp)
  (simp only [cfresh] at hc)
  (have hcl := (And.left hc))
  (simp only [cfresh-live] at hcl)
  (have hk0 := (And.right (hcl k hlk)))
  (cases ha (:accepted (world-step (:world (cells k)) (publish-item st kont fresh))))
  (case [false] (simp only [pubs-publish ha]) (exact hp))
  (case [true]
    (simp only [pfresh] at hp)
    (simp only [pfresh])
    (intros q hl)
    (cases hqp (Nat.beq q p))
    (case [false]
      (simp only [pubs-publish ha fupd hqp] at hl)
      (simp only [pubs-publish ha fupd hqp])
      (exact (hp q hl)))
    (case [true]
      (have e (= q p)) (exact (Nat.eq_of_beq_eq_true hqp))
      (rw [e])
      (simp only [pubs-publish ha fupd-same])
      (exact (And.intro True.intro hk0)))))
(a/theorem pfresh-dispose [pubs :- (=> Nat Pub), p :- Nat] (=> (pfresh pubs) (pfresh (pubs-dispose pubs p)))
  (intro hp)
  (simp only [pfresh] at hp)
  (simp only [pfresh])
  (intros q hl)
  (cases hqp (Nat.beq q p))
  (case [false]
    (simp only [pubs-dispose fupd hqp] at hl)
    (simp only [pubs-dispose fupd hqp])
    (exact (hp q hl)))
  (case [true]
    (have e (= q p)) (exact (Nat.eq_of_beq_eq_true hqp))
    (rw [e] at hl)
    (simp only [pubs-dispose fupd-same] at hl)
    (simp at hl)))

;; T24 checks the observation origin independently of the ownership path
;; to the target. A capability for a child is consumed in its parent.
(a/defn cleanup-owned-join [cells :- (=> Nat Cell), world :- Nat, origin :- Nat, target :- Nat, fuel :- (List Nat)] Bool
  (Bool.and (Nat.beq world origin)
            (Bool.and (Bool.not (Nat.beq target world)) (owned-under cells world target fuel))))

(a/theorem cleanup-copied-origin-refused [cells :- (=> Nat Cell), child :- Nat, parent :- Nat, target :- Nat, fuel :- (List Nat)]
  (=> (= (Nat.beq child parent) false)
      (= (cleanup-owned-join cells child parent target fuel) false))
  (intro h) (simp only [cleanup-owned-join h Bool.false_and]))

(a/theorem cleanup-parent-can-join-child [cells :- (=> Nat Cell), child :- Nat, parent :- Nat]
  (=> (= (Nat.beq child parent) false) (= (:owner (cells child)) parent)
      (= (cleanup-owned-join cells parent parent child (List.cons Nat child (List.nil Nat))) true))
  (intros hn ho)
  (simp only [cleanup-owned-join owned-under ho hn Nat.beq_refl Bool.not_false Bool.true_and Bool.false_or]))

;; Physical declaration evidence outlives the live Z row. Its source
;; is the owner's accepted arm transition; a copied row cannot declare O.
(a/defn native-arm-witness [id :- Nat, z :- ResRow] Bool
  (Bool.and (Nat.beq id (:id z)) (Bool.and (Nat.beq (:kind z) rk-op) (Nat.beq (:phase z) rp-armed))))

(a/defn declared-descendant [op :- CleanupDeclaration] Bool
  (match (:lineage op)
    nil false
    (cons target parents)
    (Bool.and (Nat.beq target (:owner op))
              (Bool.and (Bool.not (Nat.beq target (:origin op))) (nat-mem (:origin op) parents)))))

(a/defn declared-target [op :- CleanupDeclaration, q :- CleanupWait, arms :- (List ResRow)] Bool
  (Bool.and (Bool.and (declared-descendant op) (Bool.not (Nat.beq (:identity op) 0)))
    (Bool.and (Nat.beq (:identity op) (:operation q))
      (Bool.and (Nat.beq (:origin op) (:origin (:token q)))
        (Bool.and (Nat.beq (:owner op) (:owner-world q))
          (Bool.and (Nat.beq (:resource op) (:resource q))
                    (Bool.or (Nat.beq (:resource op) 0) (tbl-any (native-arm-witness (:resource op)) arms))))))))

(a/defn cleanup-observable [live :- Bool, terminal :- Bool, adapter :- AdapterState] Bool
  (Bool.or live (Bool.or terminal (adapter-settled adapter))))

(a/theorem completed-declaration-observable [adapter :- AdapterState]
  (= (cleanup-observable false true adapter) true)
  (simp only [cleanup-observable Bool.true_or Bool.false_or]))

(a/theorem cached-declaration-observable [value :- Nat]
  (= (cleanup-observable false false (AdapterState.settled value)) true) (rfl))

(a/theorem declared-resource-must-match [op :- CleanupDeclaration, q :- CleanupWait, arms :- (List ResRow)]
  (=> (= (Nat.beq (:resource op) (:resource q)) false) (= (declared-target op q arms) false))
  (intro h) (simp only [declared-target h Bool.false_and Bool.and_false]))

(a/defn family-cleanup-await [cells :- (=> Nat Cell), world :- Nat, stamp :- Nat,
                              q :- CleanupWait, fuel :- (List Nat), op :- CleanupDeclaration,
                              adapter :- AdapterState, terminal :- Bool, arms :- (List ResRow)] Outcome
  (let [c (cells world)
        live (cleanup-owned-join cells world (:origin op) (:owner op) fuel)
        admitted (Bool.and (declared-target op q arms)
                           (Bool.and (cleanup-observable live terminal adapter)
                             (if (:joining q) (Bool.not (Bool.or terminal (adapter-settled adapter)))
                                 (Bool.or terminal (adapter-settled adapter)))))]
    (if (Bool.or (:unborn c) (:rpend c)) (refuse (:world c))
      (t24-await (:world c) stamp world admitted q))))

(a/defn family-cleanup-complete [cells :- (=> Nat Cell), world :- Nat, token :- CleanupToken, failed :- Bool] Outcome
  (let [c (cells world)]
    (if (Bool.or (:unborn c) (:rpend c)) (refuse (:world c))
      (t25-complete (:world c) world token failed))))

;; The selected cell receives the normalized outcome. A parent and a fork
;; may carry identical descriptors at the cut and consume them separately.
(a/inductive LexicalItem []
  (register [stamp Nat] [region Nat])
  (enter [stamp Nat] [body FinalizerBody])
  (wait [stamp Nat] [waiter CleanupWait] [fuel (List Nat)] [op CleanupDeclaration]
        [adapter AdapterState] [terminal Bool] [arms (List ResRow)])
  (deliver [token CleanupToken] [failed Bool])
  (exit [stamp Nat] [region Nat] [failed Bool] [value Nat] [requested Bool]))

(a/defn family-lexical-raw [cells :- (=> Nat Cell), k :- Nat, it :- LexicalItem] Outcome
  (let [c (cells k) w (:world c)]
    (if (Bool.or (:unborn c) (:rpend c)) (refuse w)
      (match it
        (register st region) (register-lexical-region w st region)
        (enter st b) (t23-enter w st b)
        (wait st q fuel op adapter terminal ids) (family-cleanup-await cells k st q fuel op adapter terminal ids)
        (deliver token failed) (family-cleanup-complete cells k token failed)
        (exit st region failed value requested) (:step (t26-finish w st region failed value requested))))))

(a/defn sys-lexical-step [cells :- (=> Nat Cell), k :- Nat, it :- LexicalItem] (=> Nat Cell)
  (fupd cells k (merge-cell (cells k) (:world (then-rule-r (family-lexical-raw cells k it))))))

(a/theorem lexical-other-world-unchanged [cells :- (=> Nat Cell), k :- Nat, j :- Nat, it :- LexicalItem]
  (=> (Not (= j k)) (= (sys-lexical-step cells k it j) (cells j)))
  (intro h) (simp only [sys-lexical-step fupd (nbeq-ne j k h)]))

;; the child's runs and their lexical descriptors are those of the parent's world, derived (`derive-world`: its
;; `inherit` may demote what only the parent's own publications held)
(a/theorem fork-inherits-lexical-descriptors [c :- Cell, k :- Nat, owner :- Nat, mergeable :- Bool, rid :- Nat]
  (= (run-find (:world (fork-cell c k owner mergeable)) rid) (run-find (derive-world (:world c) 0) rid))
  (rfl))

;; At a drained family checkpoint use the C1 readiness predicate for local
;; retirement, resource normalization and completed/collected children. The
;; owner cannot publish the close until even its queued acknowledgements ran.
(a/defn family-close-ready [cells :- (=> Nat Cell), k :- Nat, ledger :- CloseLedger] Bool
  (terminal-close ledger (complete-ready cells k)))

(a/theorem family-close-ready-sound [cells :- (=> Nat Cell), k :- Nat, ledger :- CloseLedger]
  (=> (debt-balanced ledger) (= (family-close-ready cells k ledger) true)
      (And (= (complete-ready cells k) true) (= (:tokens ledger) (List.nil Nat))))
  (intros h hr) (exact (terminal-close-sound ledger (complete-ready cells k) h hr)))

(a/defn family-child-ack [cells :- (=> Nat Cell), child-of :- (=> Nat Nat), ledger :- CloseLedger, token :- Nat] CloseLedger
  (if (kid-done cells (child-of token)) (close-ack ledger token) ledger))

(a/theorem family-child-ack-balanced [cells :- (=> Nat Cell), child-of :- (=> Nat Nat), ledger :- CloseLedger, token :- Nat]
  (=> (debt-balanced ledger) (debt-balanced (family-child-ack cells child-of ledger token)))
  (intro h) (cases hd (kid-done cells (child-of token)))
  (case [false] (simp only [family-child-ack hd]) (exact h))
  (case [true] (simp only [family-child-ack hd]) (exact (ack-balanced ledger token h))))

(a/defn family-publish-close [cells :- (=> Nat Cell), k :- Nat, ledger :- CloseLedger] (=> Nat Cell)
  (if (family-close-ready cells k ledger)
    (fupd cells k (complete-cell (cells k))) cells))

(a/theorem published-close-sound [cells :- (=> Nat Cell), k :- Nat, ledger :- CloseLedger]
  (=> (debt-balanced ledger) (= (:complete (cells k)) false)
      (= (:complete (family-publish-close cells k ledger k)) true)
      (And (= (complete-ready cells k) true) (= (:tokens ledger) (List.nil Nat))))
  (intros debt before after)
  (cases ready (family-close-ready cells k ledger))
  (case [false] (simp [family-publish-close ready before] at after))
  (case [true] (exact (family-close-ready-sound cells k ledger debt ready))))
