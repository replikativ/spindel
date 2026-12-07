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

;; ---------------------------------------------------------------------------
;; L1: a layer-1 item in world k

;; C2 seal (spec §9, Z#74): a sealed world refuses, inside the item, the host items that change a source (T2 write, T27 rerun
;; and swap, deliver, post, semaphore release, append, close) or re-own a task (detach, §4.4 of the 0.2 cut): an
;; {:accepted false} entry, as a closed source's), so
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
    (detach k s) true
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
    (inherit z) false
    (router-create st x) false
    (router-create-top sc x) false
    (router-sealed sc x v) false
    (router-sub st x d dec v a) false
    (router-serve x d s v) false
    (router-stage x tag v) false
    (router-ev x as) false))
(a/defn seal-shut [sealed :- Bool, w :- World, it :- Item] Bool
  (Bool.and sealed (Bool.and (seal-item it) (Bool.not (slice-held w)))))
;; the world after item `it` in a cell sealed or not: a refused item changes nothing
(a/defn cstep [sealed :- Bool, w :- World, it :- Item] World
  (if (seal-shut sealed w it) w (:world (world-step w it))))

(a/defn cell-step [c :- Cell, it :- Item] Cell
  (Cell.mk (cstep (:sealed c) (:world c) it) (:live c) (:parent c) (:owner c) (:dormant c)
           (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))

(a/defn sys-step [cells :- (=> Nat Cell), k :- Nat, it :- Item] (=> Nat Cell)
  (fupd cells k (cell-step (cells k) it)))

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

;; the cut of a derivation: base := the allocator (a released world is not derived from: unchanged)
(a/defn cut-world [w :- World] World (if (:released w) w (set-base w (:next-id w))))

;; §8.1 F6 (Z#77): a derived world that holds runs of fork-local tasks retires them at its first entry (T28) and
;; only then collects what only the parent's roots held (`retire-cell`: `[:retire-local]`, then `inherit`); its
;; world at creation is the base with the cut set (`cut-world`). Any other derived world starts with `inherit` at once,
;; after the cut. `inherit` zeroes the inherited rows' handle counts (spindel.engine `inherit-zero`).
(a/defn derive-world [w :- World, z :- Nat] World (if (has-local w) (cut-world w) (inherit-world (cut-world w) z)))

(a/defn fork-cell [c :- Cell, k :- Nat, owner-world :- Nat, mergeable :- Bool] Cell
  (Cell.mk (derive-world (:world c) 0) true k owner-world (nat-app (res-ids (:res (:world c))) (:dormant c)) false 0 (List.nil Nat) false (List.nil Join) (marker-ids (:world c)) false (has-local (:world c)) (derive-world (:world c) 0) mergeable true))

(a/defn sys-fork [cells :- (=> Nat Cell), k :- Nat, m :- Nat, owner-world :- Nat, mergeable :- Bool] (=> Nat Cell)
  (if (:unborn (cells k)) cells (fupd cells m (fork-cell (cells k) k owner-world mergeable))))

;; ---------------------------------------------------------------------------
;; L4: the fix-up of a fork's inherited resources, as layer-1 items

(a/defn fire-ack [w :- World, z :- Nat, tag :- Nat, v :- Nat] World
  (:world (world-step (:world (world-step w (Item.resource-fire z tag v))) (Item.resource-ack z))))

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

(a/defn wake-cell [c :- Cell] Cell
  (Cell.mk (wake-all (:world c) (:dormant c)) (:live c) (:parent c) (:owner c) (List.nil Nat)
           (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))

;; an unborn instance is not woken: its inherited work waits for `activate` (S3)
(a/defn sys-wake [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell)
  (if (:unborn (cells k)) cells (fupd cells k (wake-cell (cells k)))))

;; an id taken by a sibling world of the family (spindel.skip, oracle `skip-to`): the cell's world skips
;; it. While a fork-local retirement is pending the creation snapshot moves with it, so `rinv` (no item
;; reached the world) still holds; nothing else of the cell changes.
(a/defn skip-cell [c :- Cell] Cell
  (Cell.mk (bump (:world c)) (:live c) (:parent c) (:owner c) (:dormant c)
           (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c)
           (if (:rpend c) (bump (:rworld c)) (:rworld c)) (:mergeable c) (:used c)))
(a/defn sys-skip [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell) (fupd cells k (skip-cell (cells k))))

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
;; generic ingress (`SysReach.step`, `sys-item`): a host `release-world` of an unborn cell is its E4 release, never
;; T21 (the engine's `release-world*` takes the E4 branch while W-UNBORN; a released one refuses)
(a/defn release-item [it :- Item] Bool
  (match it
    (create-source st kind v fresh) false
    (create-source-top scope kind v fresh) false
    (write x v) false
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
    (deliver x v) false
    (post x v) false
    (take st x k fresh) false
    (release x) false
    (finalize r) false
    (cancel r) false
    (release-world) true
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
    (append x v t) false
    (close x tag v) false
    (finally-leave st) false
    (own s m) false
    (owned-done s c) false
    (drain ids) false
    (retire-local v) false
    (reject st x) false
    (rerun c) false
    (inherit z) false
    (router-create st x) false
    (router-create-top sc x) false
    (router-sealed sc x v) false
    (router-sub st x d dec v a) false
    (router-serve x d s v) false
    (router-stage x tag v) false
    (router-ev x as) false))
(a/defn unborn-release [c :- Cell, it :- Item] Bool (Bool.and (:unborn c) (release-item it)))
;; the fire of an unborn cell's pending savepoint is `sys-activate`'s alone (the owed obligations, the unborn
;; flag, the fire and the birth together, as the engine's `activate!` under its gate): generic ingress refuses it
(a/defn fired-res [it :- Item] Nat
  (match it
    (create-source st kind v fresh) 0
    (create-source-top scope kind v fresh) 0
    (write x v) 0
    (track st x k fresh) 0
    (observe d cb fresh) 0
    (unobserve e) 0
    (fire e tag val) 0
    (resource-ack z) 0
    (arm st kind k fresh) 0
    (resource-fire z tag val) z
    (handle-drop x) 0
    (pin x) 0
    (unpin x) 0
    (create-comp st c i b) 0
    (create-comp-top sc c i b) 0
    (spawn st b fresh ins loc) 0
    (spawn-top sc b fresh ins loc) 0
    (start c fresh) 0
    (await st ds m k fresh mine) 0
    (dispatch-comp c fresh) 0
    (complete st tag val chg) 0
    (schedule r) 0
    (host-await d fresh) 0
    (host-unawait e) 0
    (handle-new x) 0
    (deliver x v) 0
    (post x v) 0
    (take st x k fresh) 0
    (release x) 0
    (finalize r) 0
    (cancel r) 0
    (release-world) 0
    (open-scope st s) 0
    (close-scope s) 0
    (detach k s) 0
    (finally-enter st) 0
    (finally-exit st) 0
    (slice-exit r) 0
    (create-link st l) 0
    (create-link-top sc l) 0
    (link-demand l k) 0
    (link-realize l tag v n) 0
    (append x v t) 0
    (close x tag v) 0
    (finally-leave st) 0
    (own s m) 0
    (owned-done s c) 0
    (drain ids) 0
    (retire-local v) 0
    (reject st x) 0
    (rerun c) 0
    (inherit z) 0
    (router-create st x) 0
    (router-create-top sc x) 0
    (router-sealed sc x v) 0
    (router-sub st x d dec v a) 0
    (router-serve x d s v) 0
    (router-stage x tag v) 0
    (router-ev x as) 0))
(a/defn pending-fire [c :- Cell, it :- Item] Bool
  (Bool.and (:unborn c) (Bool.and (Bool.not (Nat.beq (:pending c) 0)) (Nat.beq (fired-res it) (:pending c)))))
(a/defn sys-item [cells :- (=> Nat Cell), k :- Nat, it :- Item] (=> Nat Cell)
  (if (unborn-release (cells k) it) (sys-release-unborn cells k)
      (if (pending-fire (cells k) it) cells (sys-step cells k it))))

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

;; ---------------------------------------------------------------------------
;; L3: the `(fork)` effect of the run with stamp `st`. The parent's world is unchanged (its run
;; keeps the slice and continues with [:parent child]). In the child the run's copy is parked at
;; the effect and resumed with `v` = [:child nil]: a resource it arms, fired and acknowledged at
;; once, so the run is active outside its slice and the child's first item for it is `schedule`.
;; The fork resource is not dormant; the parent's armed resources are.

(a/defn fork-effect-world [w :- World, st :- Nat, kont :- Nat, v :- Nat] World
  (fire-ack (:world (world-step w (Item.arm st rk-offload kont (:next-id w)))) (:next-id w) res-ok v))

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

;; ---------------------------------------------------------------------------
;; L7 (S3): instantiate. A new unborn cell m from the publication's basis; its pending
;; activation is the savepoint's resource.

;; the instance's world: the basis, unborn (E4: the engine's W-UNBORN, until the activation's fire clears it), derived
;; (`derive-world`), its pending activation the savepoint's resource (root 5)
(a/defn inst-world [b :- Pub] World (derive-world (set-unborn (:basis b) true) (:res b)))
(a/defn inst-cell [b :- Pub, owner-world :- Nat] Cell
  (Cell.mk (inst-world b) true (:cell b) owner-world (res-ids (:res (:basis b))) true (:res b) (List.nil Nat) false (List.nil Join) (marker-ids (:basis b)) false (has-local (:basis b)) (inst-world b) false true))

(a/defn sys-instantiate [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner-world :- Nat] (=> Nat Cell)
  (fupd cells m (inst-cell (pubs p) owner-world)))

;; ---------------------------------------------------------------------------
;; L8 (S4): activate. The pending savepoint fires with `ok v`; the other inherited resources are settled.

;; the engine's guard (`activate!`): refused unless the world is unborn and its pending activation is armed
;; (`sp-res`: else `:missing`, as when the run that took the savepoint was cancelled); then the fire is accepted
;; (`act-due`: T18 accepts an armed resource) and the cell is born. A refused activation leaves it unborn, its
;; owed obligations intact
(a/defn act-ok [c :- Cell] Bool
  (Bool.and (:unborn c) (Bool.and (Bool.and (Bool.not (Nat.beq (:pending c) 0)) (Bool.not (:sealed c)))
                                  (Bool.and (Bool.not (:released (:world c))) (act-due (:world c) (:pending c))))))

;; the pending activation ends with its fire (the engine clears W-PENDING-ACT as it fires): `inherit 0` after
;; fire-ack, while the savepoint no longer retains its run either way; an unborn instance runs nothing, so it
;; has published nothing of its own (the own publications are empty since `inst-world`, or since its retirement's
;; `inherit` when it held fork-local runs: activation waits for `rpend` to clear). The fire of the pending savepoint
;; clears `unborn` and runs the router obligations owed while unborn first (spindel.engine `t-resource-fire`, `act-owed`)
(a/defn act-world [c :- Cell, v :- Nat] World (wake-all (inherit-world (fire-ack (:world c) (:pending c) res-ok v) 0) (:dormant c)))
(a/defn act-cell [c :- Cell, v :- Nat] Cell
  (Cell.mk (act-world c v) (:live c) (:parent c) (:owner c)
           (List.nil Nat) false 0 (:kids c) (:complete c) (:joins c) (:norm c) (:sealed c) (:rpend c) (:rworld c) (:mergeable c) (:used c)))

(a/defn sys-activate [cells :- (=> Nat Cell), m :- Nat, v :- Nat] (=> Nat Cell)
  (if (act-ok (cells m)) (fupd cells m (act-cell (cells m) v)) cells))

;; ---------------------------------------------------------------------------
;; L9 (S7): abandon. The publishing run of a pending publication is cancelled (T14): the publication ends
;; (`:abandoned`) and keeps its basis, which still instantiates (S3; S8 of an ended publication is S3).
;; Of a publication that is not pending, abandon changes nothing. S9 dispose: a pending one is abandoned first,
;; then the basis goes (`pubs-dispose`: no longer live, so it instantiates no more).

(a/defn sys-abandon [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat] (=> Nat Cell)
  (if (pub-pending cells pubs p) (sys-step cells (:cell (pubs p)) (Item.cancel (:run (pubs p)))) cells))

(a/defn pubs-dispose [pubs :- (=> Nat Pub), p :- Nat] (=> Nat Pub)
  (fupd pubs p (Pub.mk (:cell (pubs p)) (:res (pubs p)) (:run (pubs p)) (:basis (pubs p)) false (:used (pubs p)))))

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

;; ---- the default resolver is today's L12: no conflict, and every write accepted
(a/defn wr [c :- World, ds :- (List Nat)] (List Item)
  (match ds nil (List.nil Item) (cons x t) (List.cons Item (Item.write x (state-of c x)) (wr c t))))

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

;; the engine's merge!: the parent side, then the child is released (T21 in it); refused (k = m included:
;; merge! of a world into itself is refused), the system is unchanged
(a/defn merge-acc [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))] Bool
  (merge-ok (:world (cells k)) (:world (cells m)) (:rworld (cells m)) rv (merge-admission cells k m)))
(a/defn sys-merge-release [cells :- (=> Nat Cell), k :- Nat, m :- Nat, rv :- (=> Nat Nat Nat Nat (Option Nat))]
  (=> Nat Cell)
  (if (merge-acc cells k m rv) (sys-step (sys-merge cells k m rv) m (Item.release-world)) cells))

;; C2 seal (spec §9) of cell k: irreversible; the sealed cell refuses `seal-item`s outside a slice (`cstep`)
(a/defn seal-cell [c :- Cell] Cell
  (Cell.mk (:world c) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) true (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-seal [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell) (fupd cells k (seal-cell (cells k))))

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

;; ---------------------------------------------------------------------------
;; C1 completion soundness (W1): a live complete cell is ready (released and: unborn, or no run left
;; and every accepted child complete or collected), through every system operation. The layer-1
;; part a step needs is `wq`: a step keeps a released world released and a quiet world quiet
;; (`HQ`, the premise named in notes/history/PLAN.md C1).

(a/defn wq [w :- World, w2 :- World] Prop
  (And (=> (= (:released w) true) (= (:released w2) true))
       (=> (= (world-quiet w) true) (= (world-quiet w2) true))))

;; ---- the invariant
(a/defn cinv [cells :- (=> Nat Cell)] Prop
  (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (:complete (cells k)) true) (= (complete-ready cells k) true))))
(a/defn kid-done-c [c :- Cell] Bool (Bool.or (Bool.not (:live c)) (:complete c)))
(a/defn nat-ne [m :- Nat, x :- Nat] Bool (Bool.not (Nat.beq x m)))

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

;; ---- the cell-level relation: released stays; a born cell's quiet world stays quiet
(a/defn wqc [c :- Cell, w2 :- World] Prop
  (And (=> (= (:released (:world c)) true) (= (:released w2) true))
       (=> (= (:unborn c) false) (= (world-quiet (:world c)) true) (= (world-quiet w2) true))))
(a/defn jnp [j :- Join] Bool (Bool.not (jpend j)))
(a/defn jids [js :- (List Join)] (List Nat) (tbl-ids join-id js))
(a/defn jl-one [n :- Nat, j :- Join] Bool (Bool.and (Nat.blt (:id j) n) (Nat.blt 0 (:target j))))
(a/defn jl-ok [js :- (List Join)] Bool (Bool.and (nat-nodup (jids js)) (tbl-all (jl-one (List.length js)) js)))
(a/defn jok [c :- Cell] Bool (Bool.and (Bool.or (Bool.not (:complete c)) (tbl-all jnp (:joins c))) (jl-ok (:joins c))))
(a/defn jinv [cells :- (=> Nat Cell)] Prop (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (jok (cells k)) true))))

;; ---- delivery: after sys-deliver every pending join waits on an incomplete target
(a/defn jdp [w :- World, j :- Join] Bool (Bool.or (jnp j) (Bool.not (task-complete w (:target j)))))

;; ---- delivery at most once: a join that is not pending stays as it is, and join ids are distinct
(a/defn jkeep [js :- (List Join), js2 :- (List Join)] Prop
  (forall [j :- Join] (=> (List.Mem j js) (= (jpend j) false) (List.Mem j js2))))

;; ---------------------------------------------------------------------------
;; C1c stage B, proof stage: the owned-fork operations at layer 2. They are layer-1 items (spindel.owned), so the
;; layer-1 facts (`hb-world`: chain-to-marks-waiting, quiet-world-inv and released kept) are those of every step: step-chain-to-marks-waiting, step-quiet-world-inv, step-released.

(a/defn hb-world [w :- World, w2 :- World] Prop
  (And (=> (= (chain-to-marks-waiting w) true) (= (chain-to-marks-waiting w2) true))
       (And (=> (= (quiet-world-inv w) true) (= (quiet-world-inv w2) true))
            (=> (= (chain-to-marks-waiting w) true) (= (:released w) true) (= (:released w2) true)))))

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

;; ---------------------------------------------------------------------------
;; C2 R2: `descendant?` over lineage: d is a or a fork (transitively) of a, within the fuel (one parent
;; step per element). Ownership is not lineage: a transfer changes no `parent`, so no answer.
(a/defn descendant [cells :- (=> Nat Cell), a :- Nat, d :- Nat, n :- (List Nat)] Bool
  (match n nil (Nat.beq d a)
         (cons h t) (Bool.or (Nat.beq d a) (descendant cells a (:parent (cells d)) t))))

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

;; C2 unseal (dvergr merge-room aborts on a conflict and keeps working in the fork): the flag only gates
;; host items and merge, so clearing it keeps every invariant. Refused in a released world (a merged one
;; is released).
(a/defn unseal-cell [c :- Cell] Cell
  (Cell.mk (:world c) (:live c) (:parent c) (:owner c) (:dormant c) (:unborn c) (:pending c) (:kids c) (:complete c) (:joins c) (:norm c) false (:rpend c) (:rworld c) (:mergeable c) (:used c)))
(a/defn sys-unseal [cells :- (=> Nat Cell), k :- Nat] (=> Nat Cell)
  (if (:released (:world (cells k))) cells (fupd cells k (unseal-cell (cells k)))))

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

;; ---- refusals: the `(fork)` effect of a fork-local run; instantiate of a fork-local run's publication
(a/defn fe-local [w :- World, st :- Nat] Bool (match (tok-run w st) none false (some r) (run-of-local w r)))
(a/defn sys-fork-effect-g [cells :- (=> Nat Cell), k :- Nat, m :- Nat, st :- Nat, kont :- Nat, v :- Nat]
  (=> Nat Cell)
  (if (fe-local (:world (cells k)) st) cells (sys-fork-effect cells k m st kont v)))
(a/defn pub-local [b :- Pub] Bool (match (run-find (:basis b) (:run b)) none false (some r) (run-of-local (:basis b) r)))
(a/defn sys-instantiate-g [cells :- (=> Nat Cell), pubs :- (=> Nat Pub), p :- Nat, m :- Nat, owner-world :- Nat] (=> Nat Cell)
  (if (pub-local (pubs p)) cells (sys-instantiate cells pubs p m owner-world)))

;; ---- LOC3: while the retirement is pending, a cell's world is the world it was made with
(a/defn rinv [cells :- (=> Nat Cell)] Prop
  (forall [k :- Nat] (=> (= (:rpend (cells k)) true) (= (:world (cells k)) (:rworld (cells k))))))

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

;; T24 checks the observation origin independently of the ownership path
;; to the target. A capability for a child is consumed in its parent.
(a/defn cleanup-owned-join [cells :- (=> Nat Cell), world :- Nat, origin :- Nat, target :- Nat, fuel :- (List Nat)] Bool
  (Bool.and (Nat.beq world origin)
            (Bool.and (Bool.not (Nat.beq target world)) (owned-under cells world target fuel))))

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

;; At a drained family checkpoint use the C1 readiness predicate for local
;; retirement, resource normalization and completed/collected children. The
;; owner cannot publish the close until even its queued acknowledgements ran.
(a/defn family-close-ready [cells :- (=> Nat Cell), k :- Nat, ledger :- CloseLedger] Bool
  (terminal-close ledger (complete-ready cells k)))

(a/defn family-child-ack [cells :- (=> Nat Cell), child-of :- (=> Nat Nat), ledger :- CloseLedger, token :- Nat] CloseLedger
  (if (kid-done cells (child-of token)) (close-ack ledger token) ledger))

(a/defn family-publish-close [cells :- (=> Nat Cell), k :- Nat, ledger :- CloseLedger] (=> Nat Cell)
  (if (family-close-ready cells k ledger)
    (fupd cells k (complete-cell (cells k))) cells))
