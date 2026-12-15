(ns ^:ansatz/lean spindel.engine
  "Layer-1 transitions that create runs and wire activations (spec v1.5.1 §5.1) and the
  model's step `world-step w item = then-rule-r (raw w item)`: an accepted raw outcome is followed
  by Rule R (`rule/rule-r`), a refusal is the input world. Kernel-checked, Init only.

  Parts:
    A  fresh-row inserts: `cred-ok-mono`/`deb-ok-mono`, `inv-<p>-ins-fresh` for scope, run,
       task, act, comp; `insert-edge-checked` (inserts only when the endpoints exist: the
       guards make it true, the lemma needs no guard bookkeeping)
    B  `add-run-scope` (run R = next-id, stamp R, its run scope R + 1); §3.4 reactive
       demand (`demand-reactive`): visit a cached debtor, check its version, then restore
       the creditor's edges. `spindel.progress.validation` proves the worklist empties.
       The read-only predicate `valid-idle` is also used by T6's readiness test.
    C  T4 spawn (task, run, run scope; Z#26 parent = the owner scope or 0), T5 start (fresh or
       invalid idle; parent 0), T3 create-comp (absent / adopt / replace)
    D  T11 dispatch (needs-run, eligible; E = earliest fired dep edge in (effect index, id) order, Z#59; predecessor
       cancel(R, replace); dep edges created after E removed (siblings at E's site too, Z#59), baselines to adoption (Z#21), creations split
       basis/adoption; E consumed: restart re-arms with the OLD baseline (Z#22), resume with
       the new one; removed when the debtor is final, on resume and restart (Z#39); new run
       at E.at + 1 or 0 (Z#12))
    E  settle (§4.5.2: changed fires the out-edges, Z#20 delivers to current members in both
       cases, observe edges deliver and host waits are consumed (Z#9, Z#27), unchanged
       settles cascade through a worklist) and T12 complete (current/stale computation run,
       task: result, Q10 child cancel, wait creditors and dep creditors fire; armed resources
       cancelled; cleanup[R] unless retirable; T13 by the cascade; T10 when final)
    F  T6 await (one/all/any; activation id always allocated, Z#28; member edges per distinct
       debtor, a duplicate debtor one edge at several indices, Z#7; site edge reuse; fast path;
       park unless resumed; T10 on final debtors; ::cycle refusal), T22 host-await/unawait,
       T8 with validation and the Z#15 initial delivery, the scheduling choice, handle-new
       (Z#29), and the `any`/`all` loser cancel (`cancel-losers`, run after every accepted raw
       item; Z#61 fail-fast `all`)
    F2 source operations (§4.3: deliver, post, take = take/acquire, release), finally regions
       (B3: finally-enter/-exit), the `finalize R` cleanup slice (B8), host cancel (T14),
       open/close-scope (T16), detach (Q10), release-world (T21), B8 refusals (`in-cleanup`)
    F3 C0 async sequences (§4.3 link/stream, §8.1): create-link (a pull head, owned by the root
       scope; in a computation a basis creation, adopted like a re-spawn), streams as a T1 kind
       (`t1-create-source`/`t1-create-source-top`: the stream and its first tail link S + 1), link-demand (the
       realizer task in the root scope, handles 0; T14/T21 clear `rtask` at the realizer's cancel;
       `realizer-live` also checks it), T8 observe on a stream refused (`t8-observe`),
       link-realize (tag 1 next pull link, 0 end, 2 memoized error), append, close; built from
       source-ins, source-upd and rule.clj's `realize-link` (= deliver with a result,
       `deliver-raw-res`). T16's close-source ends a stream's tail first (`end-stream`), a
       demotion closes the streams of the basis (`end-basis`); a stream is not awaitable
       (`source-consuming`)
    G  `transition` (every Item), `raw` = loser cancel after transition, `world-step`, and the theorems
  Also: I12 ranks (`raise-run`: height adjustment before every new comp-comp dep edge of T6
  and of a reactivation; `ranks-ok`, checked by the tests after every step) and Blocked as
  the least fixpoint (`blocked-set` = spindel.reach's Derive via `derive-run-l`;
  `blocked-sound`, `blocked-complete`).

  Theorems (per transition `<t>`: `well-formed-<t>` = well-formed preserved, `<t>-refuse` = a
  refusal leaves the world unchanged; L4 for the whole step), for <t> in:
    t3-create, t3-create-top, t4-spawn, t4-spawn-top, t5-start, t6-await, t11-dispatch, t12-complete,
    t22-host-await, t22-host-unawait, t8-observe, t8-observe-any-kind, t-schedule, t-handle-new;
    t-deliver, t-post, t-take (+ -l4), t-release, t-finalize, t14-host-cancel, t21-release-world,
    t-open-scope (+ -l4), t-close-scope, t-detach, t-finally-enter / t-finally-exit (+ -l4),
    t-slice-exit; well-formed-deliver-fire; C0: t-create-link, t-create-link-top, t1-create-source,
    t1-create-source-top, t1-create-stream, t1-create-nonstream, t-link-demand, t-link-realize,
    t-append, t-close;
    well-formed-raise-loop, well-formed-raise-for, blocked-sound, blocked-complete; well-formed-transition, transition-refuse, transition-l4 (every
    constructor); well-formed-raw, raw-refuse, raw-l4 (with the loser cancel);
    step-refuse, step-l4 (invalid token -> (refuse w)), step-accepted,
    step-well-formed     well-formed w, rule-r-safe raw-world -> well-formed (world-step w it)
    step-i3      accepted, live converged before/after the last round's filter -> I3
    step-normalized, step-i4   ... and normalized (normalize (rule-r-last-input raw-world)) -> the
                 step's world is normalized and every non-done run is in its live set (I4)
  Premises of these per-step theorems: the flags of rule.clj, plus `settle-done`/`finalize-done` for the
  worklists. All are discharged for every step: live-converged (P1, spindel.retain
  `live-converged-all`), normalized (P2, spindel.progress.casc `rule-r-normalized-ok`), rule-r-safe /
  filter-safe (P3, spindel.inv.base `step-rule-r-safe`), cascade-done (P4, spindel.progress.casc
  `cascade-done-ok`), settle-done (spindel.progress.l5 `settle-done-ok`); finalize-done holds trivially (comp-final
  is false, so the worklist is [d]). The forms without premises are the bundle theorems
  (`step-well-formed-total`, spindel.inv.base; `inv-step`, spindel.top). The tests still check the flags.

  Readings (numbered; the rule.clj list continues to apply):
    B1. Demand (T6, T8, T22): only the reactive revalidation of a valid idle computation
        happens inside the transition (it allocates its edges after the item's own rows).
        Starting a fresh computation (T5) and re-running a needs-run one (T11) are
        separate items the engine issues next (\"the demanded debtor's first slice is the next
        step\"); the T5/T11 fresh-id order of the contract is then per item.
    B2. T5 on an idle computation with a result (invalid) steps its epoch, so it is dirty, not
        live, while the new run runs. A fresh computation (done-epoch none, idle or not, §2)
        starts without an epoch step. Validation never succeeds without a result.
    B3. T3 adoption and replacement leave handles unchanged (Z#29); creation sets 1. The item
        names the computation id (the engine's row id for the deterministic key); an absent
        id must be next-id. T3 does not validate an idle adoptee; demand does.
    B4. Eligibility (§4.5.7): every computation debtor of C is not dirty or is Blocked, the
        least fixpoint of §4.5.6 (`blocked-set`, Derive; spec answer: the engine uses it).
    B5. Z#30: settle fires every dep out-edge whose consumed version (`seen`, none counts as
        different) differs from D's version; otherwise only Z#20's delivery to a current
        member. Settle is triggered by a current completion and cascades to creditors whose
        last marked edge was unmarked; demotion and removal do not settle.
    B6. T6 parks the run (act parked, slice released) unless the fast path resumed the
        activation in the same commit; then the run stays active with its slice.
    B7. I12: ranks are maintained by height adjustment (`raise-run`) before T6 and a
        reactivation add a dep edge between computations; T6 refuses a cycle (a computation
        awaiting itself or one that reaches it through dep edges, which on a ranks-ok world is
        exactly \"the propagation reaches the debtor\"). A reactivation edge whose raise fails
        (a cycle through validity, not expected) is dropped together with its raise (`react-add`);
        `ranks-ok` is preserved by every step (spindel.inv.rank-step `step-ranks`).
    B8. T6 debtors: in a computation run a dep edge for computation, task and source
        debtors, a wait edge for a resource (Z#6); in a task run wait edges. Fast-ready: a
        live (or valid idle) computation, a completed task, a closed source, a delivered
        deferred, a fired resource, and (Z#31) a signal or cell, read at once (in a
        computation through its dep edge, like track; in a task as a snapshot whose wait edge
        goes with the resumed activation); an open deferred waits. Z#54: a mailbox or
        semaphore member is refused (`await-kind-refused` in transition; the engine logs an await on a
        mailbox as `take`), so no dep edge has a mailbox or semaphore debtor.
    B9. `any` losers (engine `cancel-losers!`): when an `any` activation of a TASK run
        resolved, or an `all` one failed fast at its first err slot (Z#61), and its run is not
        done, the tasks of `mine` (the activation's `spawned`) that are owned by the run's
        scope, still run and have no other out-edge are cancelled (ordinary cancel).
    B10. T22: the host-wait edge is consumed by the debtor's settle, a task's completion, a
        resource fire, at once when the debtor is fast-ready, or by the close of its source
        (Z#53, rule.clj `wake-closed`). Z#54: a host read of a mailbox or semaphore is refused
        (`deb-consuming` in transition).
    B11. T12 releases the adoption basis: the predecessor's suffix creations (at > E.at)
        that the new run did not re-adopt (re-creation or re-spawn moves an id back into the
        basis), and the basis creations a creation of the run rejected (`t-reject`, Z#83:
        `[:reject st x]` moves x from the basis to the adoption basis before the creation);
        and unrevisited entries from a body restart. Their running tasks are cancelled.
        Unrevisited prefix dep edges are unlinked before settling.
    B12. The scheduling choice gives the slice to an active, normal run when no run holds
        one; a cleanup slice is given by `finalize R` (Part F2).
    B13. Z#32: computations are never final (rule.clj `comp-final` is false): dep edges on
        computations are never finalized; T10 applies to tasks, deferreds, closed sources.
    B14. §5.2 re-spawn: in a computation run, `spawn` whose `fresh` names a task in C's basis
        or adoption basis adopts it (no allocation; the logged inputs must equal the task's
        `inputs`, else refused); the task moves to the basis at the new site. Otherwise
        `fresh` must be next-id (task, run, run scope). Captured inputs are lists of Nats on
        computations and tasks; T3's equal-inputs test is list equality.
    B15. A task spawned in a task run is owned by the run's current scope (the innermost open
        explicit scope it opened, else its run scope; engine `current-scope!`), computed as
        the largest open explicit scope reachable from the run scope through open explicit
        children. T3 creations keep the run scope (as the engine); T1 sources: B22.
    B16. deliver (§4.3): only an open, undelivered deferred (version 0). It is a write for
        state := v, version := 1, its dep/observe edges fire (Z#36: not a write, nothing is
        marked), every wait edge on it fires with ok v, then T10 (it is final).
    B17. post/release: refused on a closed source (read-only, T16); the waiter is the oldest
        (smallest id) armed wait edge on X whose activation's run is current and parked
        (stale runs skipped; a cancelled run's waiters left with its activation); it is
        served through T9 (ok v / ok 1). take = acquire on a semaphore: a body effect of a
        normal run; available -> consumed at once (version + 1, two ids allocated and not
        kept); otherwise a `one` activation and its wait edge, the run parks. Z#57: a closed
        mailbox/semaphore still hands out what is left; with nothing left the take fails at once
        with err ::closed (ids allocated, effect index + 1, the run keeps its slice: `take-ready`).
    B18. finally-enter/-exit/-leave are body items (engine `[:finally-enter st]`/`[:finally-exit st]`,
        C1 `[:finally-leave st]`: `finally-exit` turns the head region into a running clause, which
        `finally-leave` pops; between them a normal run's suspending effects are refused, B8).
        Regions open only in normal runs (B8: no finalizer adds one); the engine holds the
        regions' refs implicitly (closures), so a region is (F 0, at = effect-index, refs []).
        Z#35: `finalize R` gives the cleanup slice to a done, unwinding run with a region, when
        no run holds a slice; that one slice runs the whole chain innermost first, each
        region's exit a `finally-exit` (it pops the head region, committed at the block's
        start, so L2's measure drops per finalizer); after the last exit the outermost block
        still runs in the slice, and `slice-exit R` (the slice returns: R done, holding the
        slice, no region) releases it and runs T13. Z#40: a cleanup slice may only write,
        deliver, post, release and close: await/take/complete/finally-enter/open-scope need a
        normal run, and create-source/track/arm/spawn/create-comp are refused by transition
        (`in-cleanup`). Z#43: complete with an open region is refused by transition (`fins-open`).
        Z#44: host items (no token) are accepted while a slice is held: they are effects of
        the slice-holding run (D0); the model has no per-run attribution state, so nothing
        else changes (host cancel of the slice-holding run itself is refused, B19, Z#37).
    B19. Host cancel R: R is a task's run that is not done and holds no slice (Z#37); an
        ordinary T14 with cascade (Z#39: the task is final, its dep creditors get the error).
    B20. open-scope st s: s = fresh, a child of the run's current scope, a body effect of a
        normal run without an effect-index step (as the engine). close-scope s: T16 on an
        explicit scope, no token. detach k s: a task without result whose owner is a scope
        moves to the open scope s, and its run scope is re-parented under s (Z#41); the old
        owner's subtree is then removed when empty. Z#69: refused when s lies in the task's own
        run-scope subtree (the run scope is s or on s's parent chain, `scope-within`).
    B21. release-world: refused when already released; removes every host-creditor edge
        (observe, host waits), drops pins, abandons pending-activation, sets every handle
        count to 0 (spec: released handles' rows are removed; the engine keeps handle counts),
        then T16 on the root scope (2). Later host items are not refused globally: top-level
        creations need an open scope, handle operations find 0 handles.
    B22. T1 in a body (`t1-create-nonstream`, replacing step's T1 in the step): a computation run adopts a
        source of its basis/adoption basis named by `fresh` (by creation key, Z#82; same kind; no
        allocation); otherwise a new source owned by the computation, or in a task run by the
        run's current scope (B15).
    B23. Z#33: every demand (T6 in any run, T8, T22) on an idle computation clears `idle` in
        the demanding transition: a valid one is reactivated, a fresh or invalid one keeps no
        validity, and an invalid one gets the epoch step (B2 moves here), so an invalid predecessor restarts by T11. Z#34: a fill resumes the run in the filling commit (active, slice-less); every
        new run (T4, T5, T11) is slice-less until `schedule` (as before).
    B24. Z#55: a resource effect is one item `arm st kind k fresh` (T17 + its park): resource
        fresh, `one` activation fresh + 1 (cont k), its wait edge fresh + 2 (at = the effect
        index), the run parks, effect-index + 1; kind timer or offload (`arm-kind-ok`); a normal
        run only. T15 needs only the resource row and no edge on it (Z#6), so it is accepted any
        time after T14 put the resource in cancelling, and retires the run within the item.
        Z#53: closing or detaching a source (rule.clj `close-source`/`detach-source`) wakes its
        armed wait edges and its armed member dep edges with `deb-result` (err ::closed = 2 for
        a mailbox, semaphore or undelivered deferred, step.clj `source-result`), then T10."
  (:require [ansatz.core :as a]
            [spindel.cleanup :refer :all]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]))

;; insert an edge only when its endpoints exist (the transitions' guards make the check
;; true; it keeps the lemmas free of the guard bookkeeping)
(a/defn insert-edge-checked [w :- World, e :- EdgeRow] World
  (if (edge-ok-in w e) (insert-edge-fresh w e) w))

;; ===========================================================================
;; Part B. Row constructors; a run with its run scope; §3.4 validation and reactivation
;; ===========================================================================

(a/defn none-result [] RunResult (RunResult.mk res-none 0))
(a/defn new-scope-row [id :- Nat, parent :- Nat] ScopeRow (ScopeRow.mk id parent scope-run true))
;; run stamp = run id (oracle contract)
(a/defn new-run-row [id :- Nat, of :- Nat, epoch :- Nat, scope :- Nat, ei :- Nat] RunRow
  (RunRow.mk id of id epoch scope act-active mode-normal false ei (List.nil Finalizer) (List.nil Nat)))
(a/defn new-task-row [id :- Nat, owner :- Nat, run :- Nat, inputs :- (List Nat), loc :- Bool] TaskRow (TaskRow.mk id owner run none-result 1 inputs loc))

;; a run R (id next-id) of entity `of`, with its run scope S (next-id + 1, parent `parent`)
(a/defn add-run-scope [w :- World, of :- Nat, epoch :- Nat, parent :- Nat, ei :- Nat] World
  (bump (scope-ins (bump (run-ins w (new-run-row (:next-id w) of epoch (+ (:next-id w) 1) ei)))
                   (new-scope-row (+ (:next-id w) 1) parent))))

;; ---- Read-only validity predicate. For the demand transition see validation-result below. An entry
;; (d, v) is valid when d is a source or task with version v, or a computation that is not
;; dirty, has no run in progress and has version v; an idle computation's own entries are
;; checked in turn (recursion through the worklist, not by rank), each idle computation's
;; entries once (`seen`: the check is pure, so a second expansion adds nothing; the engine's
;; recursive `validate!` reactivates the debtor, so it too expands it once). Out of fuel =
;; invalid.
;; P6 (found by branch z57): without `seen` the walk followed every path of the validity DAG
;; (a chain of k idle computations each validating the next through m entries has m^k paths)
;; and ran out of the fuel 1 + #entries x (1 + #comps) on reachable worlds (m = 4, k = 3): the
;; top computation was declared invalid and re-run where the engine reactivates it (engine_test
;; `p6-validity-chain`). With `seen` every computation is expanded at most once, so the pops are
;; bounded by its own entries plus all validity entries: fuel 2 + #entries (`valid-done-ok`,
;; spindel.progress.react).

(a/defn run-busy [w :- World, c :- CompRow] Bool
  (match (run-find w (:run c)) none false (some r) (run-alive r)))
(a/defn comp-clean [w :- World, c :- CompRow, v :- Valid] Bool
  (Bool.and (Bool.or (:idle c) (comp-live c))
            (Bool.and (Bool.not (run-busy w c)) (Nat.beq (:version c) (:version v)))))
(a/defn valid-loop [fuel :- (List Nat), w :- World, seen :- (List Nat), vs :- (List Valid)] Bool
  (match fuel
    nil false
    (cons h f) (match vs
                 nil true
                 (cons v t) (match (comp-find w (:debtor v))
                              none (if (Bool.or (source-has w (:debtor v)) (task-has w (:debtor v)))
                                       (if (Nat.beq (deb-version w (:debtor v)) (:version v)) (valid-loop f w seen t) false)
                                       false)
                              (some c) (if (comp-clean w c v)
                                           (if (Bool.and (:idle c) (Bool.not (reach-mem (:id c) seen)))
                                               (valid-loop f w (List.cons Nat (:id c) seen) (List.append Valid (:validity c) t))
                                               (valid-loop f w seen t))
                                           false)))))
;; fuel: 2 + the number of validity entries of all computations
(a/defn valid-zeros [vs :- (List Valid)] (List Nat)
  (match vs nil (List.nil Nat) (cons h t) (List.cons Nat 0 (valid-zeros t))))
(a/defn all-valid-zeros [cs :- (List CompRow)] (List Nat)
  (match cs nil (List.nil Nat) (cons h t) (List.append Nat (valid-zeros (:validity h)) (all-valid-zeros t))))
(a/defn valid-fuel [w :- World] (List Nat)
  (List.cons Nat 0 (List.cons Nat 0 (all-valid-zeros (:comps w)))))
;; only a computation with a result can be valid (a fresh idle one, done-epoch none, has
;; nothing to reuse); its own entries are the start (it is seen)
(a/defn valid-idle [w :- World, c :- CompRow] Bool
  (Bool.and (Bool.not (Nat.beq (:done-epoch c) 0))
            (valid-loop (valid-fuel w) w (List.cons Nat (:id c) (List.nil Nat)) (:validity c))))

(a/defn comp-rank [w :- World, x :- Nat] Nat (match (comp-find w x) none 0 (some c) (:rank c)))
(a/defn comp-set-rank [n :- Nat, c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) n (:version c) (:result c) (:idle c) (:validity c) (:basis c)
              (:adopt-basis c) (:adopt-baselines c) (:handles c) (:tomb c) (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))
(a/structure RJ [] (node Nat) (need Nat))
(a/structure RaiseRes [] (world World) (ok Bool))
(a/defn raise-jobs [n :- Nat, ys :- (List Nat)] (List RJ)
  (match ys nil (List.nil RJ) (cons h t) (List.cons RJ (RJ.mk h n) (raise-jobs n t))))
(a/defn raise-loop [fuel :- (List Nat), d :- Nat, w :- World, todo :- (List RJ)] RaiseRes
  (match fuel
    nil (match todo nil (RaiseRes.mk w true) (cons j t) (RaiseRes.mk w false))
    (cons u f) (match todo
                 nil (RaiseRes.mk w true)
                 (cons j t) (if (Nat.beq (:node j) d)
                                (RaiseRes.mk w false)
                                (if (Nat.ble (:need j) (comp-rank w (:node j)))
                                    (raise-loop f d w t)
                                    (raise-loop f d (comp-upd w (:node j) (comp-set-rank (:need j)))
                                                (List.append RJ t (raise-jobs (+ (:need j) 1) (dep-creditors (:edges w) (:node j))))))))))
(a/defn raise-fuel [w :- World] (List Nat)
  (List.cons Nat 0 (rep-list (tbl-ids comp-id (:comps w)) (List.cons Nat 0 (tbl-ids edge-id (:edges w))))))
;; make room for the dep edge c -> d (only when d is a computation)
(a/defn raise-run [w :- World, c :- Nat, d :- Nat] RaiseRes
  (if (comp-has w d)
      (raise-loop (raise-fuel w) d w (List.cons RJ (RJ.mk c (+ (comp-rank w d) 1)) (List.nil RJ)))
      (RaiseRes.mk w true)))
(a/defn raise-for [w :- World, c :- Nat, d :- Nat] World (:world (raise-run w c d)))

;; the I12 condition on one edge, and over the world (executable; preservation: spindel.inv.rank)
(a/defn rank-edge-ok [w :- World, e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:kind e) ek-dep))
   (Bool.or (Bool.not (comp-has w (:debtor e)))
    (Bool.or (Bool.not (comp-has w (:creditor e))) (Nat.blt (comp-rank w (:debtor e)) (comp-rank w (:creditor e)))))))
(a/defn ranks-ok [w :- World] Bool (tbl-all (rank-edge-ok w) (:edges w)))

;; ---- reactivation (§3.4 step 3, reactive demand on a valid idle computation): idle := false,
;; done-epoch := epoch, validity cleared, and a dep edge with cont restart, the recorded
;; effect site, baseline and seen on each restorable debtor. The demand transition calls
;; react-one only after it has visited the saved dependencies in order.
(a/defn comp-react-row [c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:epoch c)
              (:pending c) (:rank c) (:version c) (:result c) false (List.nil Valid) (:basis c)
              (:adopt-basis c) (:adopt-baselines c) (:handles c) false (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))
(a/defn valid-edge [w :- World, c :- Nat, v :- Valid] EdgeRow
  (EdgeRow.mk 0 ek-dep c (:debtor v) cont-restart (:at v) ph-armed false true (:version v)
              true (deb-value w (:debtor v)) (:version v) 0))
;; each reactivation edge is followed by the I12 raise; if the raise fails (a cycle, not
;; reachable from a well-formed world: an edge onto C keeps it from being idle), the edge and
;; the raise are dropped
(a/defn react-ok [w :- World, c :- Nat, v :- Valid] Bool
  (Bool.and (Bool.not (deb-final w (:debtor v))) (:ok (raise-run (insert-edge-checked w (valid-edge w c v)) c (:debtor v)))))
;; Z#51: no edge on a debtor that is final (it is consumed, as at T6/T10 and Z#48; no id is
;; allocated): the result stays valid with no delivery and no re-run
(a/defn react-add [w :- World, c :- Nat, v :- Valid] World
  (if (react-ok w c v)
      (:world (raise-run (insert-edge-checked w (valid-edge w c v)) c (:debtor v)))
      w))
(a/defn react-edges [w :- World, c :- Nat, vs :- (List Valid)] World
  (match vs nil w (cons v t) (react-edges (react-add w c v) c t)))
(a/defn valid-debtors [vs :- (List Valid)] (List Nat)
  (match vs nil (List.nil Nat) (cons h t) (List.cons Nat (:debtor h) (valid-debtors t))))
(a/defn react-one [w :- World, c :- CompRow] World
  (react-edges (comp-upd w (:id c) comp-react-row) (:id c) (:validity c)))
;; Original two-pass model's parent-first walk, retained for its progress and preservation lemmas.
(a/defn react-loop [fuel :- (List Nat), w :- World, q :- (List Nat)] World
  (match fuel
    nil w
    (cons h f) (match q
                 nil w
                 (cons x t) (match (comp-find w x)
                              none (react-loop f w t)
                              (some c) (if (:idle c)
                                           (react-loop f (react-one w c) (List.append Nat t (valid-debtors (:validity c))))
                                           (react-loop f w t))))))
;; fuel (found by branch l5): every queued id is a validity entry's debtor of a computation
;; reactivated here (at most once each: it is no longer idle) or the start, so 2 + the number of
;; validity entries bounds the pops; the former bound 2 + |comps| ran out when a validity list
;; names a debtor several times (one entry per dep edge), leaving a valid idle debtor of a
;; reactivated computation idle (its result then goes stale: no edge on its own debtors)
(a/defn react-fuel [w :- World] (List Nat)
  (List.cons Nat 0 (List.cons Nat 0 (tbl-gather (fn [c :- CompRow] true) (fn [c :- CompRow] (valid-debtors (:validity c))) (:comps w)))))
;; reactive demand (observe, dep): a valid idle computation is reactivated; anything else is
;; left to the T5/T11 item the engine issues next (reading B1)
;; Z#33: demand on any idle computation clears `idle` in the demanding transition; a valid one
;; is reactivated (above); a fresh or invalid one leaves idle with its validity cleared, and an
;; invalid one (it has a result) gets the epoch step of B2 here (dirty, not live), so its next run is T11
(a/defn comp-demand-row [c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c)
              (if (Nat.beq (:done-epoch c) 0) (:epoch c) (+ (:epoch c) 1)) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) false (List.nil Valid) (:basis c)
              (:adopt-basis c) (:adopt-baselines c) (:handles c) false (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))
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

(a/defn validate-tail-fuel [w :- World] (List Nat)
  (List.append Nat (tbl-ids comp-id (:comps w))
    (List.append Nat (all-valid-zeros (:comps w))
      (List.append Nat (all-valid-zeros (:comps w)) (all-valid-zeros (:comps w))))))

(a/defn validate-fuel [w :- World] (List Nat)
  (List.cons Nat 0 (List.cons Nat 0 (validate-tail-fuel w))))

;; A source, an awake computation, or a fresh idle row exhausts its jobs on
;; the first visit. Only a saved certificate needs a budget over the tables.
(a/defn finish-first-visit [w :- World, st :- Validating] Validating
  (match (:jobs st)
    nil st
    (cons j t) (validate-jobs (validate-tail-fuel w)
                 (validate-job (:world st) j t (:seen st)))))

(a/defn first-validation-visit [st :- Validating] Validating
  (match (:jobs st)
    nil st
    (cons j t) (validate-job (:world st) j t (:seen st))))

(a/defn validation-result [w :- World, d :- Nat] Validating
  (finish-first-visit w (first-validation-visit
    (Validating.mk w (List.cons ValidateJob (ValidateJob.visit d) (List.nil ValidateJob)) (List.nil Nat)))))

(a/defn restore-preserves [p :- (=> World Prop)] Prop
  (forall [w :- World, x :- Nat, c :- CompRow]
    (=> (= (comp-find w x) (Option.some CompRow c)) (= (:idle c) true)
        (= (valid-debtors-awake w c) true) (p w) (p (react-one w c)))))

(a/defn invalidate-preserves [p :- (=> World Prop)] Prop
  (forall [w :- World, x :- Nat, c :- CompRow]
    (=> (= (comp-find w x) (Option.some CompRow c)) (= (:idle c) true)
        (p w) (p (comp-upd w x comp-demand-row)))))

(a/defn demand-reactive [w :- World, d :- Nat] World
  (:world (validation-result w d)))

(a/defn task-scope-parent [w :- World, owner :- Nat] Nat (if (scope-has w owner) owner 0))

;; T4 rows: task K = next-id, run R = K + 1, run scope S = K + 2 (fresh-id order)
(a/defn spawn-rows [w :- World, owner :- Nat, inputs :- (List Nat), loc :- Bool] World
  (add-run-scope (bump (task-ins w (new-task-row (:next-id w) owner (+ (:next-id w) 1) inputs loc)))
                 (:next-id w) 0 (task-scope-parent w owner) 0))

;; the run's current scope (engine `current-scope!`): its innermost open explicit scope, else
;; its run scope. Explicit scopes of a run are opened LIFO (with-scope), so the innermost one is
;; the largest id among the open explicit scopes reachable from the run scope through open
;; explicit children (reading B16)
(a/defn open-explicit-child [x :- Nat, s :- ScopeRow] Bool
  (Bool.and (Nat.beq (:parent s) x) (Bool.and (Nat.beq (:kind s) scope-explicit) (:open s))))
(a/defn open-explicit-children [w :- World, x :- Nat] (List Nat) (tbl-scan scope-id (open-explicit-child x) (:scopes w)))
(a/defn nat-max [m :- Nat, xs :- (List Nat)] Nat
  (match xs nil m (cons h t) (nat-max (if (Nat.blt m h) h m) t)))
(a/defn cur-scope [w :- World, r :- RunRow] Nat
  (nat-max (:scope r)
    (:visited (reach-run-l (List.cons Nat 0 (List.cons Nat 0 (tbl-ids scope-id (:scopes w))))
                           (open-explicit-children w) (List.cons Nat (:scope r) (List.nil Nat))))))
;; §5.2: a task spawned in a computation run is owned by the computation, in a task run by
;; the run's current scope (structured child, Q10)
(a/defn spawn-owner [w :- World, r :- RunRow] Nat (if (in-comp w r) (:of r) (cur-scope w r)))

;; §5.2 re-spawn: inside a computation run, `fresh` naming an existing task in C's basis or
;; adoption basis adopts it (allocates nothing); its recorded inputs must equal the logged ones
(a/defn respawn-target [w :- World, r :- RunRow, x :- Nat] (Option TaskRow)
  (match (comp-find w (:of r))
    none (Option.none TaskRow)
    (some c) (if (reach-mem x (nat-app (created-ids (:basis c)) (created-ids (:adopt-basis c))))
                 (task-find w x) (Option.none TaskRow))))
(a/defn created-other [x :- Nat, b :- Created] Bool (Bool.not (Nat.beq (:id b) x)))
;; the adopted task moves to the basis at the new site (its old entries go)
(a/defn comp-rebasis [b :- Created, c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c)
              (List.cons Created b (tbl-filter (created-other (:id b)) (:basis c)))
              (tbl-filter (created-other (:id b)) (:adopt-basis c)) (:adopt-baselines c) (:handles c) (:tomb c) (:restart c)
              (nat-del (:id b) (:prefix-creations c)) (:prefix-reads c) (:started c)))
(a/defn respawn-raw [w :- World, r :- RunRow, x :- Nat] World
  (run-upd (comp-upd w (:of r) (comp-rebasis (Created.mk x (:effect-index r)))) (:id r) run-tick))

;; §5.2 (B11): a creation of a computation run that rejects its predecessor x in C's basis (the kept
;; prefix of a restart from the body, T11: captures, path, kind or initial state differ) moves x to the
;; adoption basis, as a rejected predecessor of the adoption basis stays there: T12 releases it, the
;; next cut drops it. Logged before the creation; no effect tick. An idle row is left as it is (I7: an
;; idle computation has no adoption basis; `t-reject` refuses it).
(a/defn created-is [x :- Nat, b :- Created] Bool (Nat.beq (:id b) x))
(a/defn comp-reject-row [x :- Nat, c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c)
              (if (:idle c) (:basis c) (tbl-filter (created-other x) (:basis c)))
              (if (:idle c) (:adopt-basis c) (List.append Created (tbl-filter (created-is x) (:basis c)) (:adopt-basis c)))
              (:adopt-baselines c) (:handles c) (:tomb c) (:restart c)
              (nat-del x (:prefix-creations c)) (:prefix-reads c) (:started c)))
(a/defn t-reject [w :- World, st :- Nat, x :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (match (comp-find w (:of r))
               none (refuse w)
               (some c) (if (Bool.and (Bool.not (:idle c)) (reach-mem x (created-ids (:basis c))))
                            (accept (comp-upd w (:of r) (comp-reject-row x)))
                            (refuse w)))))

;; Z#77 fork-local tasks (K2): a scope is fork-local when it or a scope on its parent chain is the run
;; scope of a run of a fork-local task; a new task is fork-local when it is created with the option
;; (`flag`) or its owner is a fork-local scope (a computation owner never is: its id names no scope, and
;; a computation run's scope has no parent, Z#26). The mark is fixed at creation.
(a/defn task-is-local [t :- TaskRow] Bool (:local t))
(a/defn task-local-id [w :- World, k :- Nat] Bool (opt-test task-is-local (task-find w k)))
(a/defn run-scope-of-local [w :- World, x :- Nat, r :- RunRow] Bool
  (Bool.and (Nat.beq (:scope r) x) (task-local-id w (:of r))))
(a/defn local-run-scope [w :- World, x :- Nat] Bool (tbl-any (run-scope-of-local w x) (:runs w)))
(a/defn scope-local [w :- World, s :- Nat] Bool
  (tbl-any (local-run-scope w) (List.cons Nat s (scope-ancestors w s))))
(a/defn spawn-loc [w :- World, owner :- Nat, flag :- Bool] Bool (Bool.or flag (scope-local w owner)))
;; Z#77 (Q4): an unmarked task is not detached into a fork-local scope (the mark is the creator's: a fork-local
;; task detached elsewhere keeps it)
(a/defn detach-local-refused [w :- World, k :- Nat, s :- Nat] Bool (Bool.and (scope-local w s) (Bool.not (task-local-id w k))))
;; the option inside a computation body is refused (transition, Z#77: `{:spindel/invalid :fork-local}`)
(a/defn spawn-local-refused [w :- World, st :- Nat, flag :- Bool] Bool
  (Bool.and flag (match (tok-run w st) none false (some r) (in-comp w r))))

;; inside a run (body effect): a re-spawn (above), or a new task (fresh = next-id) owned per
;; §5.2, recorded in a computation's basis; effect tick either way
(a/defn t4-spawn [w :- World, st :- Nat, body :- Nat, fresh :- Nat, inputs :- (List Nat), flag :- Bool] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (match (respawn-target w r fresh)
               none (if (Nat.beq fresh (:next-id w))
                        (accept (run-upd (record-basis (spawn-rows w (spawn-owner w r) inputs (spawn-loc w (spawn-owner w r) flag)) r fresh) (:id r) run-tick))
                        (refuse w))
               (some t) (if (nat-list-eq inputs (:inputs t)) (accept (respawn-raw w r fresh)) (refuse w)))))
;; at top level: owned by the given open scope
(a/defn t4-spawn-top [w :- World, scope :- Nat, body :- Nat, fresh :- Nat, inputs :- (List Nat), flag :- Bool] Outcome
  (if (Bool.and (Nat.beq fresh (:next-id w)) (scope-open-at w scope)) (accept (spawn-rows w scope inputs (spawn-loc w scope flag))) (refuse w)))

;; ---- T5 start(C): a fresh computation (done-epoch none, §2: idle or not; no run in progress)
;; or an invalid idle one. Run R = next-id (epoch C.epoch, from the body: effect-index 0), run scope R + 1
;; (parent 0, Z#26). An idle computation leaves idle (validity cleared); one with a result gets
;; an epoch step, so it is dirty, not live, until the run completes (reading B2).
(a/defn start-epoch [c :- CompRow] Nat (if (Bool.and (:idle c) (Bool.not (Nat.beq (:done-epoch c) 0))) (+ (:epoch c) 1) (:epoch c)))
(a/defn comp-start-row [rid :- Nat, c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) rid (start-epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) false (List.nil Valid) (:basis c)
              (:adopt-basis c) (:adopt-baselines c) (:handles c) false false
              (:prefix-creations c) (:prefix-reads c) true))

(a/defn startable [w :- World, c :- CompRow] Bool
  (Bool.and (Nat.beq (:run c) 0)
    (Bool.and (Nat.beq (:done-epoch c) 0)
      (Bool.and (Nat.beq (:epoch c) 1)
        (Bool.and (Bool.not (Bool.or (:started c) (:restart c)))
          (Bool.and (created-empty (:adopt-basis c))
            (Bool.and (bases-empty (:adopt-baselines c)) (Bool.not (tbl-any (dep-of (:id c)) (:edges w))))))))))
(a/defn start-raw [w :- World, c :- CompRow] World
  (comp-upd (add-run-scope w (:id c) (start-epoch c) 0 0) (:id c) (comp-start-row (:next-id w))))

(a/defn t5-start [w :- World, cid :- Nat, fresh :- Nat] Outcome
  (match (comp-find w cid)
    none (refuse w)
    (some c) (if (Bool.and (Nat.beq fresh (:next-id w)) (startable w c)) (accept (start-raw w c)) (refuse w))))

;; ---- T3 create-comp(c, inputs, body). The item names the computation id c: an existing
;; computation (adoption or replacement), or else c must be next-id (a fresh computation).
;; Every case records C in a computation creator's basis at the current site (§5.2), and takes it
;; out of the creator's adoption basis (a readopted creation leaves the adoption basis at
;; readoption, as a re-spawn's: `comp-rebasis`), and ticks the effect index.
;;   absent: fresh (epoch 1, done-epoch none, handles 1, Z#13), owner per §5.2
;;   present, equal inputs: adopted, handles unchanged (Z#29: a new handle is `handle-new`)
;;   present, different inputs (W#5): inputs/body replaced, handles unchanged (Z#29), the
;;     rerun-source write: C.epoch + 1 (Z#8, the restart site of T11: no fired edge) and the
;;     marking of §4.5.1 from C (C's out-edges and every dep edge whose debtor is reachable
;;     from C through reversed dep edges); an idle entry becomes fresh (idle := false,
;;     done-epoch := none, validity cleared)
(a/defn new-comp-row [w :- World, id :- Nat, owner :- Nat, inputs :- (List Nat), body :- Nat] CompRow
  (CompRow.mk id owner inputs body 0 1 0 (marked-in id (:edges w)) 0 0 none-result false
              (List.nil Valid) (List.nil Created) (List.nil Created) (List.nil AdoptBase) 1 false false
              (List.nil Nat) (List.nil PrefixRead) false))
(a/defn comp-adopt-row [c :- CompRow] CompRow c)
(a/defn comp-replace-row [inputs :- (List Nat), body :- Nat, c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) inputs body (:run c) (+ (:epoch c) 1) (if (:idle c) 0 (:done-epoch c))
              (:pending c) (:rank c) (:version c) (:result c) false (List.nil Valid) (:basis c)
              (:adopt-basis c) (:adopt-baselines c) (:handles c) false (Bool.not (:idle c))
              (:prefix-creations c) (:prefix-reads c) (:started c)))

;; §4.5.1 from C: mark the dep edges whose debtor is C or reachable from C
(a/defn mark-from [w :- World, c :- Nat] World
  (nat-fold mark-edge w (mark-targets (List.cons Nat c (cone-set w c)) (:edges w))))

(a/defn create-comp-raw [w :- World, c :- Nat, owner :- Nat, inputs :- (List Nat), body :- Nat] World
  (match (comp-find w c)
    none (bump (comp-ins w (new-comp-row w (:next-id w) owner inputs body)))
    (some row) (if (nat-list-eq (:inputs row) inputs)
                   (comp-upd w c comp-adopt-row)
                   (mark-from (comp-upd w c (comp-replace-row inputs body)) c))))
;; absent ids must be the fresh id
(a/defn create-ok [w :- World, c :- Nat] Bool (Bool.or (comp-has w c) (Nat.beq c (:next-id w))))

(a/defn t3-create [w :- World, st :- Nat, c :- Nat, inputs :- (List Nat), body :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (if (create-ok w c)
                 (accept (run-upd (comp-upd (create-comp-raw w c (source-owner w r) inputs body) (:of r)
                                            (comp-rebasis (Created.mk c (:effect-index r))))
                                  (:id r) run-tick))
                 (refuse w))))
(a/defn t3-create-top [w :- World, scope :- Nat, c :- Nat, inputs :- (List Nat), body :- Nat] Outcome
  (if (Bool.and (create-ok w c) (scope-open-at w scope)) (accept (create-comp-raw w c scope inputs body)) (refuse w)))

;; T27 (§4.1): the host's write to computation `cid`'s implicit rerun source. An idle computation is
;; invalidated (validity := the sentinel, `comp-invalidate-row`); otherwise it is due again (epoch + 1,
;; `restart`) and §4.5.1 marks from it. No token. A host write (T27): refused like `write` in a released
;; world outside a slice (`host-item`, Z#56/Z#68) and in a sealed one (layer 2's `seal-item`, C2), the engine
;; `rerun!`'s refusals; a missing computation is refused here.
(a/defn t27-invalidate [w :- World, cid :- Nat] World (comp-upd w cid (comp-invalidate-row (:next-id w))))
(a/defn t27-restart [w :- World, cid :- Nat] World
  (mark-from (comp-upd (comp-upd w cid comp-inc-epoch) cid comp-set-restart) cid))
(a/defn t27-rerun-raw [w :- World, cid :- Nat, c :- CompRow] World
  (if (:idle c) (t27-invalidate w cid) (t27-restart w cid)))
(a/defn t27-rerun [w :- World, cid :- Nat] Outcome
  (match (comp-find w cid)
    none (refuse w)
    (some c) (accept (t27-rerun-raw w cid c))))

;; ===========================================================================
;; Part D. T11 dispatch(C) (X#2, X#3, Y#2, Z#12, Z#22)
;; ===========================================================================

;; needs-run (§2, Z#1): done-epoch /= epoch and C.run is none or not current
(a/defn run-current-of-comp [w :- World, c :- CompRow] Bool
  (match (run-find w (:run c)) none false (some r) (Nat.beq (:epoch r) (:epoch c))))
(a/defn needs-run [w :- World, c :- CompRow] Bool
  (Bool.and (Bool.not (Nat.beq (:done-epoch c) (:epoch c))) (Bool.not (run-current-of-comp w c))))
;; dirty (§2): not idle, not live, not fresh
(a/defn comp-dirty [c :- CompRow] Bool
  (Bool.and (Bool.not (:idle c)) (Bool.and (Bool.not (comp-live c)) (Bool.not (Nat.beq (:done-epoch c) 0)))))
;; Blocked (§4.5.6, W#7, X#8) as the least fixpoint, an instance of spindel.reach's `Derive`:
;; base x = x (a computation or task) has a current run that is parked; deps x = the debtors of
;; the unfilled member edges of that run's activations; leaf y = y is a source or a resource
;; (a non-computation debtor). x is blocked iff Derive base deps leaf x: its run is parked and
;; every member debtor is a source, a resource, or blocked. `blocked-set` runs
;; `derive-run-l` over the computations and tasks (|nodes| + 1 rounds); `blocked-sound` and
;; `blocked-complete` connect it to Derive (the latter given convergence, which tests check).
(a/defn run-parked [r :- RunRow] Bool (Nat.beq (:act r) act-parked))
(a/defn run-parked-of [w :- World, c :- CompRow] Bool
  (match (run-find w (:run c)) none false
         (some r) (Bool.and (Nat.beq (:act r) act-parked) (Nat.beq (:epoch r) (:epoch c)))))
(a/defn entity-run [w :- World, x :- Nat] Nat
  (match (comp-find w x) none (match (task-find w x) none 0 (some t) (:run t)) (some c) (:run c)))
(a/defn blocked-base [w :- World, x :- Nat] Bool
  (match (comp-find w x)
    none (match (task-find w x) none false (some t) (opt-test run-parked (run-find w (:run t))))
    (some c) (run-parked-of w c)))
(a/defn edge-debtor-of [w :- World, x :- Nat] Nat (match (edge-find w x) none 0 (some e) (:debtor e)))
(a/defn debtors-of [w :- World, xs :- (List Nat)] (List Nat)
  (match xs nil (List.nil Nat) (cons h t) (List.cons Nat (edge-debtor-of w h) (debtors-of w t))))
(a/defn blocked-deps [w :- World, x :- Nat] (List Nat)
  (debtors-of w (tbl-gather (act-of-run (entity-run w x)) act-contrib (:acts w))))
(a/defn blocked-leaf [w :- World, y :- Nat] Bool (Bool.or (source-has w y) (resource-has w y)))
(a/defn blocked-nodes [w :- World] (List Nat) (nat-app (tbl-ids comp-id (:comps w)) (tbl-ids task-id (:tasks w))))
(a/defn blocked-res [w :- World] DeriveResult
  (derive-run-l (List.cons Nat 0 (blocked-nodes w)) (blocked-base w) (blocked-deps w) (blocked-leaf w) (blocked-nodes w)))
(a/defn blocked-set [w :- World] (List Nat) (:derived (blocked-res w)))
(a/defn blocked-converged [w :- World] Bool (:converged (blocked-res w)))

;; eligibility (§4.5.7): every computation debtor of C (through a dep edge) is not dirty
;; (settled) or blocked (B4, the least fixpoint above)
(a/defn debtor-settled [w :- World, bl :- (List Nat), e :- EdgeRow] Bool
  (match (comp-find w (:debtor e)) none true
         (some d) (Bool.or (Bool.not (comp-dirty d)) (reach-mem (:id d) bl))))
(a/defn dep-ok-for [w :- World, bl :- (List Nat), c :- Nat, e :- EdgeRow] Bool
  (Bool.or (Bool.not (dep-of c e)) (debtor-settled w bl e)))
(a/defn eligible [w :- World, c :- CompRow] Bool (tbl-all (dep-ok-for w (blocked-set w) (:id c)) (:edges w)))

;; Effect order reconstructs the captured prefix after a reshaped body.
(a/defn site-before [a :- Nat, i :- Nat, b :- Nat, j :- Nat] Bool
  (Bool.or (Nat.blt a b) (Bool.and (Nat.beq a b) (Nat.blt i j))))
(a/defn fired-dep-of [c :- Nat, e :- EdgeRow] Bool (Bool.and (dep-of c e) (Nat.beq (:phase e) ph-fired)))
(a/defn earliest [best :- (Option EdgeRow), es :- (List EdgeRow)] (Option EdgeRow)
  (match es
    nil best
    (cons h t) (earliest (match best none (Option.some EdgeRow h)
                                (some b) (if (site-before (:at h) (:id h) (:at b) (:id b)) (Option.some EdgeRow h) best)) t)))
(a/defn restart-forced [w :- World, c :- Nat] Bool
  (match (comp-find w c) none false (some row) (:restart row)))
(a/defn entry-edge [w :- World, c :- Nat] (Option EdgeRow)
  (if (restart-forced w c) (Option.none EdgeRow)
      (earliest (Option.none EdgeRow) (tbl-filter (fired-dep-of c) (:edges w)))))

(a/defn expired-reads [w :- World, c :- Nat] (List PrefixRead)
  (match (comp-find w c) none (List.nil PrefixRead) (some row) (:prefix-reads row)))
(a/defn revisited-edge [reads :- (List PrefixRead), e :- EdgeRow] Bool
  (tbl-all (prefix-read-other (:at e) (:debtor e)) reads))
(a/defn after-cut [has :- Bool, cut :- Nat, at :- Nat] Bool (if has (Nat.blt cut at) true))
(a/defn suffix-edge [c :- Nat, has :- Bool, cut :- Nat, cid :- Nat, unread :- (List PrefixRead), e :- EdgeRow] Bool
  (Bool.and (dep-of c e)
    (Bool.or (Bool.not (revisited-edge unread e))
             (if has (site-before cut cid (:at e) (:id e)) true))))
(a/defn keep-prefix [c :- Nat, has :- Bool, cut :- Nat, cid :- Nat, unread :- (List PrefixRead), e :- EdgeRow] Bool
  (Bool.not (suffix-edge c has cut cid unread e)))
(a/defn edge-base [e :- EdgeRow] AdoptBase (AdoptBase.mk (:at e) (:debtor e) (:base-value e) (:base-version e)))
(a/defn bases-of [es :- (List EdgeRow)] (List AdoptBase)
  (match es nil (List.nil AdoptBase)
         (cons h t) (if (:has-base h) (List.cons AdoptBase (edge-base h) (bases-of t)) (bases-of t))))
(a/defn created-after [has :- Bool, cut :- Nat, b :- Created] Bool (after-cut has cut (:at b)))
(a/defn created-upto [has :- Bool, cut :- Nat, b :- Created] Bool (Bool.not (after-cut has cut (:at b))))
;; basis := prefix creations, adoption basis := suffix creations (only the latest), adoption
;; baselines := the suffix edges' baselines (§4.4)
(a/defn pending-creation [c :- CompRow, b :- Created] Bool (reach-mem (:id b) (:prefix-creations c)))
(a/defn creation-revisited [c :- CompRow, b :- Created] Bool
  (Bool.not (pending-creation c b)))
(a/defn comp-cut-row [restart :- Bool, reads :- (List PrefixRead), has :- Bool, cut :- Nat, bs :- (List AdoptBase), c :- CompRow] CompRow
  (let [current (tbl-filter (creation-revisited c) (:basis c))
        kept (tbl-filter (created-upto has cut) current)]
    (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
                (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c)
                kept (tbl-filter (created-after has cut) current)
                bs (:handles c) (:tomb c) (:restart c)
                (if restart (created-ids kept) (List.nil Nat))
                (if restart reads (List.nil PrefixRead)) (:started c))))
(a/defn comp-set-run [rid :- Nat, c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) rid (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c) (:basis c)
              (:adopt-basis c) (:adopt-baselines c) (:handles c) false false
              (:prefix-creations c) (:prefix-reads c) true))

;; D1 final debtors (`deb-final`, step.clj): a closed source, a delivered deferred, a
;; completed task (Z#32: never a computation)

;; E consumed (§4.2): removed when its debtor is final, on resume and on restart (Z#39);
;; otherwise restart re-arms it with its OLD baseline (Z#22) and a resume with the new one
;; A retained edge can invalidate before its new body gets to the read.
;; Only a continuation installed by a revisited site can resume that body.
(a/defn body-entry [w :- World, e :- EdgeRow] Bool
  (Bool.or (Nat.beq (:cont e) cont-restart)
           (match (comp-find w (:creditor e))
             none false
             (some c) (Bool.not (tbl-all (prefix-read-other (:at e) (:debtor e)) (:prefix-reads c))))))
(a/defn consume-entry [w :- World, e :- EdgeRow] World
  (if (deb-final w (:debtor e))
      (remove-edge w (:id e))
      (if (body-entry w e)
          (edge-upd w (:id e) (edge-set-phase ph-armed))
          (edge-upd w (:id e) (edge-rearm (deb-value w (:debtor e)) (deb-version w (:debtor e)))))))
(a/defn entry-ei [w :- World, e :- EdgeRow] Nat (if (body-entry w e) 0 (+ (:at e) 1)))

;; predecessor: the run C.run, if not done, is cancelled with cancel(R, replace) (Y#2)
(a/defn released-run [w :- World, keep :- (List Nat), x :- Nat] Bool
  (Bool.and (Bool.not (reach-mem x keep))
            (match (task-find w x) none false
                   (some t) (opt-test run-alive (run-find w (:run t))))))
(a/defn task-run-of [w :- World, x :- Nat] Nat (match (task-find w x) none 0 (some t) (:run t)))
(a/defn task-runs [w :- World, xs :- (List Nat)] (List Nat)
  (match xs nil (List.nil Nat) (cons h t) (List.cons Nat (task-run-of w h) (task-runs w t))))
(a/defn expired-task-ids [w :- World, c :- CompRow] (List Nat)
  (tbl-filter (released-run w (List.nil Nat)) (:prefix-creations c)))
(a/defn expired-jobs [w :- World, c :- CompRow] (List Job)
  (cancel-jobs (task-runs w (expired-task-ids w c))))
(a/defn keep-completed-edge [c :- CompRow, e :- EdgeRow] Bool
  (Bool.or (Bool.not (dep-of (:id c) e))
           (tbl-all (prefix-read-other (:at e) (:debtor e)) (:prefix-reads c))))

(a/defn cancel-predecessor [w :- World, c :- CompRow] World
  (run-cascade w
    (match (run-find w (:run c))
      none (List.nil Job)
      (some r) (if (run-alive r) (List.cons Job (Job.jcancel (:id r) true) (List.nil Job)) (List.nil Job)))))

;; Remove unread subscriptions before cancelling the skipped tasks: their
;; final results may invalidate other, revisited sites of this computation.
;; §4.3 (T11's cut): the routers C's runs made are bound to their run; the worker of each whose
;; obligation is still registered is cancelled (its obligation runs, `debtor-side`), in basis order,
;; whether its creation lies in the suffix or in the kept prefix
(a/defn worker-run-of [w :- World, k :- Nat] (List Nat)
  (match (router-of-worker k (:routers w)) none (List.nil Nat) (some x) (nz (task-run-of w k))))
(a/defn basis-workers [w :- World, xs :- (List Nat)] (List Nat)
  (match xs nil (List.nil Nat) (cons h t) (List.append Nat (worker-run-of w h) (basis-workers w t))))
(a/defn worker-jobs [w :- World, c :- CompRow] (List Job) (cancel-jobs (basis-workers w (created-ids (:basis c)))))
(a/defn cancel-pred [w :- World, c :- CompRow] World
  (let [cut (drop-edges (cancel-predecessor w c) (keep-completed-edge c))]
    (run-cascade cut (List.append Job (worker-jobs cut c) (expired-jobs cut c)))))

(a/defn restart-entry [w :- World, cid :- Nat] Bool
  (match (edge-find w cid) none false (some e) (body-entry w e)))
(a/defn prefix-read-sites [c :- Nat, es :- (List EdgeRow)] (List PrefixRead)
  (match es nil (List.nil PrefixRead)
    (cons e t) (if (dep-of c e)
                   (List.cons PrefixRead (PrefixRead.mk (:at e) (:debtor e)) (prefix-read-sites c t))
                   (prefix-read-sites c t))))
(a/defn cut-reads [w :- World, c :- Nat, has :- Bool, cut :- Nat, cid :- Nat] (List PrefixRead)
  (prefix-read-sites c (tbl-filter (keep-prefix c has cut cid (expired-reads w c)) (:edges w))))
(a/defn cut-bases [w :- World, c :- Nat, has :- Bool, cut :- Nat, cid :- Nat] (List AdoptBase)
  (bases-of (tbl-filter (revisited-edge (expired-reads w c))
             (tbl-filter (suffix-edge c has cut cid (List.nil PrefixRead)) (:edges w)))))
(a/defn cut-suffix [w :- World, c :- Nat, has :- Bool, cut :- Nat, cid :- Nat] World
  (comp-upd (drop-edges w (keep-prefix c has cut cid (expired-reads w c))) c
            (comp-cut-row (restart-entry w cid) (cut-reads w c has cut cid) has cut (cut-bases w c has cut cid))))

(a/defn new-run-of [w :- World, c :- CompRow, ei :- Nat] World
  (comp-upd (add-run-scope w (:id c) (:epoch c) 0 ei) (:id c) (comp-set-run (:next-id w))))

(a/defn dispatch-selected [w :- World, c :- CompRow] World
  (match (entry-edge w (:id c))
    none (new-run-of (cut-suffix w (:id c) false 0 0) c 0)
    (some e) (new-run-of (consume-entry (cut-suffix w (:id c) true (:at e) (:id e)) e) c (entry-ei w e))))

(a/defn dispatch-raw [w :- World, c :- CompRow] World
  (let [prepared (cancel-pred w c)]
    (match (comp-find prepared (:id c))
      none prepared
      (some current) (dispatch-selected prepared current))))

(a/defn dispatchable [w :- World, c :- CompRow, fresh :- Nat] Bool
  (Bool.and (Nat.beq fresh (:next-id w))
    (Bool.and (Bool.not (startable w c))
      (Bool.and (Bool.not (:idle c)) (Bool.and (needs-run w c) (eligible w c))))))

(a/defn t11-dispatch [w :- World, cid :- Nat, fresh :- Nat] Outcome
  (match (comp-find w cid)
    none (refuse w)
    (some c) (if (dispatchable w c fresh)
                 (accept (dispatch-raw w c))
                 (refuse w))))

;; ===========================================================================
;; Part E. Settle (§4.5.2, Z#9, Z#20) and T12 complete (Q10, Z#21)
;; ===========================================================================

;; an armed dep edge that is an unfilled member of an activation of its creditor's current run
(a/defn member-current [w :- World, e :- EdgeRow] Bool
  (match (act-with-member (:id e) (:acts w))
    none false
    (some a) (run-current-of w (:run a) (:creditor e))))
;; one out-edge of a settling D (version ver), Z#30: it fires (T9: a delivery to a current
;; member, else an invalidation) when the version it consumed (`seen`, none counts as
;; different) differs from D's; otherwise only a current member is delivered (Z#20). Then it
;; is unmarked. (`changed` no longer matters: Z#30 is the whole rule.)
(a/defn edge-behind [ver :- Nat, e :- EdgeRow] Bool (Bool.or (Bool.not (:has-seen e)) (Bool.not (Nat.beq (:seen e) ver))))
(a/defn settle-edge [changed :- Bool, ver :- Nat, w :- World, x :- Nat] World
  (match (edge-find w x)
    none w
    (some e) (unmark-edge
               (if (Nat.beq (:phase e) ph-armed)
                   (if (Bool.or (edge-behind ver e) (member-current w e)) (fire-dep w e) w)
                   w)
               x)))
(a/defn out-dep [d :- Nat, e :- EdgeRow] Bool (Bool.and (Nat.beq (:kind e) ek-dep) (Nat.beq (:debtor e) d)))
(a/defn out-marked [d :- Nat, e :- EdgeRow] Bool (Bool.and (out-dep d e) (:marked e)))
;; observe edges deliver (seen < version, Z#9); wait edges on D fire: host waits are consumed
;; (Z#27) and an activation's wait member is delivered (T6: a task awaits a computation through
;; a wait edge; §4.5.2 Z#20, T9). Found by the oracle (sample 3, commit 10).
(a/defn host-on [d :- Nat, e :- EdgeRow] Bool
  (Bool.and (Bool.or (Nat.beq (:kind e) ek-observe) (Nat.beq (:kind e) ek-wait)) (Nat.beq (:debtor e) d)))
(a/defn settle-host [w :- World, d :- Nat] World
  (nat-fold (fire-edge (deb-result w d)) w (tbl-scan edge-id (host-on d) (:edges w))))

;; D settles when it is not idle, pending = 0, done-epoch = epoch and no current run is in
;; progress (Y#1: a current run that has not completed does not count)
(a/defn settle-ready [w :- World, c :- CompRow] Bool
  (Bool.and (comp-live c) (Bool.not (Bool.and (run-current-of-comp w c) (run-busy w c)))))
(a/defn ready-id [w :- World, x :- Nat] Bool (opt-test (settle-ready w) (comp-find w x)))

(a/defn settle-one [w :- World, d :- Nat, changed :- Bool] World
  (settle-host (nat-fold (settle-edge changed (deb-version w d)) w (tbl-scan edge-id (out-dep d) (:edges w))) d))
;; the creditors whose marked edge on d was unmarked: candidates for an unchanged settle
(a/defn settle-next [w :- World, w2 :- World, d :- Nat] (List Nat)
  (tbl-filter (ready-id w2) (tbl-scan edge-cred (out-marked d) (:edges w))))

(a/defn settle-loop [fuel :- (List Nat), w :- World, q :- (List Nat)] FinRes
  (match fuel
    nil (FinRes.mk w q)
    (cons h f) (match q
                 nil (FinRes.mk w (List.nil Nat))
                 (cons d t) (settle-loop f (settle-one w d false)
                              (List.append Nat t (settle-next w (settle-one w d false) d))))))
;; fuel (found by branch l5): every queued creditor comes from a distinct marked edge that the
;; settle of its debtor unmarks (no edge is marked during a settle), so 2 + |edges| bounds the
;; pops; the former bound 2 + |comps| ran out when a creditor has several marked edges on one
;; debtor (each listed once in `settle-next`), leaving a live computation with marked in-edges
(a/defn settle-fuel [w :- World] (List Nat) (List.cons Nat 0 (List.cons Nat 0 (tbl-ids edge-id (:edges w)))))
(a/defn settle-res [w :- World, d :- Nat, changed :- Bool] FinRes
  (settle-loop (settle-fuel w) (settle-one w d changed) (settle-next w (settle-one w d changed) d)))
;; settle D if it is ready (the cascade's flag: `settle-done`, tests check it)
(a/defn settle [w :- World, d :- Nat, changed :- Bool] World
  (if (ready-id w d) (:world (settle-res w d changed)) w))
(a/defn settle-done [w :- World, d :- Nat, changed :- Bool] Bool
  (match (:rest (settle-res w d changed)) nil true (cons h t) false))

;; dep edges on final debtors are removed after the delivery (T10)
(a/defn finalize-if-final [w :- World, d :- Nat] World (if (deb-final w d) (t10-finalize-debtor w d) w))

;; ---- T12 complete(R, result)
(a/defn run-complete-row [r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) act-done (:mode r) false
             (:effect-index r) (:finalizers r) (:resources r)))
;; T12's cutoff (§3.4 `=`): the item carries the engine's recorded decision `chg` (:changed). The
;; result is kept (no version bump, settle unchanged) when the engine did not record a change and the
;; opaque value Nats agree. Value Nats are identities (§11.4): two distinct objects can share one
;; (the engine's control signals 1/2, a JS NaN), so `chg` alone can say changed.
(a/defn res-same [a :- RunResult, b :- RunResult] Bool (Bool.and (Nat.beq (:tag a) (:tag b)) (Nat.beq (:val a) (:val b))))
(a/defn res-keep [chg :- Bool, a :- RunResult, b :- RunResult] Bool (Bool.and (Bool.not chg) (res-same a b)))
;; current run: result, version (+1 unless kept, `res-keep`), done-epoch; the
;; adoption ends with the run (Z#21: baselines discarded)
(a/defn comp-result-row [res :- RunResult, chg :- Bool, ep :- Nat, c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) ep
              (:pending c) (:rank c) (if (res-keep chg res (:result c)) (:version c) (+ (:version c) 1)) res (:idle c)
              (:validity c) (tbl-filter (creation-revisited c) (:basis c)) (List.nil Created) (List.nil AdoptBase) (:handles c) (:tomb c) (:restart c)
              (List.nil Nat) (List.nil PrefixRead) (:started c)))
(a/defn task-result-row [res :- RunResult, t :- TaskRow] TaskRow (TaskRow.mk (:id t) (:owner t) (:run t) res (:handles t) (:inputs t) (:local t)))

;; creations of the predecessor that this run did not re-create are released: the tasks
;; among them that still run are cancelled (§5.2)
(a/defn released-task-ids [w :- World, c :- CompRow] (List Nat)
  (tbl-filter (released-run w (created-ids (tbl-filter (creation-revisited c) (:basis c))))
              (nat-app (:prefix-creations c) (created-ids (:adopt-basis c)))))
(a/defn released-runs [w :- World, c :- CompRow] (List Nat)
  (task-runs w (released-task-ids w c)))

;; A completed task fires `on-task`: its wait creditors (activations and host waits),
;; the dep edges of computations awaiting it, and its persistent observe edges.

(a/defn complete-comp [w :- World, r :- RunRow, c :- CompRow, res :- RunResult, chg :- Bool] Casc
  (Casc.mk (settle (drop-edges (cancel-res (comp-upd w (:id c) (comp-result-row res chg (:epoch r))) r)
                              (keep-completed-edge c)) (:id c)
                   (Bool.not (res-keep chg res (:result c))))
           (cancel-jobs (released-runs w c))))
(a/defn complete-task [w :- World, r :- RunRow, k :- Nat, res :- RunResult] Casc
  (Casc.mk (nat-fold (fire-edge res) (cancel-res (task-upd w k (task-result-row res)) r)
                     (tbl-scan edge-id (on-task k) (:edges w)))
           (cancel-jobs (owned-runs w (scope-subtree w (:scope r))))))
;; R done; by kind of entity; a stale computation run's result is discarded (W#1)
(a/defn complete-body [w :- World, r :- RunRow, res :- RunResult, chg :- Bool] Casc
  (match (comp-find w (:of r))
    none (match (task-find w (:of r))
           none (Casc.mk w (List.nil Job))
           (some k) (complete-task w r (:id k) res))
    (some c) (if (Nat.beq (:epoch r) (:epoch c)) (complete-comp w r c res chg) (Casc.mk w (List.nil Job)))))
;; then: cleanup[R] unless retirable, the cancels and T13 (cascade), T10 on the entity when it
;; is final (a completed task; a final computation)
(a/defn retire-after [w :- World, rid :- Nat] World
  (match (run-find w rid)
    none w
    (some r) (if (retirable r) w (cleanup-set w rid (cleanup-rows-of w r)))))
(a/defn complete-raw [w :- World, r :- RunRow, res :- RunResult, chg :- Bool] World
  (finalize-if-final
    (run-cascade (retire-after (:world (complete-body (run-upd w (:id r) run-complete-row) r res chg)) (:id r))
                 (List.append Job (:rest (complete-body (run-upd w (:id r) run-complete-row) r res chg))
                              (List.cons Job (Job.jretire (:id r)) (List.nil Job))))
    (:of r)))

(a/defn run-normal [r :- RunRow] Bool (Bool.and (run-alive r) (Nat.beq (:mode r) mode-normal)))
;; §4.3 (a): a router's worker ended: its obligation runs with the outcome its tagged catch staged
;; (Item.router-stage), else its own result (err v: failed v; ok: the end); after the run's completion (the worker
;; has no handle, so its result reaches no one; the obligation reads only R's row)
(a/defn done-tag [x :- RouterRow, res :- RunResult] Nat
  (if (Nat.beq (:staged x) 0) (if (Nat.beq (:tag res) res-err) rs-failed rs-ended) (:staged x)))
(a/defn done-val [x :- RouterRow, res :- RunResult] Nat
  (if (Nat.beq (:staged x) 0) (if (Nat.beq (:tag res) res-err) (:val res) 0) (:staged-val x)))
(a/defn oblig-done [w :- World, k :- Nat, res :- RunResult] World
  (match (router-of-worker k (:routers w)) none w (some x) (oblig-raise w x (done-tag x res) (done-val x res))))
(a/defn t12-complete [w :- World, st :- Nat, tag :- Nat, v :- Nat, chg :- Bool] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (if (run-normal r) (accept (oblig-done (complete-raw w r (RunResult.mk tag v) chg) (:of r) (RunResult.mk tag v))) (refuse w))))

;; ===========================================================================
;; Part F. T6 await(R, ds, mode) (X#4, Z#7, Z#28), T22 host-await (Z#27), T8 with validation,
;; the scheduling choice
;; ===========================================================================

(a/defn deb-exists [w :- World, d :- Nat] Bool
  (Bool.or (comp-has w d) (Bool.or (task-has w d) (Bool.or (source-has w d) (resource-has w d)))))
;; the debtor-list without repetitions, first occurrences in order
(a/defn nat-distinct-acc [seen :- (List Nat), xs :- (List Nat)] (List Nat)
  (match xs nil (List.nil Nat)
         (cons h t) (if (nat-mem h seen) (nat-distinct-acc seen t)
                        (List.cons Nat h (nat-distinct-acc (List.cons Nat h seen) t)))))
(a/defn nat-distinct [xs :- (List Nat)] (List Nat) (nat-distinct-acc (List.nil Nat) xs))
(a/defn nat-len [xs :- (List Nat)] Nat (match xs nil 0 (cons h t) (+ (nat-len t) 1)))

;; fast path (T6): a live computation (or a valid idle one, read without reactivation), a
;; completed task, a closed source, a fired resource
(a/defn res-fired [w :- World, d :- Nat] Bool
  (match (resource-find w d) none false (some z) (Nat.beq (:phase z) rp-fired)))
;; Z#31: a signal or cell is read at once (a dep edge like track in a computation, a snapshot
;; in a task)
(a/defn sig-cell [w :- World, d :- Nat] Bool
  (match (source-find w d) none false
         (some s) (Bool.or (Nat.beq (:kind s) sk-signal) (Nat.beq (:kind s) sk-cell))))
(a/defn fast-ready [w :- World, d :- Nat] Bool
  (match (comp-find w d)
    none (Bool.or (deb-final w d) (Bool.or (res-fired w d) (sig-cell w d)))
    (some c) (Bool.or (comp-live c) (Bool.and (:idle c) (valid-idle w c)))))

;; member edges: in a computation run a dep edge (creditor C) for C/K/X debtors, a wait edge
;; (creditor A) otherwise and for resources (Z#6); cont per §2's re-entrancy rule (Y#3):
;; cont = k only for mode `one` in a run with no finalizer entry (neither an open region nor a
;; running finally clause: T11 must not re-enter a clause) and no resource, as `track-cont`
(a/defn fin-region [fz :- Finalizer] Bool
  (match (:boundary fz) (inactive) true (executing b) false (waiting b q) false))
(a/defn await-cont [r :- RunRow, mode :- Nat, k :- Nat] Nat
  (if (Bool.and (Nat.beq mode am-one) (Bool.and (fins-empty (:finalizers r)) (nats-empty (:resources r)))) k cont-restart))
(a/defn as-dep [w :- World, r :- RunRow, d :- Nat] Bool (Bool.and (in-comp w r) (Bool.not (resource-has w d))))
;; a dep member on a signal or cell records the source's state as its baseline at the site (engine
;; `await-group!`: E-BASE := X-VALUE), whether or not the fast path then fills it (Z#61: after the
;; resolving fill it does not)
(a/defn await-edge [w :- World, r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, d :- Nat] EdgeRow
  (if (as-dep w r d)
      (EdgeRow.mk 0 ek-dep (:of r) d (await-cont r mode k) (:effect-index r) ph-armed false false 0
                  (sig-cell w d) (if (sig-cell w d) (deb-value w d) 0) (if (sig-cell w d) (deb-version w d) 0) 0)
      (EdgeRow.mk 0 ek-wait a d cont-restart (:effect-index r) ph-armed false false 0 false 0 0 0)))
;; re-await of an existing site edge: re-armed with the new cont (its baseline stays)
(a/defn edge-reawait [c :- Nat, e :- EdgeRow] EdgeRow
  (EdgeRow.mk (:id e) (:kind e) (:creditor e) (:debtor e) c (:at e) ph-armed (:marked e) false 0
              (:has-base e) (:base-value e) (:base-version e) (:send-code e)))

(a/structure DE [] (deb Nat) (edge Nat))
(a/structure AwAcc [] (world World) (pairs (List DE)) (ok Bool))
;; one distinct debtor: reuse C's dep edge at this site (re-await ends adoption, Z#21) or insert
;; a fresh one (ids consecutive in debtor-list order); a new dep edge on a computation is
;; followed by the I12 raise, whose failure (the propagation reached the debtor: a cycle, or
;; out of fuel) clears `ok`, and T6 then refuses (::cycle)
(a/defn await-new-dep [w :- World, r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, d :- Nat] RaiseRes
  (raise-run (insert-edge-checked w (await-edge w r a mode k d)) (:of r) d))
(a/defn await-step [r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, acc :- AwAcc, d :- Nat] AwAcc
  (if (as-dep (:world acc) r d)
      (match (site-edge (:edges (:world acc)) (:of r) (:effect-index r) d)
        none (AwAcc.mk (comp-upd (:world (await-new-dep (:world acc) r a mode k d))
                                 (:of r) (comp-consume-adopt (:effect-index r) d))
                       (List.cons DE (DE.mk d (:next-id (:world acc))) (:pairs acc))
                       (Bool.and (:ok acc) (:ok (await-new-dep (:world acc) r a mode k d))))
        (some e) (AwAcc.mk (comp-upd (edge-upd (:world acc) (:id e) (edge-reawait (await-cont r mode k)))
                                     (:of r) (comp-consume-adopt (:effect-index r) d))
                           (List.cons DE (DE.mk d (:id e)) (:pairs acc)) (:ok acc)))
      (AwAcc.mk (insert-edge-checked (:world acc) (await-edge (:world acc) r a mode k d))
                (List.cons DE (DE.mk d (:next-id (:world acc))) (:pairs acc)) (:ok acc))))
(a/defn await-wire [r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, acc :- AwAcc, ds :- (List Nat)] AwAcc
  (match ds nil acc (cons d t) (await-wire r a mode k (await-step r a mode k acc d) t)))

(a/defn pair-edge [d :- Nat, ps :- (List DE)] Nat
  (match ps nil 0 (cons h t) (if (Nat.beq (:deb h) d) (:edge h) (pair-edge d t))))
(a/defn mk-members [ps :- (List DE), i :- Nat, ds :- (List Nat)] (List Member)
  (match ds nil (List.nil Member)
         (cons d t) (List.cons Member (Member.mk (pair-edge d ps) i) (mk-members ps (+ i 1) t))))
(a/defn none-slots [ds :- (List Nat)] (List RunResult)
  (match ds nil (List.nil RunResult) (cons h t) (List.cons RunResult none-result (none-slots t))))
(a/defn act-set-members [ms :- (List Member), a :- ActRow] ActRow
  (ActRow.mk (:id a) (:run a) (:mode a) ms (:slots a) (:remaining a) (:cont a) (:spawned a)))

;; fast fills: a ready debtor fills its slot(s) in the same commit (T9 on its member edge),
;; while that edge is still an unfilled member: once the activation resolved (`any` on its
;; first fill, a failing `all` on its first err, Z#61) the later ready debtors fill nothing and
;; their edges stay as wired (engine `await-group!`: the fast path stops at the winner; a T9
;; on such a dep edge would be an invalidation of the awaiting computation). Such an edge on a
;; final debtor goes with T10 after the fills (`finalize-if-final` in await-post, as the engine's
;; removal of final debtors' site edges).
(a/defn still-member [w :- World, x :- Nat] Bool (tbl-any (act-has-member x) (:acts w)))
(a/defn fast-fill [ps :- (List DE), w :- World, d :- Nat] World
  (if (fast-ready w d)
      (if (still-member w (pair-edge d ps)) (fire-edge (deb-result w d) w (pair-edge d ps)) w)
      w))
(a/defn run-park-row [r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) act-parked (:mode r) false
             (:effect-index r) (:finalizers r) (:resources r)))
;; the run parks unless the fast path resumed it (its slice then continues, reading B6)
(a/defn park-if [w :- World, a :- Nat, rid :- Nat] World
  (if (act-has w a) (run-upd w rid run-park-row) w))

;; Activation A = next-id (always allocated, Z#28; no row remains when the fast path fills
;; every slot), then, in a computation run, the reactivation edges of valid idle debtors
;; (reactive demand, §3.4), then the member edges in debtor-list order. Other demand is the
;; T5/T11 item the engine issues next (reading B1).
(a/defn await-pre [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)] World
  (nat-fold demand-reactive
            (bump (act-ins (run-upd w (:id r) run-tick)
                           (ActRow.mk (:next-id w) (:id r) mode (List.nil Member) (none-slots ds) (nat-len ds) k mine)))
            (nat-distinct ds)))
(a/defn await-acc [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)] AwAcc
  (await-wire r (:next-id w) mode k (AwAcc.mk (await-pre w r ds mode k mine) (List.nil DE) true) (nat-distinct ds)))
(a/defn await-post [a :- Nat, rid :- Nat, ds :- (List Nat), acc :- AwAcc] World
  (nat-fold finalize-if-final
    (park-if (nat-fold (fast-fill (:pairs acc))
                       (act-upd (:world acc) a (act-set-members (mk-members (:pairs acc) 0 ds)))
                       (nat-distinct ds))
             a rid)
    (nat-distinct ds)))
(a/defn await-raw [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)] World
  (await-post (:next-id w) (:id r) ds (await-acc w r ds mode k mine)))

;; ::cycle (I12): a computation must not await itself or a computation that reaches it through
;; active dependencies or the dependencies an idle computation could restore.
(a/defn dep-debtors [es :- (List EdgeRow), x :- Nat] (List Nat)
  (match es nil (List.nil Nat)
         (cons h t) (if (Bool.and (Nat.beq (:creditor h) x) (Nat.beq (:kind h) ek-dep))
                        (List.cons Nat (:debtor h) (dep-debtors t x)) (dep-debtors t x))))
(a/defn cycle-debtors [w :- World, x :- Nat] (List Nat)
  (match (comp-find w x)
    none (List.nil Nat)
    (some c)
    (if (:idle c)
        (let [ds (valid-debtors (:validity c))]
          (if (Bool.or (Nat.beq (:done-epoch c) 0) (reach-mem 0 ds))
              (List.nil Nat)
              (tbl-filter (comp-has w) ds)))
        (tbl-filter (comp-has w) (dep-debtors (:edges w) x)))))

;; Each computation expands at most once. Charge its outgoing neighbors to
;; the active edge rows or to its saved validity entries. Building the
;; budget traverses each table once, without looking up unrelated neighbors.
(a/defn cycle-fuel [w :- World, ds :- (List Nat)] (List Nat)
  (List.cons Nat 0 (List.append Nat ds
    (List.append Nat (tbl-ids edge-id (:edges w)) (all-valid-zeros (:comps w))))))
(a/defn await-cycle [w :- World, r :- RunRow, ds :- (List Nat)] Bool
  (Bool.and (in-comp w r)
            (reach-mem (:of r) (:visited (reach-run-l (cycle-fuel w ds) (cycle-debtors w) ds)))))

(a/defn mode-ok [mode :- Nat, ds :- (List Nat)] Bool
  (Bool.and (Nat.ble mode am-any)
            (Bool.and (Nat.blt 0 (nat-len ds)) (Bool.or (Bool.not (Nat.beq mode am-one)) (Nat.beq (nat-len ds) 1)))))
(a/defn await-ok [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, fresh :- Nat] Bool
  (Bool.and (Nat.beq fresh (:next-id w))
   (Bool.and (run-normal r)
    (Bool.and (mode-ok mode ds)
     (Bool.and (tbl-all (deb-exists w) ds) (Bool.not (await-cycle w r ds)))))))

(a/defn t6-await [w :- World, st :- Nat, ds :- (List Nat), mode :- Nat, k :- Nat, fresh :- Nat, mine :- (List Nat)] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (if (Bool.and (await-ok w r ds mode fresh) (:ok (await-acc w r ds mode k mine)))
                 (accept (await-raw w r ds mode k mine)) (refuse w))))

;; ---- T22 host-await(d) / host-unawait(e) (Z#27): a pending host-wait edge (kind wait,
;; creditor host = 0) is root 7. It is consumed when d settles (`settle-host`), completes (a
;; task's wait creditors), fires (a resource), or at once when d is already ready (fast path:
;; a live or valid idle computation, a completed task, a closed source, a fired resource).
;; An invalid idle or dirty d is demanded by the T5/T11 item that follows (reading B1).
(a/defn host-wait-edge [d :- Nat] EdgeRow
  (EdgeRow.mk 0 ek-wait 0 d cont-restart 0 ph-armed false false 0 false 0 0 0))
;; the edge (fresh), then the demand (Z#33: an idle d leaves idle; a valid one is reactivated)
(a/defn host-await-dem [w :- World, d :- Nat] World (demand-reactive (insert-edge-checked w (host-wait-edge d)) d))
(a/defn host-await-raw [w :- World, d :- Nat] World
  (if (fast-ready (host-await-dem w d) d)
      (fire-edge (deb-result (host-await-dem w d) d) (host-await-dem w d) (:next-id w))
      (host-await-dem w d)))
(a/defn t22-host-await [w :- World, d :- Nat, fresh :- Nat] Outcome
  (if (Bool.and (Nat.beq fresh (:next-id w)) (deb-exists w d)) (accept (host-await-raw w d)) (refuse w)))
(a/defn t22-host-unawait [w :- World, x :- Nat] Outcome
  (match (edge-find w x)
    none (refuse w)
    (some e) (if (Bool.and (Nat.beq (:kind e) ek-wait) (Nat.beq (:creditor e) 0)) (accept (remove-edge w x)) (refuse w))))

;; ---- T8 observe with validation (§3.4) and the Z#15 initial delivery: the edge is
;; registered (delivered at once when d can be read at once, `observe-ready`), d is demanded reactively
;; (a valid idle computation is reactivated, its edges get the next ids), and a d that became
;; live is delivered (seen = none -> its version)
(a/defn observe-raw [w :- World, d :- Nat, cb :- Nat] World
  (if (observe-ready (demand-reactive (insert-edge-fresh w (observe-edge w d cb)) d) d)
      (fire-edge (deb-result (demand-reactive (insert-edge-fresh w (observe-edge w d cb)) d) d)
                 (demand-reactive (insert-edge-fresh w (observe-edge w d cb)) d) (:next-id w))
      (demand-reactive (insert-edge-fresh w (observe-edge w d cb)) d)))
(a/defn t8-observe-any-kind [w :- World, d :- Nat, cb :- Nat, fresh :- Nat] Outcome
  (if (Bool.and (Nat.beq fresh (:next-id w)) (edge-ok-in w (observe-edge w d cb)))
      (accept (observe-raw w d cb))
      (refuse w)))

;; ---- the scheduling choice (D0): an active normal run without the slice gets it, when no
;; run holds one (cleanup slices of unwinding runs are not modelled)
(a/defn run-enter-row [r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) (:act r) (:mode r) true
             (:effect-index r) (:finalizers r) (:resources r)))
(a/defn run-slice [r :- RunRow] Bool (:slice r))
(a/defn sealed-wait [r :- RunRow] Bool
  (match (:finalizers r) nil false
         (cons h tail) (match (:boundary h) (inactive) false (executing b) false (waiting b q) true)))

(a/defn schedule-ok [w :- World, r :- RunRow] Bool
  (Bool.and (Nat.beq (:act r) act-active)
   (Bool.and (Nat.beq (:mode r) mode-normal)
    (Bool.and (Bool.not (:slice r)) (Bool.and (Bool.not (sealed-wait r)) (Bool.not (tbl-any run-slice (:runs w))))))))
(a/defn t-schedule [w :- World, rid :- Nat] Outcome
  (match (run-find w rid)
    none (refuse w)
    (some r) (if (schedule-ok w r) (accept (run-upd w rid run-enter-row)) (refuse w))))

;; ---- handle-new x (Z#29): a row's handle count goes from 0 to 1 (computation, task, source
;; or publication, searched in that order); any other count, or no row, refuses; so does a
;; tombstone (engine: handle! on an existing row only runs through adoption, which finds the row
;; through a reference, and a tombstone has none)
(a/defn comp-first-handle [c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c) (:basis c)
              (:adopt-basis c) (:adopt-baselines c) 1 (:tomb c) (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))
(a/defn task-first-handle [t :- TaskRow] TaskRow (TaskRow.mk (:id t) (:owner t) (:run t) (:result t) 1 (:inputs t) (:local t)))
(a/defn source-first-handle [s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (:version s) (:open s) 1 (:queue s) (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
(a/defn pub-first-handle [p :- PubRow] PubRow (PubRow.mk (:id p) (:edge p) (:basis p) 1))

(a/defn new-pub-handle [w :- World, x :- Nat] Outcome
  (match (pub-find w x) none (refuse w)
         (some p) (if (Nat.beq (:handles p) 0) (accept (pub-upd w x pub-first-handle)) (refuse w))))
(a/defn new-source-handle [w :- World, x :- Nat] Outcome
  (match (source-find w x) none (new-pub-handle w x)
         (some s) (if (Nat.beq (:handles s) 0) (accept (source-upd w x source-first-handle)) (refuse w))))
(a/defn new-task-handle [w :- World, x :- Nat] Outcome
  (match (task-find w x) none (new-source-handle w x)
         (some t) (if (Nat.beq (:handles t) 0) (accept (task-upd w x task-first-handle)) (refuse w))))
(a/defn t-handle-new [w :- World, x :- Nat] Outcome
  (match (comp-find w x) none (new-task-handle w x)
         (some c) (if (Nat.beq (:handles c) 0) (if (:tomb c) (refuse w) (accept (comp-upd w x comp-first-handle))) (refuse w))))

;; ---- `any` and `all` losers (T6, Z#61): when an `any` activation resumed, or an `all` one
;; failed fast (its row is gone and its run is not done), the tasks R created for this await
;; (`spawned`, from the item) that are still running and have no other creditor (no edge names
;; them) are cancelled (T14, cascade). Applied after every accepted raw transition (`then-cancel-losers`), by
;; comparing the activations before and after. The engine (`resume-at-fill!`) cancels for an
;; `all` only when a slot failed (A-WINNER); the model does not tell the two ways an `all` row
;; goes, and need not: an `all` that resumed with every slot filled has no running member task
;; (a task fills its slot when it completes, T12, whose run is done by then).
(a/defn loser-task [w1 :- World, s :- Nat, k :- Nat] Bool
  (Bool.and (tbl-all (no-debtor k) (:edges w1))
            (match (task-find w1 k) none false
                   (some t) (Bool.and (Nat.beq (:owner t) s) (opt-test run-alive (run-find w1 (:run t)))))))
(a/defn run-of-task [w1 :- World, r :- RunRow] Bool (task-has w1 (:of r)))
(a/defn group-mode [m :- Nat] Bool (Bool.or (Nat.beq m am-any) (Nat.beq m am-all)))
(a/defn any-resolved [w1 :- World, a :- ActRow] Bool
  (Bool.and (group-mode (:mode a))
            (Bool.and (Bool.not (act-has w1 (:id a)))
                      (Bool.and (opt-test run-alive (run-find w1 (:run a))) (opt-test (run-of-task w1) (run-find w1 (:run a)))))))
(a/defn run-scope-of [w1 :- World, rid :- Nat] Nat (match (run-find w1 rid) none 0 (some r) (:scope r)))
(a/defn loser-runs [w1 :- World, a :- ActRow] (List Nat)
  (task-runs w1 (tbl-filter (loser-task w1 (run-scope-of w1 (:run a))) (:spawned a))))
(a/defn cancel-losers [w0 :- World, w1 :- World] World
  (run-cascade w1 (cancel-jobs (tbl-gather (any-resolved w1) (loser-runs w1) (:acts w0)))))

;; ---- source rows
(a/defn source-bump [s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (+ (:version s) 1) (:open s) (:handles s) (:queue s)
                (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
(a/defn source-enqueue [v :- Nat, s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (:version s) (:open s) (:handles s)
                (List.append Nat (:queue s) (List.cons Nat v (List.nil Nat)))
                (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
(a/defn source-permit [s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (+ (:state s) 1) (:version s) (:open s) (:handles s) (:queue s)
                (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
(a/defn nat-tail [xs :- (List Nat)] (List Nat) (match xs nil (List.nil Nat) (cons h t) t))
;; take's immediate path: a mailbox drops its head message, a semaphore one permit; version + 1 (as the
;; engine). Nothing left (reached only on a closed source, Z#57: the take fails with err ::closed): unchanged.
(a/defn source-available [s :- SourceRow] Bool
  (if (Nat.beq (:kind s) sk-mailbox) (Bool.not (nats-empty (:queue s))) (Nat.blt 0 (:state s))))
(a/defn source-consume [s :- SourceRow] SourceRow
  (if (source-available s)
      (if (Nat.beq (:kind s) sk-mailbox)
          (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (+ (:version s) 1) (:open s) (:handles s) (nat-tail (:queue s))
                       (:rtask s) (:next s) (:tail s) (:fail s) (:max s))
          (SourceRow.mk (:id s) (:owner s) (:kind s) (- (:state s) 1) (+ (:version s) 1) (:open s) (:handles s) (:queue s)
                (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
      s))

;; ---- waiters (§4.3): the oldest (smallest id) armed wait edge on x whose activation can
;; receive: its run is current (a task run, or a current computation run) and parked. Waiters
;; of stale runs are skipped; a cancelled run's waiters are already gone with its activation.
(a/defn act-receives [w :- World, a :- ActRow] Bool
  (Bool.and (run-current w (:run a)) (opt-test run-parked (run-find w (:run a)))))
(a/defn waiter-ok [w :- World, x :- Nat, e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:kind e) ek-wait)
   (Bool.and (Nat.beq (:debtor e) x)
    (Bool.and (Nat.beq (:phase e) ph-armed) (opt-test (act-receives w) (act-find w (:creditor e)))))))
(a/defn min-id [best :- Nat, es :- (List EdgeRow)] Nat
  (match es nil best
         (cons h t) (min-id (if (Bool.or (Nat.beq best 0) (Nat.blt (:id h) best)) (:id h) best) t)))
(a/defn oldest-waiter [w :- World, x :- Nat] Nat (min-id 0 (tbl-filter (waiter-ok w x) (:edges w))))

;; ---- deliver(X, v) (§4.3): once (a deferred, open, version 0): state := v, version := 1;
;; its dep and observe edges fire (Z#36: not a write, no computation consumed the undelivered
;; deferred, so nothing is marked), every wait edge on X fires with ok v (host waits
;; consumed), then T10 finalizes X (it is final, D1)
(a/defn deliverable [s :- SourceRow] Bool
  (Bool.and (Nat.beq (:kind s) sk-deferred) (Bool.and (:open s) (Nat.beq (:version s) 0))))
(a/defn deliver-fire [w :- World, x :- Nat, v :- Nat] World
  (nat-fold (fire-edge (RunResult.mk res-ok v)) (source-upd w x (source-write v)) (edges-onto x (:edges w))))
(a/defn deliver-raw [w :- World, x :- Nat, v :- Nat] World
  (t10-finalize-debtor (nat-fold (fire-edge (RunResult.mk res-ok v)) (deliver-fire w x v) (waits-on x (:edges w))) x))
(a/defn t-deliver [w :- World, x :- Nat, v :- Nat] Outcome
  (match (source-find w x)
    none (refuse w)
    (some s) (if (deliverable s) (accept (deliver-raw w x v)) (refuse w))))

;; ---- post(X, v) / release(X) (§4.3): version + 1; the oldest receiving waiter gets the
;; message (ok v) / the permit (ok 1) through T9 (its `one` activation resumes); otherwise the
;; message is appended to the queue / the permit count goes up. Refused on a closed source
;; (read-only, T16; reading B18).
(a/defn serve-or [w :- World, x :- Nat, res :- RunResult, keep :- (=> SourceRow SourceRow)] World
  (if (Nat.beq (oldest-waiter w x) 0) (source-upd w x keep) (fire-edge res w (oldest-waiter w x))))
(a/defn post-raw [w :- World, x :- Nat, v :- Nat] World
  (serve-or (source-upd w x source-bump) x (RunResult.mk res-ok v) (source-enqueue v)))
(a/defn release-raw [w :- World, x :- Nat] World
  (serve-or (source-upd w x source-bump) x (RunResult.mk res-ok 1) source-permit))
(a/defn open-kind [k :- Nat, s :- SourceRow] Bool (Bool.and (Nat.beq (:kind s) k) (:open s)))
(a/defn t-post [w :- World, x :- Nat, v :- Nat] Outcome
  (match (source-find w x)
    none (refuse w)
    (some s) (if (open-kind sk-mailbox s) (accept (post-raw w x v)) (refuse w))))
;; Z#62: a release at the semaphore's maximum (`max`, its permit count at creation) is refused
;; (engine `release-permit!`: logged `[:release x]` refused, and the host call throws)
(a/defn releasable [s :- SourceRow] Bool
  (Bool.and (open-kind sk-semaphore s) (Nat.blt (:state s) (:max s))))
(a/defn t-release [w :- World, x :- Nat] Outcome
  (match (source-find w x)
    none (refuse w)
    (some s) (if (releasable s) (accept (release-raw w x)) (refuse w))))

;; ---- take(X) (§4.3; acquire is a take on a semaphore, as the engine logs it): a body effect
;; of a normal run (B8: a cleanup slice cannot park), on a mailbox or semaphore. It always
;; allocates two ids, A = fresh and its wait edge E = fresh + 1 (as the engine). Available
;; (a queued message / a permit, also on a closed source, Z#57): consumed at once (version + 1),
;; nothing kept, the run keeps its slice. Closed with nothing left (Z#57): fails at once with
;; err ::closed (the run continues through its error continuation, opaque here): the same
;; commit as the available path without the consumption (`take-now`, `source-consume` leaves
;; the row unchanged; no version step, as the engine). Otherwise (open, nothing available)
;; A {one, slot 0, cont k} with the wait edge E on X (at = effect-index); the run parks.
(a/defn take-ready [w :- World, r :- RunRow, s :- SourceRow] Bool
  (Bool.and (run-current w (:id r)) (Bool.or (source-available s) (Bool.not (:open s)))))
(a/defn takeable [s :- SourceRow] Bool
  (Bool.or (Nat.beq (:kind s) sk-mailbox) (Nat.beq (:kind s) sk-semaphore)))
(a/defn run-tick-park [r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) act-parked (:mode r) false
             (+ (:effect-index r) 1) (:finalizers r) (:resources r)))
(a/defn take-act [w :- World, r :- RunRow, k :- Nat] ActRow
  (ActRow.mk (:next-id w) (:id r) am-one (List.cons Member (Member.mk (+ (:next-id w) 1) 0) (List.nil Member))
             (List.cons RunResult none-result (List.nil RunResult)) 1 k (List.nil Nat)))
(a/defn take-edge [r :- RunRow, a :- Nat, x :- Nat] EdgeRow
  (EdgeRow.mk 0 ek-wait a x cont-restart (:effect-index r) ph-armed false false 0 false 0 0 0))
(a/defn take-park [w :- World, r :- RunRow, x :- Nat, k :- Nat] World
  (run-upd (insert-edge-checked (bump (act-ins w (take-act w r k))) (take-edge r (:next-id w) x)) (:id r) run-tick-park))
(a/defn take-now [w :- World, r :- RunRow, x :- Nat] World
  (bump (bump (run-upd (source-upd w x source-consume) (:id r) run-tick))))
(a/defn t-take [w :- World, st :- Nat, x :- Nat, k :- Nat, fresh :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (match (source-find w x)
               none (refuse w)
               (some s) (if (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (takeable s)))
                            (if (take-ready w r s) (accept (take-now w r x)) (accept (take-park w r x k)))
                            (refuse w)))))

;; ---- T17 arm (Z#55): a resource effect (`offload f`, `sleep`) is ONE body effect
;; `arm st kind k fresh` of a normal run (B8/Z#40: a cleanup slice cannot park): the armed
;; resource Z = fresh (owned by the run, at = effect-index, step.clj `arm-raw`), then a `one`
;; activation A = fresh + 1 (cont k) over Z's wait edge E = fresh + 2 (at = the same index), and
;; the run parks (`take-park` on the armed row); effect-index advances once. kind: timer (0) or
;; offload (2), the engine's `:timer`/`:offload`. T18 fires E (T9 fills A, the run resumes); T14
;; removes A with E and puts Z in cancelling; T15 acknowledges Z any time it has no edge.
;; C1: `await-op` arms a resource of kind op (its start/cancel arbitration and hooks are the
;; engine's: the log shows arm, fire (the op's result) and acknowledgement). Z#63: an `external` resource has the
;; same lifecycle (arm, then a one-shot completion fire + ack, accepted after release; its cancel leaves the physical
;; completion outstanding): admitted too (C1c stage B sample 35, the first external arm in a sample)
(a/defn arm-kind-ok [kind :- Nat] Bool
  (Bool.or (Nat.beq kind rk-timer) (Bool.or (Nat.beq kind rk-offload) (Bool.or (Nat.beq kind rk-op) (Bool.or (Nat.beq kind rk-external) (Nat.beq kind rk-savepoint))))))
;; S1 (§8.2 "Where" and "Not after T21"): a savepoint is armed only in a task run (a computation body cannot
;; publish) and not in a released world (spindel#402). The engine's `savepoint-effect!` refuses both before any
;; state change; here they are refusals (docs/readings.md R3.1-4)
(a/defn arm-allowed [w :- World, r :- RunRow, kind :- Nat] Bool
  (Bool.and (arm-kind-ok kind)
            (Bool.not (Bool.and (Nat.beq kind rk-savepoint) (Bool.or (:released w) (Bool.not (run-of-task w r)))))))
;; S1: a savepoint armed in this world is one of its own publications (§3.1 root 6): the row is keyed by the
;; resource id z, its edge is the wait edge z + 2 (`arm-park`); the host's handle is not tracked (0). Only the
;; publication list changes, so every other field of the world is the input's by projection.
(a/defn arm-pub-rows [kind :- Nat, z :- Nat, ps :- (List PubRow)] (List PubRow)
  (if (Nat.beq kind rk-savepoint) (List.cons PubRow (PubRow.mk z (+ z 2) (List.nil Nat) 0) ps) ps))
(a/defn arm-pub [w :- World, kind :- Nat, z :- Nat] World (set-pubs w (arm-pub-rows kind z (:pubs w))))
(a/defn arm-park [w :- World, r :- RunRow, kind :- Nat, k :- Nat] World
  (take-park (arm-raw w r kind) (run-arm (:next-id w) r) (:next-id w) k))
(a/defn t17-arm [w :- World, st :- Nat, kind :- Nat, k :- Nat, fresh :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (if (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (arm-allowed w r kind)))
                 (accept (arm-park (arm-pub w kind (:next-id w)) r kind k))
                 (refuse w))))

;; ---- finally regions (B3). `finally-enter st`: a normal run opens a region (innermost first,
;; at = effect-index; the engine holds its refs implicitly, so refs = []);
;; B8: a cleanup slice adds none. `finally-exit st`: the head region closes. For an unwinding
;; run this ends its cleanup slice (B8: a single slice per finalizer): slice := false, then T13
;; (`t13-retire`). Neither is an effect: effect-index is unchanged (engine items
;; `[:finally-enter st]`, `[:finally-exit st]`).
(a/defn run-fin-push [fz :- Finalizer, r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) (:act r) (:mode r) (:slice r)
             (:effect-index r) (List.cons Finalizer fz (:finalizers r)) (:resources r)))
(a/defn fins-tail [fs :- (List Finalizer)] (List Finalizer) (match fs nil (List.nil Finalizer) (cons h t) t))
(a/defn run-fin-pop [r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) (:act r) (:mode r) (:slice r)
             (:effect-index r) (fins-tail (:finalizers r)) (:resources r)))
(a/defn run-fin-pop-end [r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) (:act r) (:mode r) false
             (:effect-index r) (fins-tail (:finalizers r)) (:resources r)))
;; C1 (B8 for normal runs): a region's block runs between its `finally-exit` and the matching
;; `finally-leave` (engine R-INFIN). `finally-exit` replaces the head region (F 0) by a running
;; clause (F 1, at = effect-index, refs []); `finally-leave` pops the head clause. So the list
;; nests regions and running clauses as the CPS body does; the engine's R-FINS is the number of
;; regions (`fin-region`), R-INFIN the number of clauses (`fin-running`).
(a/defn fin-running [fz :- Finalizer] Bool (Bool.not (fin-region fz)))
(a/defn finally-exit-refused [fs :- (List Finalizer)] Bool (match fs nil true (cons h t) (fin-running h)))
(a/defn finally-leave-refused [fs :- (List Finalizer)] Bool (match fs nil true (cons h t) (fin-region h)))
(a/defn fin-mark [r :- RunRow] Finalizer (active-region (:effect-index r) (empty-finalizer-body (:effect-index r))))
(a/defn fins-exit [m :- Finalizer, fs :- (List Finalizer)] (List Finalizer)
  (match fs nil (List.nil Finalizer) (cons h t) (List.cons Finalizer m t)))
(a/defn run-fin-exit [r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) (:act r) (:mode r) (:slice r)
             (:effect-index r) (fins-exit (fin-mark r) (:finalizers r)) (:resources r)))
(a/defn run-in-finally [r :- RunRow] Bool (tbl-any fin-running (:finalizers r)))

(a/defn region-open-ok [r :- RunRow] Bool (Bool.and (run-normal r) (Bool.not (run-in-finally r))))
(a/defn t-finally-enter [w :- World, st :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (if (region-open-ok r)
                 (accept (run-upd w (:id r) (run-fin-push (open-region (:effect-index r)))))
                 (refuse w))))
(a/defn run-unwinding [r :- RunRow] Bool (Nat.beq (:mode r) mode-unwinding))
(a/defn t-finally-exit [w :- World, st :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (if (finally-exit-refused (:finalizers r)) (refuse w) (accept (run-upd w (:id r) run-fin-exit)))))
(a/defn t-finally-leave [w :- World, st :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (if (finally-leave-refused (:finalizers r)) (refuse w) (accept (run-upd w (:id r) run-fin-pop)))))

;; ---- slice-exit r (Z#35): the slice of a cancelled run returns. A cleanup slice runs the
;; whole finally chain (each region's exit a `finally-exit`, committed at the block's start, so
;; the outermost block still runs in the slice after the last exit); when the slice returns,
;; R (done, holding the slice, no open region) releases it and T13 retires it. The engine logs
;; it since Z#49 (older logs: the oracle inserts it when the projection shows the slice gone).
;; `run-fin-pop-end` on an empty region list only clears the slice.
(a/defn exit-ready [r :- RunRow] Bool
  (Bool.and (Nat.beq (:act r) act-done) (Bool.and (:slice r) (fins-empty (:finalizers r)))))
(a/defn t-slice-exit [w :- World, rid :- Nat] Outcome
  (match (run-find w rid)
    none (refuse w)
    (some r) (if (exit-ready r) (accept (t13-retire (run-upd w rid run-fin-pop-end) rid)) (refuse w))))

;; ---- finalize R (B3, B8): the scheduling choice for a cleanup slice. R is done and unwinding
;; with an open finally region, holds no slice, and no run holds one (D0): R gets the slice;
;; its token is then valid for the head finalizer's cleanup slice (§2), which may write,
;; deliver, post, release and arm, and ends with `finally-exit` (B8: it cannot park, spawn or
;; create computations; await/take/complete need a normal run, spawn/create-comp are refused
;; in transition)
(a/defn cleanup-ready [w :- World, r :- RunRow] Bool
  (Bool.and (Nat.beq (:act r) act-done)
   (Bool.and (run-unwinding r)
    (Bool.and (Bool.not (fins-empty (:finalizers r)))
     (Bool.and (Bool.not (:slice r)) (Bool.and (Bool.not (sealed-wait r)) (Bool.not (tbl-any run-slice (:runs w)))))))))
(a/defn t-finalize [w :- World, rid :- Nat] Outcome
  (match (run-find w rid)
    none (refuse w)
    (some r) (if (cleanup-ready w r) (accept (run-upd w rid run-enter-row)) (refuse w))))

;; ---- cancel R (T14 from the host on a task, engine `cancel-task!` logs the task's run): R
;; exists, is not done, is a task's run and holds no slice (D0: host items run between
;; slices; reading B19). An ordinary cancel (debtor side included), cascading.
(a/defn host-cancel-ok [w :- World, r :- RunRow] Bool
  (Bool.and (run-alive r) (Bool.and (Bool.not (:slice r)) (task-has w (:of r)))))
;; C1: a done (unretired) task run that holds no slice is still cancellable (engine `cancel-task!`
;; commits `[:cancel r]` while K.run names it): T14 is idempotent on the run itself, and the
;; cancellation reaches its run scope's subtree at once (R4): the alive runs owned there are
;; cancelled (none, unless work was moved into a scope it still holds). Its fired, unacknowledged
;; await-op has its controller cancelled by the engine (the acknowledgement follows as T15).
(a/defn host-cancel-done [w :- World, r :- RunRow] Bool
  (Bool.and (Bool.not (run-alive r)) (Bool.and (Bool.not (:slice r)) (task-has w (:of r)))))
(a/defn cancel-done [w :- World, r :- RunRow] Outcome
  (if (host-cancel-done w r)
      (accept (run-cascade w (cancel-jobs (owned-runs w (scope-subtree w (:scope r))))))
      (refuse w)))
(a/defn t14-host-cancel [w :- World, rid :- Nat] Outcome
  (match (run-find w rid)
    none (refuse w)
    (some r) (if (host-cancel-ok w r) (t14-cancel w rid false) (cancel-done w r))))

;; ---- open-scope st s / close-scope s (T16, with-scope): open allocates the explicit scope
;; s = fresh as a child of the run's current scope (a body effect of a normal run; not an
;; effect index step, as the engine); close is T16 on an explicit scope (the engine logs it
;; without a token at the end of with-scope; closing a closed scope repeats the cascade)
;; the run's current scope must exist (it always does: a run's scope exists, I1; the guard keeps
;; the new scope's parent existing without that invariant, literal I1 proof spindel.inv.i1-scopes)
(a/defn open-ok [w :- World, r :- RunRow] Bool (Bool.and (region-open-ok r) (scope-has w (cur-scope w r))))
(a/defn t-open-scope [w :- World, st :- Nat, s :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (if (Bool.and (Nat.beq s (:next-id w)) (open-ok w r))
                 (accept (bump (scope-ins w (ScopeRow.mk s (cur-scope w r) scope-explicit true))))
                 (refuse w))))
(a/defn scope-explicit-at [w :- World, s :- Nat] Bool
  (match (scope-find w s) none false (some sc) (Nat.beq (:kind sc) scope-explicit)))
;; the close at the end of a `with-scope` whose scope is gone (T21's wind-down closed and removed it before the
;; run unwound to its end) is accepted and changes nothing, as the engine's `close-scope-fx!` (spec T16: a scope
;; row goes once its subtree is empty; docs/readings.md R3.1-5); a scope that exists but is not explicit is refused
(a/defn close-absent [w :- World, s :- Nat] Outcome (if (scope-has w s) (refuse w) (accept w)))
(a/defn t-close-scope [w :- World, s :- Nat] Outcome
  (if (scope-explicit-at w s) (t16-close-scope w s) (close-absent w s)))

;; ---- detach k s (Q10, §5.2): a task that has not completed and is owned by a scope is
;; re-owned to the open scope s (it outlives its creator), and its run scope is re-parented
;; under s (Z#41, Z#26); the old owner's subtree is then removed when it became empty (W#9;
;; engine `remove-scope-if-empty!`)
(a/defn task-set-owner [s :- Nat, t :- TaskRow] TaskRow
  (TaskRow.mk (:id t) s (:run t) (:result t) (:handles t) (:inputs t) (:local t)))
(a/defn scope-set-parent [p :- Nat, s :- ScopeRow] ScopeRow (ScopeRow.mk (:id s) p (:kind s) (:open s)))
(a/defn task-run-scope [w :- World, t :- TaskRow] Nat (match (run-find w (:run t)) none 0 (some r) (:scope r)))
(a/defn detach-move [w :- World, k :- Nat, s :- Nat, rs :- Nat] World
  (scope-upd (task-upd w k (task-set-owner s)) rs (scope-set-parent s)))
(a/defn remove-empty-at [w :- World, o :- Nat] World (remove-if-empty w (scope-subtree w o)))
;; Z#69: whether scope a is s or on s's parent chain (engine `within?`): the chain is s's
;; `scope-ancestors` (retain, the worklist over the parent fields that Rule R's cleanup uses)
(a/defn scope-within [w :- World, s :- Nat, a :- Nat] Bool
  (Bool.or (Nat.beq s a) (reach-mem a (scope-ancestors w s))))
;; Z#69: s must not lie in the task's own run-scope subtree (else re-parenting the run scope under
;; s closes a cycle of parents, and neither scope is ever removed)
(a/defn detach-ok [w :- World, t :- TaskRow, s :- Nat] Bool
  (Bool.and (Nat.beq (:tag (:result t)) res-none)
    (Bool.and (scope-has w (:owner t))
      (Bool.and (scope-open-at w s) (Bool.not (scope-within w s (task-run-scope w t)))))))
(a/defn t-detach [w :- World, k :- Nat, s :- Nat] Outcome
  (match (task-find w k)
    none (refuse w)
    (some t) (if (detach-ok w t s)
                 (accept (remove-empty-at (detach-move w k s (task-run-scope w t)) (:owner t)))
                 (refuse w))))

;; ---- release-world (T21): released := true; the host-held roots are revoked: observe edges
;; and pending host waits are removed (their callbacks/promises get ::released, not state),
;; pins dropped, pending-activation abandoned; host admissions revoked: every handle count
;; becomes 0 (the released handles' operations fail; reading B20); then T16 on the root scope.
;; Rule R then reclaims every row except cleanup entries (L2: they retire through `finalize`
;; and resource acknowledgements). A second release is refused.
(a/defn not-host [e :- EdgeRow] Bool (Bool.not (host-cred e)))
(a/defn comp-no-handles [c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c) (:basis c)
              (:adopt-basis c) (:adopt-baselines c) 0 (:tomb c) (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))
(a/defn task-no-handles [t :- TaskRow] TaskRow (TaskRow.mk (:id t) (:owner t) (:run t) (:result t) 0 (:inputs t) (:local t)))
(a/defn source-no-handles [s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (:version s) (:open s) 0 (:queue s) (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
(a/defn pub-no-handles [p :- PubRow] PubRow (PubRow.mk (:id p) (:edge p) (:basis p) 0))
(a/defn comp-zero-handles [w :- World, x :- Nat] World (comp-upd w x comp-no-handles))
(a/defn task-zero-handles [w :- World, x :- Nat] World (task-upd w x task-no-handles))
(a/defn source-zero-handles [w :- World, x :- Nat] World (source-upd w x source-no-handles))
(a/defn pub-zero-handles [w :- World, x :- Nat] World (pub-upd w x pub-no-handles))
(a/defn router-no-handles [x :- RouterRow] RouterRow
  (RouterRow.mk (:id x) (:state x) (:ctl x) (:streams x) (:pending x) (:t x) (:worker x) (:scope x)
                (:staged x) (:staged-val x) 0))
(a/defn router-zero-handles [w :- World, x :- Nat] World (router-upd w x router-no-handles))
(a/defn zero-handles [w :- World] World
  (nat-fold router-zero-handles
  (nat-fold pub-zero-handles
    (nat-fold source-zero-handles
      (nat-fold task-zero-handles (nat-fold comp-zero-handles w (tbl-ids comp-id (:comps w))) (tbl-ids task-id (:tasks w)))
      (tbl-ids source-id (:sources w)))
    (tbl-ids pub-id (:pubs w)))
  (tbl-ids router-id (:routers w))))
;; T21: the host's roots go, the pending activation (root 5) with them; the own publications (root 6) stay until
;; each is resumed or abandoned (spec T21 revokes observe, pins and pending-activation only). Fork = snapshot:
;; the inherited rows' admission ends (base := 0), so ordinary Rule R applies to them from here on.
(a/defn revoke-roots [w :- World] World
  (set-base (set-pending-act (set-pins (drop-edges (set-released w true) not-host) (List.nil Nat)) 0) 0))
;; T21's wind-down (spec T21, option C; engine `wind-down!`, spindel#405). The runs already in cleanup when it
;; starts are kept: a done run, or one executing a finally clause (`run-in-finally`, the engine's R-INFIN > 0, set
;; by a plain `finally-exit` as by a lexical `finalizer-enter`). Their run scopes, and the explicit scopes they
;; opened (the explicit chain below them), stay open: their finalizers' cleanup waits and writes go on (Z#56,
;; Z#66), and they close at the run's retirement (T13 step 2). In order: every completed run's armed resources are
;; cancelled (the engine's `cancel!` on a done, uncancelled run); T16 closes the root scope, then every open
;; explicit scope outside the kept region, each without entering a kept run scope (`close-scope-keep`); then T14
;; cancels every run (a cancel job is a no-op on a done run), cascading as any T14 (children, T13). The model
;; folds the closes before the cancels and takes the scopes and runs in table order; the engine cancels the
;; tasks a closing scope owns at once and goes by ascending ID. The final state is the same (the oracle replays
;; it: fragment `:wind-down`, samples 88-92).
(a/defn wind-kept [r :- RunRow] Bool (Bool.or (Bool.not (run-alive r)) (run-in-finally r)))
(a/defn run-scope-id [r :- RunRow] Nat (:scope r))
(a/defn kept-scopes [w :- World] (List Nat) (tbl-scan run-scope-id wind-kept (:runs w)))
;; a subtree that does not enter the scopes in `keep`
(a/defn parent-keep [x :- Nat, keep :- (List Nat), s :- ScopeRow] Bool
  (Bool.and (Nat.beq (:parent s) x) (Bool.not (reach-mem (:id s) keep))))
(a/defn child-scopes-keep [w :- World, keep :- (List Nat), x :- Nat] (List Nat)
  (tbl-scan scope-id (parent-keep x keep) (:scopes w)))
(a/defn scope-subtree-keep [w :- World, s :- Nat, keep :- (List Nat)] (List Nat)
  (:visited (reach-run-l (List.cons Nat 0 (List.cons Nat 0 (tbl-ids scope-id (:scopes w))))
                         (child-scopes-keep w keep) (nz s))))
(a/defn close-scope-keep [keep :- (List Nat), w :- World, s :- Nat] World
  (if (scope-has w s) (t16-close-with-subtree w (scope-subtree-keep w s keep)) w))
;; the kept region: the kept run scopes and the explicit scopes below them through explicit scopes (an explicit
;; scope's nearest run scope is its run's: the engine's `scope-run`)
(a/defn explicit-child [x :- Nat, s :- ScopeRow] Bool
  (Bool.and (Nat.beq (:parent s) x) (Nat.beq (:kind s) scope-explicit)))
(a/defn explicit-children [w :- World, x :- Nat] (List Nat) (tbl-scan scope-id (explicit-child x) (:scopes w)))
(a/defn kept-region [w :- World] (List Nat)
  (:visited (reach-run-l (List.cons Nat 0 (List.append Nat (kept-scopes w) (tbl-ids scope-id (:scopes w))))
                         (explicit-children w) (kept-scopes w))))
(a/defn wind-scope [reg :- (List Nat), s :- ScopeRow] Bool
  (Bool.and (is-open-explicit s) (Bool.not (reach-mem (:id s) reg))))
(a/defn wind-scopes [w :- World] (List Nat) (tbl-scan scope-id (wind-scope (kept-region w)) (:scopes w)))
;; the scopes it closes, read from the world when T21 starts (w0)
(a/defn wind-close [w0 :- World, w :- World] World
  (nat-fold (close-scope-keep (kept-scopes w0)) w (List.cons Nat root-scope-id (wind-scopes w0))))
;; a completed run (done, not cancelled) still holding an armed resource: cancelled (T14's resource part)
(a/defn run-done-normal [r :- RunRow] Bool (Bool.and (Bool.not (run-alive r)) (Nat.beq (:mode r) mode-normal)))
(a/defn done-res-cancel [w :- World, rid :- Nat] World
  (match (run-find w rid) none w (some r) (if (run-done-normal r) (cancel-res w r) w)))
(a/defn wind-start [w :- World] World (nat-fold done-res-cancel (zero-handles (revoke-roots w)) (tbl-ids run-id (:runs w))))
;; §4.3: the close obligations the wind-down runs see the phase :release (`winding`): their pending replies
;; get nothing. At its end every router still running runs its obligation, :cancelled, in ascending ID (the
;; engine's `router-sweep!`; none on reachable states: the cascade cancelled every worker)
;; (the first running row of ID x: R's ID is unique on reachable worlds, as the engine's index is)
(a/defn router-is-running [x :- Nat, r :- RouterRow] Bool (Bool.and (Nat.beq (:state r) rs-running) (Nat.beq (:id r) x)))
(a/defn router-running-of [x :- Nat, xs :- (List RouterRow)] (Option RouterRow)
  (match xs nil (Option.none RouterRow)
         (cons h t) (if (router-is-running x h) (Option.some RouterRow h) (router-running-of x t))))
(a/defn oblig-running [w :- World, x :- Nat] World
  (match (router-running-of x (:routers w)) none w (some rx) (oblig-run w rx rs-cancelled cancelled-code)))
(a/defn oblig-sweep [w :- World] World (nat-fold oblig-running w (tbl-ids router-id (:routers w))))
(a/defn release-world-raw [w :- World] World
  (set-winding (oblig-sweep (run-cascade (wind-close w (wind-start (set-winding w true))) (cancel-jobs (tbl-ids run-id (:runs w)))))
               false))
;; C1 world completion (T21, Z#67), layer 1 part: the world's unretired runs (the engine's W-RUNS:
;; +1 at run creation, -1 at T13; every task and computation run, cleanup included) and the local
;; test; a world is complete once released, with no run left and every owned child world complete
;; or collected (layer 2, the owner relation of spindel.layer2.sys; an unborn instance released before
;; its activation is complete at once)
(a/defn world-runs [w :- World] Nat (List.length (:runs w)))
;; C1c stage B: and no fork marker (the engine's W-OWNED-N all zero and W-NORMALIZE empty, questions 15, 16)
(a/defn forks-nil [fs :- (List ForkRow)] Bool (match fs nil true (cons h t) false))
(a/defn world-quiet [w :- World] Bool (Bool.and (:released w) (Bool.and (Nat.beq (world-runs w) 0) (forks-nil (:forks w)))))

;; C1/E4: an unborn instance (layer 2, layer2/sys.clj `Cell.unborn`) released before its activation: nothing
;; in it runs, its copied work and finalizers included; the engine logs `[:release-world]` and only
;; sets the flag (the instance is complete at once, layer 2); the router obligations it owes are dropped unexecuted
;; (`owed` empties; their routers stay as they are: E4 runs nothing. The engine also reclaims the discarded
;; router graph physically, F3: not a state change, docs/readings.md R-RT-8)
(a/defn release-unborn [w :- World] World (set-owed (set-released w true) (List.nil Nat)))

(a/defn t21-release-world [w :- World] Outcome
  (if (:released w) (refuse w) (accept (release-world-raw w))))

;; §8.1/§8.2 (Item.inherit, internal): the first state of a derived world. A fork, fork effect or instance
;; copies the parent's rows; its own publications start empty (the inherited savepoints are dormant, not
;; §3.1 root 6), and its pending activation is z (root 5: the instance's pending savepoint resource; 0 for
;; a fork). world-step's Rule R then demotes what only the parent's roots held (the engine's
;; `inherited-savepoints!` at the child's first turn). Refused once released, like T21: GK keeps no
;; pending activation in a released world, and no released world is derived from (layer 2's guards).
;; Fork = snapshot: the rows inherited at the cut (id < base) carry no handle in the derived world (the runtime
;; projects an inherited row's count as 0; its admission is the cut, `held`); publications keep theirs.
(a/defn cut-below [b :- Nat, x :- Nat] Bool (Nat.blt x b))
(a/defn inherit-zero [w :- World] World
  (nat-fold router-zero-handles
  (nat-fold source-zero-handles
    (nat-fold task-zero-handles
      (nat-fold comp-zero-handles w (tbl-filter (cut-below (:base w)) (tbl-ids comp-id (:comps w))))
      (tbl-filter (cut-below (:base w)) (tbl-ids task-id (:tasks w))))
    (tbl-filter (cut-below (:base w)) (tbl-ids source-id (:sources w))))
  (tbl-filter (cut-below (:base w)) (tbl-ids router-id (:routers w)))))
(a/defn inherit-raw [w :- World, z :- Nat] World (set-pending-act (set-pubs (inherit-zero w) (List.nil PubRow)) z))
(a/defn t-inherit [w :- World, z :- Nat] Outcome
  (if (:released w) (refuse w) (accept (inherit-raw w z))))

;; ---- T1 in a body (engine `[:create-source st kind v fresh]`): in a computation run, `fresh`
;; naming a source of C's basis or adoption basis adopts it (by creation key, Z#82; no allocation, the
;; kind must match; it moves to the basis at the new site, like a re-spawn); otherwise fresh =
;; next-id creates it, owned by the computation, or in a task run by the run's current scope
;; (reading B22), recorded in a computation's basis. Effect tick either way.
(a/defn source-owner-in-run [w :- World, r :- RunRow] Nat (if (in-comp w r) (:of r) (cur-scope w r)))
(a/defn readopt-source [w :- World, r :- RunRow, x :- Nat] (Option SourceRow)
  (match (comp-find w (:of r))
    none (Option.none SourceRow)
    (some c) (if (reach-mem x (nat-app (created-ids (:basis c)) (created-ids (:adopt-basis c))))
                 (source-find w x) (Option.none SourceRow))))
(a/defn create-source-in-run [w :- World, r :- RunRow, kind :- Nat, v :- Nat] World
  (run-upd (record-basis (bump (source-ins w (new-source (:next-id w) (source-owner-in-run w r) kind v))) r (:next-id w))
           (:id r) run-tick))
(a/defn source-compatible [x :- SourceRow, kind :- Nat, v :- Nat] Bool
  (Bool.and (Nat.beq (:kind x) kind)
            (Bool.or (Bool.not (Bool.or (Nat.beq kind sk-mailbox) (Nat.beq kind sk-stream)))
                     (Nat.beq (:max x) v))))
(a/defn t1-create-nonstream [w :- World, st :- Nat, kind :- Nat, v :- Nat, fresh :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (match (readopt-source w r fresh)
               none (if (Bool.and (Nat.beq fresh (:next-id w)) (source-kind-ok kind))
                        (accept (create-source-in-run w r kind v)) (refuse w))
               (some x) (if (source-compatible x kind v) (accept (respawn-raw w r fresh)) (refuse w)))))

;; ---- B8 for spawn and create-comp: refused in a cleanup slice (a valid token of an
;; unwinding run)
(a/defn run-cleaning [r :- RunRow] Bool (Bool.or (run-unwinding r) (run-in-finally r)))
(a/defn in-cleanup [w :- World, st :- Nat] Bool (opt-test run-cleaning (tok-run w st)))
;; I8 (spindel.inv.i8): a task run spawns a task / creates a source owned by its current scope; refused
;; when that scope is not open. A reachable-equivalent guard (an alive task run's current scope is
;; open: tripwire `cur-open-ok` on the random drivers and the oracle; its proof is obligation P10) that
;; keeps I8's proof local: no new task or source is owned by a closed scope.
(a/defn run-cur-closed [w :- World, r :- RunRow] Bool
  (Bool.and (Bool.not (in-comp w r)) (Bool.not (scope-open-at w (cur-scope w r)))))
(a/defn cur-closed [w :- World, st :- Nat] Bool (opt-test (run-cur-closed w) (tok-run w st)))
;; C1 (Q5, Q8): a released world takes no new root, handle or creation (world-released, below)
(a/defn world-released [w :- World] Bool (:released w))
(a/defn create-in-scope-refused [w :- World, st :- Nat] Bool (Bool.or (Bool.or (in-cleanup w st) (world-released w)) (cur-closed w st)))
(a/defn create-refused [w :- World, st :- Nat] Bool (Bool.or (in-cleanup w st) (world-released w)))
;; Z#43: completion with open finally regions is refused (the CPS body cannot produce it)
(a/defn run-fins-open [r :- RunRow] Bool (Bool.not (fins-empty (:finalizers r))))
(a/defn fins-open [w :- World, st :- Nat] Bool (opt-test run-fins-open (tok-run w st)))
;; a result is ok v or err e (§2); a complete item carrying another tag (none) is malformed and
;; refused (found by the literal I10 proof: a task completed with result none keeps no run)
(a/defn res-tag-ok [tag :- Nat] Bool (Bool.or (Nat.beq tag res-ok) (Nat.beq tag res-err)))
(a/defn complete-refused [w :- World, st :- Nat, tag :- Nat] Bool
  (Bool.or (fins-open w st) (Bool.not (res-tag-ok tag))))

;; ---- create-link (a pull head; engine `[:create-link R L]` / `[:create-link-top root L]`): owned by
;; the root scope, handles 1; in a computation run a creation in its basis (at = effect-index),
;; and `l` naming a link of its basis or adoption basis adopts it (moved to the basis at the new
;; site, like a re-spawn; no allocation, handles unchanged). Effect tick either way.
(a/defn create-link-in-run [w :- World, r :- RunRow] World
  (run-upd (record-basis (bump (source-ins w (new-link (:next-id w) root-scope-id 0))) r (:next-id w)) (:id r) run-tick))
(a/defn t-create-link [w :- World, st :- Nat, l :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (match (readopt-source w r l)
               none (if (Nat.beq l (:next-id w)) (accept (create-link-in-run w r)) (refuse w))
               (some x) (if (Nat.beq (:kind x) sk-link) (accept (respawn-raw w r l)) (refuse w)))))
(a/defn t-create-link-top [w :- World, scope :- Nat, l :- Nat] Outcome
  (if (Bool.and (Nat.beq l (:next-id w)) (scope-open-at w scope))
      (accept (bump (source-ins w (new-link (:next-id w) scope 0))))
      (refuse w)))

;; ---- streams (T1 with kind sk-stream; engine `[:create-source(-top) .. :stream 0 S]`): the stream
;; S = next-id and its first tail, the push link S + 1 (no item of its own), owned by the root scope
(a/defn stream-rows [w :- World, owner :- Nat, v :- Nat] World
  (bump (source-ins (bump (source-ins w (new-stream (:next-id w) owner v)))
                    (new-link (+ (:next-id w) 1) root-scope-id (:next-id w)))))
(a/defn create-stream-in-run [w :- World, r :- RunRow, v :- Nat] World
  (run-upd (record-basis (stream-rows w (source-owner-in-run w r) v) r (:next-id w)) (:id r) run-tick))
;; in a body: as `t1-create-nonstream` (adoption of a stream of C's basis or adoption basis, else fresh = next-id)
(a/defn t1-create-stream [w :- World, st :- Nat, v :- Nat, fresh :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (match (readopt-source w r fresh)
               none (if (Nat.beq fresh (:next-id w)) (accept (create-stream-in-run w r v)) (refuse w))
               (some x) (if (source-compatible x sk-stream v) (accept (respawn-raw w r fresh)) (refuse w)))))
(a/defn t1-create-source [w :- World, st :- Nat, kind :- Nat, v :- Nat, fresh :- Nat] Outcome
  (if (Nat.beq kind sk-stream) (t1-create-stream w st v fresh) (t1-create-nonstream w st kind v fresh)))
(a/defn t1-create-source-top [w :- World, scope :- Nat, kind :- Nat, v :- Nat, fresh :- Nat] Outcome
  (if (Nat.beq kind sk-stream)
      (if (Bool.and (Nat.beq fresh (:next-id w)) (scope-open-at w scope)) (accept (stream-rows w scope v)) (refuse w))
      (t1-create-nonstream-top w scope kind v fresh)))

;; ---- link-demand (`[:link-demand L K]`, after the T6/T22 commit that demanded L): an unrealized
;; open pull link without a live realizer (T14/T21 clear rtask at the realizer's cancel, rule.clj
;; `clear-rtasks`; the realizer is live while its task exists without a result) starts its realizer: task K owned by the root scope (handles 0),
;; its run and run scope (T4's rows, started: its first slice is a scheduling choice); L.rtask := K
(a/defn task-live [w :- World, k :- Nat] Bool
  (match (task-find w k) none false (some t) (Nat.beq (:tag (:result t)) res-none)))
(a/defn realizer-live [w :- World, s :- SourceRow] Bool
  (Bool.and (Bool.not (Nat.beq (:rtask s) 0)) (task-live w (:rtask s))))
(a/defn link-idle [w :- World, s :- SourceRow] Bool
  (Bool.and (link-open s) (Bool.and (Nat.beq (:tail s) 0) (Bool.not (realizer-live w s)))))
(a/defn link-demand-raw [w :- World, l :- Nat] World
  (source-upd (task-upd (spawn-rows w root-scope-id (List.nil Nat) false) (:next-id w) task-no-handles) l (link-set-rtask (:next-id w))))
;; A task and a link can never have the same id. k = l reserves the
;; link itself in the start FIFO, with no task, run or fresh ids. As with
;; task starts the scheduler chooses the next step outside this model.
(a/defn link-reserved [s :- SourceRow] Bool (Nat.beq (:rtask s) (:id s)))
(a/defn demand-ok [w :- World, s :- SourceRow, l :- Nat, k :- Nat] Bool
  (Bool.and (Bool.and (link-idle w s) (Bool.not (link-reserved s)))
            (Bool.and (Bool.or (Nat.beq k l) (Nat.beq k (:next-id w))) (scope-open-at w root-scope-id))))
(a/defn t-link-demand [w :- World, l :- Nat, k :- Nat] Outcome
  (match (source-find w l)
    none (refuse w)
    (some s) (if (demand-ok w s l k)
                 (if (Nat.beq k l) (accept (source-upd w l (link-set-rtask l)))
                     (accept (link-demand-raw w l)))
                 (refuse w))))

;; ---- link-realize (`[:link-realize L tag v N]`, after the realizer's T12 item): L (an unrealized
;; open pull link whose realizer is no longer live) is realized: tag 1 (res-ok) creates the next
;; pull link N = next-id and realizes L with [v N]; tag 0 the end (N = 0); tag 2 (res-err) the
;; memoized error v (N = 0). A ::forked is memoized with tag 2 like any error, except the engine's
;; bounded retry (B3): once per link and world, the ::forked that world injected into the
;; realizer's own run omits the realization (no item), and the next demand restarts the link.
;; This model accepts an omission after any T12 error and any number of them; the bound is
;; test-witnessed, not modelled (the release checklist's proof boundary). The end of `nil` (Q7) is
;; a create-link (or create-link-top) followed by `[:link-realize L 0 nil 0]`, with no realizer and
;; no T12.
(a/defn link-next-raw [w :- World, l :- Nat, v :- Nat] World
  (realize-link (bump (source-ins w (new-link (:next-id w) root-scope-id 0))) l v false (:next-id w)))
(a/defn link-realize-raw [w :- World, l :- Nat, tag :- Nat, v :- Nat, n :- Nat] Outcome
  (if (Nat.beq tag res-ok)
      (if (Nat.beq n (:next-id w)) (accept (link-next-raw w l v)) (refuse w))
      (if (Nat.beq n 0)
          (if (Nat.beq tag res-none) (accept (realize-link w l 0 false 0))
              (if (Nat.beq tag res-err) (accept (realize-link w l v true 0)) (refuse w)))
          (refuse w))))
;; A reserved vector step produces one element or the end, never a user error.
(a/defn link-can-realize [w :- World, s :- SourceRow, tag :- Nat] Bool
  (Bool.and (link-idle w s) (Bool.or (Bool.not (link-reserved s)) (Nat.blt tag res-err))))
(a/defn t-link-realize [w :- World, l :- Nat, tag :- Nat, v :- Nat, n :- Nat] Outcome
  (match (source-find w l)
    none (refuse w)
    (some s) (if (link-can-realize w s tag) (link-realize-raw w l tag v n) (refuse w))))

;; ---- append (`[:append S v T]`): on an open stream whose tail is unrealized: the new tail T =
;; next-id (a push link), S.tail := T (version + 1), the old tail realized with [v T]; refused on a
;; closed stream
(a/defn append-raw [w :- World, x :- Nat, v :- Nat, old :- Nat] World
  (realize-link (bump (source-ins (source-upd w x (stream-set-tail (:next-id w))) (new-link (:next-id w) root-scope-id x)))
                old v false (:next-id w)))
(a/defn t-append [w :- World, x :- Nat, v :- Nat, t :- Nat] Outcome
  (match (source-find w x)
    none (refuse w)
    (some s) (if (Bool.and (open-kind sk-stream s) (Bool.and (Nat.beq t (:next-id w)) (link-pending w (:tail s))))
                 (accept (append-raw w x v (:tail s))) (refuse w))))

;; ---- close (`[:close S tag v]`, tag 0 end / 2 error): on an open stream: its tail is realized
;; (the end, or the error v), then S closes (T16's close-source: the tail is no longer pending)
(a/defn close-tag-ok [tag :- Nat] Bool (Bool.or (Nat.beq tag res-none) (Nat.beq tag res-err)))
(a/defn close-raw [w :- World, x :- Nat, t :- Nat, tag :- Nat, v :- Nat] World
  (close-source (end-link w t (Nat.beq tag res-err) v) x))
(a/defn t-close [w :- World, x :- Nat, tag :- Nat, v :- Nat] Outcome
  (match (source-find w x)
    none (refuse w)
    (some s) (if (Bool.and (open-kind sk-stream s) (close-tag-ok tag))
                 (accept (close-raw w x (:tail s) tag v)) (refuse w))))

;; Z#54 (§4.3, operation by kind): a mailbox or semaphore is only taken (`take`, a wait edge):
;; `await` with such a member (one, all or any; the engine logs `await` on a mailbox as `take`)
;; and the host read (T22) of one fail with no commit (refused here), so no dep edge ever has a
;; mailbox or semaphore debtor. `track` on another kind than signal/cell is T7's refusal. C0: a
;; stream is not awaitable either (readers hold positions, its links): await/T22 on one refused.
(a/defn source-consuming [s :- SourceRow] Bool
  (Bool.or (Nat.beq (:kind s) sk-mailbox) (Bool.or (Nat.beq (:kind s) sk-semaphore) (Nat.beq (:kind s) sk-stream))))
(a/defn deb-consuming [w :- World, d :- Nat] Bool (opt-test source-consuming (source-find w d)))
;; Private resources are awaited through T17, which creates their owning activation.
(a/defn public-await-kind-refused [w :- World, d :- Nat] Bool
  (Bool.or (deb-consuming w d) (resource-has w d)))
(a/defn await-kind-refused [w :- World, ds :- (List Nat)] Bool (tbl-any (public-await-kind-refused w) ds))
;; C1 (Q5, spindel #269): a released world takes no new root, also from a held slice (a cleanup
;; slice's own host operations, Z#40): observe, pin and host waits are refused (the engine throws
;; released-ex / delivers it to a value-async callback; no item). Write, deliver, post, release and
;; close stay as Z#40. (`host-item-refused` refuses the host's items only while no slice is held.)
(a/defn host-await-refused [w :- World, d :- Nat] Bool
  (Bool.or (world-released w) (public-await-kind-refused w d)))
;; B8: ordinary waits and resource arms are refused throughout lexical cleanup.
(a/defn arm-refused [w :- World, st :- Nat] Bool (in-cleanup w st))
(a/defn await-refused [w :- World, st :- Nat, ds :- (List Nat), mode :- Nat] Bool
  (Bool.or (in-cleanup w st) (await-kind-refused w ds)))
(a/defn take-refused [w :- World, st :- Nat, x :- Nat] Bool (in-cleanup w st))
;; C0 (engine session, 2026-11-16): T8 observe on a stream is refused as await/T22 (the engine
;; delivers an error to the callback, creates no edge and logs no item)
(a/defn t8-observe [w :- World, d :- Nat, cb :- Nat, fresh :- Nat] Outcome
  (if (source-kind-at w sk-stream d) (refuse w) (t8-observe-any-kind w d cb fresh)))

;; C0 (engine session, feat/v2-world-completion): a link owned by the root scope is created only
;; while the root scope is open (create-link, create-link-top, append, a stream's first tail), and no
;; link is realized once it is closed (link-realize, every tag: the engine's link-done! realizes
;; nothing and logs no item); once it is closed (T21) the item is refused, as the engine (append logs
;; accepted false; the others are refused for a cancelled run or a released host). `b` says whether
;; the item is gated.
(a/defn root-open-if [b :- Bool, w :- World] Bool (Bool.or (Bool.not b) (scope-open-at w root-scope-id)))
(a/defn require-root-open [w :- World, b :- Bool, o :- Outcome] Outcome (if (root-open-if b w) o (refuse w)))

;; ===========================================================================
;; Part G. The step: raw transition (every item), then Rule R
;; ===========================================================================

;; ---- C1c stage B (spindel.owned): the owned-fork items 45-47. `own` is own-child!'s count in the parent at
;; the `(fork)` effect (engine `[:fork r c]`; s the forking run's `cur-scope`, m the child cell): counted only when
;; the world is not released and s is open, nonlocal and not the root (question 18a), a fork marker with the parent's fresh
;; id. `owned-done` (`[:owned-done s c]`): the marker c of s goes, then Z#18 at s. `drain` (`[:normalize]`): the
;; inherited markers ids (W-NORMALIZE) go, then Z#18 at each owner. Each is refused when it has nothing to do (no
;; count; no such marker; none of ids present). Internal: accepted after release; Rule R follows (`then-rule-r`).
(a/defn own-ok [w :- World, s :- Nat] Bool
  (Bool.and (Bool.not (:released w))
    (Bool.and (Bool.not (Nat.beq s root-scope-id))
      (Bool.and (scope-open-at w s) (Bool.not (scope-local w s))))))
(a/defn t-own [w :- World, s :- Nat, m :- Nat] Outcome
  (if (own-ok w s) (accept (bump (fork-ins w (ForkRow.mk (:next-id w) m s)))) (refuse w)))
(a/defn marker-of [s :- Nat, c :- Nat, f :- ForkRow] Bool (Bool.and (Nat.beq (:id f) c) (Nat.beq (:owner f) s)))
(a/defn t-owned-done [w :- World, s :- Nat, c :- Nat] Outcome
  (if (tbl-any (marker-of s c) (:forks w)) (accept (remove-empty-at (fork-del w c) s)) (refuse w)))
(a/defn fork-in [ids :- (List Nat), f :- ForkRow] Bool (reach-mem (:id f) ids))
(a/defn owners-in [ids :- (List Nat), fs :- (List ForkRow)] (List Nat)
  (match fs nil (List.nil Nat)
         (cons h t) (if (reach-mem (:id h) ids) (List.cons Nat (:owner h) (owners-in ids t)) (owners-in ids t))))
(a/defn t-drain [w :- World, ids :- (List Nat)] Outcome
  (if (tbl-any (fork-in ids) (:forks w))
      (accept (nat-fold remove-empty-at (nat-fold fork-del w ids) (owners-in ids (:forks w))))
      (refuse w)))

;; ---- Z#77 T28 `[:retire-local]` (internal; the first item of a world derived from one with fork-local runs:
;; layer 2 applies it at the world's first entry, layer2/sys.clj `sys-retire`). Every run of a fork-local task is retired
;; and nothing runs for it. Per run R (in `local-order`, deepest run scope first, so a subtree is empty when its
;; run retires): R's activations go with their wait/savepoint members (`cancel-acts`, as T14); R's resources are
;; deleted without a fire and without an acknowledgement item (`ack-raw`, guarded as T15); R loses its finalizers
;; and its slice (`run-drop-fins`: no cleanup entry, no cleanup slice). Then an R that is not done completes as by
;; T12 (`complete-raw`; the second test is always true here, retire-one being applied to such runs only): its task gets err v (v = ::forked with :spindel/fork-local) unless it already has a
;; result (a cleanup slice parked in a finally keeps it), the creditors are filled with it, T13 retires R (K.run :=
;; none, the run scope's subtree closed with its owned sources, Z#18, the run row goes, the subtree's scopes go
;; when empty), then T10. A done R (unwinding, or awaiting T13) is retired by T13 (`t13-retire`). The engine's
;; one commit (all runs silenced, then the tasks finished, then T13 on each) ends in the same world. Refused when
;; the world has no run of a fork-local task.
(a/defn run-of-local [w :- World, r :- RunRow] Bool (task-local-id w (:of r)))
(a/defn run-depth [w :- World, r :- RunRow] Nat (List.length (scope-ancestors w (:scope r))))
(a/defn ins-by-depth [w :- World, r :- RunRow, xs :- (List RunRow)] (List RunRow)
  (match xs nil (List.cons RunRow r (List.nil RunRow))
         (cons h t) (if (Nat.ble (run-depth w h) (run-depth w r)) (List.cons RunRow r xs)
                        (List.cons RunRow h (ins-by-depth w r t)))))
(a/defn sort-depth [w :- World, xs :- (List RunRow)] (List RunRow)
  (match xs nil (List.nil RunRow) (cons h t) (ins-by-depth w h (sort-depth w t))))
(a/defn local-order [w :- World] (List Nat) (tbl-ids run-id (sort-depth w (tbl-filter (run-of-local w) (:runs w)))))
(a/defn ack-if [rid :- Nat, w :- World, z :- Nat] World
  (if (tbl-all (no-debtor z) (:edges w)) (ack-raw w z rid) w))
(a/defn run-drop-fins [r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) (:act r) (:mode r) false
             (:effect-index r) (List.nil Finalizer) (:resources r)))
(a/defn retire-pre [w :- World, r :- RunRow] World
  (run-upd (nat-fold (ack-if (:id r)) (cancel-acts w (:id r)) (:resources r)) (:id r) run-drop-fins))
;; the result the retired run's task ends with: its own when it has one, else err v (never none)
(a/defn task-final-res [w :- World, k :- Nat, res :- RunResult] RunResult
  (match (task-find w k)
    none res
    (some t) (if (Nat.beq (:tag (:result t)) res-none) res (:result t))))
(a/defn retire-one [v :- Nat, w :- World, rid :- Nat] World
  (match (run-find w rid)
    none w
    (some r) (match (run-find (retire-pre w r) rid)
               none (retire-pre w r)
               (some r1) (if (Bool.and (run-alive r1) (run-of-local (retire-pre w r) r1))
                             (complete-raw (retire-pre w r) r1 (task-final-res (retire-pre w r) (:of r1) (RunResult.mk res-err v)) false)
                             (t13-retire (retire-pre w r) rid)))))
;; §4.3: the routers whose worker is fork-local (their registering scope is a retired run's) raise their
;; obligation once the runs are retired (the engine's T16 backstop as the scopes close): :cancelled, phase :live;
;; owed while the world is unborn (`oblig-raise`)
(a/defn local-worker [w :- World, x :- RouterRow] Bool
  (Bool.and (Nat.beq (:state x) rs-running) (task-local-id w (:worker x))))
(a/defn oblig-local [w :- World, x :- Nat] World
  (match (router-find w x) none w (some rx) (if (local-worker w rx) (oblig-raise w rx rs-cancelled cancelled-code) w)))
(a/defn oblig-locals [w :- World] World (nat-fold oblig-local w (tbl-ids router-id (:routers w))))
(a/defn t28-retire-local [w :- World, v :- Nat] Outcome
  (if (tbl-any (run-of-local w) (:runs w))
      (accept (oblig-locals (nat-fold (retire-one v) w (local-order w))))
      (refuse w)))
;; S4: the fire of an unborn instance's pending activation (its armed savepoint) is the activation: the world is
;; born (`unborn` cleared) and the owed obligations run first, :cancelled in phase :live, in ascending router ID
;; (`act-owed`, the engine's `run-owed!`; their supply on the fire's entry); refused as T18, with the world unchanged
(a/defn act-due [w :- World, z :- Nat] Bool
  (Bool.and (:unborn w)
            (Bool.and (Bool.not (Nat.beq z 0))
                      (Bool.and (Nat.beq z (:pending-act w))
                                (match (resource-find w z) none false (some zr) (Nat.beq (:phase zr) rp-armed))))))
(a/defn act-owed [w :- World] World (nat-fold oblig-running (set-owed (set-unborn w false) (List.nil Nat)) (:owed w)))
(a/defn t-resource-fire [w :- World, z :- Nat, tag :- Nat, v :- Nat] Outcome
  (if (act-due w z)
      (if (:accepted (t18-resource-fire (act-owed w) z tag v)) (t18-resource-fire (act-owed w) z tag v) (refuse w))
      (t18-resource-fire w z tag v)))

;; fork = snapshot: the host's handle items name own rows; a handle on a row inherited at the cut (id < base) is
;; refused (the runtime never emits one: an inherited row's count is frozen and projected as 0)
(a/defn t-handle-drop [w :- World, x :- Nat] Outcome (if (inherited w x) (refuse w) (t19-handle-drop w x)))
(a/defn t-handle-new-own [w :- World, x :- Nat] Outcome (if (inherited w x) (refuse w) (t-handle-new w x)))

;; ===========================================================================
;; §4.3 routers (PR 10(b)): pub, sub, serve, the staged outcome, the alias evidence
;; ===========================================================================

;; a router's stream (its control stream, a topic's): the stream next-id, owned by no scope and without a
;; handle (R retains it), with its first tail (next-id + 1, root scope, handle 1)
(a/defn router-stream-rows [w :- World] World (source-upd (stream-rows w 0 0) (:next-id w) source-no-handles))
;; an unrealized push link of the root scope without a handle: R's T, a sealed sub's link
(a/defn terminal-link [w :- World] World
  (source-upd (bump (source-ins w (new-link (:next-id w) root-scope-id 0))) (:next-id w) source-no-handles))
;; pub's creation: R = x = next-id (no row of the id space), its control stream x+1 with tail x+2, T = x+3,
;; the worker task x+4 (no handle) with run x+5 and run scope x+6 (T4's rows, owned by `owner`); the obligation
;; registered in `scope` (0 for a computation's); one `Router` allowance
(a/defn router-new-row [x :- Nat, scope :- Nat] RouterRow
  (RouterRow.mk x rs-running (+ x 1) (List.nil Nat) (List.nil Nat) (+ x 3) (+ x 4) scope 0 0 1))
;; R's row goes in first: its streams are held (I1) from their insertion
(a/defn router-rows [w :- World, owner :- Nat, scope :- Nat, loc :- Bool] World
  (task-upd (spawn-rows (terminal-link (router-stream-rows (router-ins (bump w) (router-new-row (:next-id w) scope))))
                        owner (List.nil Nat) loc)
            (+ (:next-id w) 4) task-no-handles))
;; in a run: owned per §5.2 (a computation run's worker is in its basis, never adopted; T11 cancels it);
;; effect tick
(a/defn router-scope [w :- World, r :- RunRow] Nat (if (in-comp w r) 0 (cur-scope w r)))
(a/defn t-router-create [w :- World, st :- Nat, x :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (if (Nat.beq x (:next-id w))
                 (accept (run-upd (record-basis (router-rows w (spawn-owner w r) (router-scope w r) (spawn-loc w (spawn-owner w r) false))
                                                r (+ x 4))
                                  (:id r) run-tick))
                 (refuse w))))
(a/defn t-router-create-top [w :- World, scope :- Nat, x :- Nat] Outcome
  (if (Bool.and (Nat.beq x (:next-id w)) (scope-open-at w scope))
      (accept (router-rows w scope scope (spawn-loc w scope false)))
      (refuse w)))
;; behind a seal: R = x terminal, failed v, its T = x+1 settled with v; no worker, no obligation (R's row
;; first, as in router-rows)
(a/defn t-router-sealed [w :- World, x :- Nat, v :- Nat] Outcome
  (if (Nat.beq x (:next-id w))
      (accept (end-link (terminal-link (router-ins (bump w) (RouterRow.mk x rs-failed 0 (List.nil Nat) (List.nil Nat) (+ x 1) 0 0 0 0 1)))
                        (+ x 1) true v))
      (refuse w)))
;; sub: the reply d = next-id, a deferred of the root scope (the caller's handle)
(a/defn reply-rows [w :- World] World (bump (source-ins w (new-source (:next-id w) root-scope-id sk-deferred 0))))
(a/defn router-enqueue-row [d :- Nat, x :- RouterRow] RouterRow
  (RouterRow.mk (:id x) (:state x) (:ctl x) (:streams x) (nat-app (:pending x) (List.cons Nat d (List.nil Nat))) (:t x)
                (:worker x) (:scope x) (:staged x) (:staged-val x) (:handles x)))
;; running: [topic d] = e is appended to the control stream (its new tail next-id), d joins the pending FIFO
(a/defn sub-enqueue [w :- World, x :- RouterRow, d :- Nat, e :- Nat] Outcome
  (match (source-find w (:ctl x))
    none (refuse w)
    (some c) (if (Bool.and (open-kind sk-stream c) (link-pending w (:tail c)))
                 (accept (router-upd (append-raw (reply-rows w) (:ctl x) e (:tail c)) (:id x) (router-enqueue-row d)))
                 (refuse w))))
;; behind a seal: a fresh link L = next-id settled with the error v, then d (next-id + 1) gets L's alias a
(a/defn sub-sealed [w :- World, v :- Nat, a :- Nat] World
  (alias-count (settle-reply (reply-rows (end-link (terminal-link w) (:next-id w) true v)) (+ (:next-id w) 1) a) (:next-id w)))
;; dec: 0 enqueue (v = the control element), 1 late (R terminal: d gets T's alias v), 2 sealed (v the error,
;; a the alias), 3 refused (behind T21, or R gone)
(a/defn router-sub-raw [w :- World, x :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat] Outcome
  (match (router-find w x)
    none (refuse w)
    (some rx) (if (Nat.beq dec 2)
                  (if (Nat.beq d (+ (:next-id w) 1)) (accept (sub-sealed w v a)) (refuse w))
                  (if (Nat.beq d (:next-id w))
                      (if (Nat.beq dec 0)
                          (if (Nat.beq (:state rx) rs-running) (sub-enqueue w rx d v) (refuse w))
                          (if (Nat.beq dec 1)
                              (if (Nat.beq (:state rx) rs-running) (refuse w)
                                  (accept (alias-count (settle-reply (reply-rows w) d v) (:t rx))))
                              (refuse w)))
                      (refuse w)))))
(a/defn tick-if [o :- Outcome, rid :- Nat] Outcome
  (if (:accepted o) (accept (run-upd (:world o) rid run-tick)) o))
;; in a body (st /= 0): an effect (tick)
(a/defn t-router-sub [w :- World, st :- Nat, x :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat] Outcome
  (if (Nat.beq st 0) (router-sub-raw w x d dec v a)
      (match (tok-run w st) none (refuse w) (some r) (tick-if (router-sub-raw w x d dec v a) (:id r)))))
;; serve: d is the head of the pending FIFO; s its topic's stream, fresh (next-id: made now, joins
;; `streams`) or one of `streams`; d gets the position v
(a/defn pending-head [x :- RouterRow] Nat (match (:pending x) nil 0 (cons h t) h))
(a/defn router-served-row [s :- Nat, fresh :- Bool, x :- RouterRow] RouterRow
  (RouterRow.mk (:id x) (:state x) (:ctl x)
                (if fresh (nat-app (:streams x) (List.cons Nat s (List.nil Nat))) (:streams x))
                (nat-tail (:pending x)) (:t x) (:worker x) (:scope x) (:staged x) (:staged-val x) (:handles x)))
(a/defn t-router-serve [w :- World, x :- Nat, d :- Nat, s :- Nat, v :- Nat] Outcome
  (match (router-find w x)
    none (refuse w)
    (some rx) (if (Bool.and (Nat.beq (:state rx) rs-running) (Bool.and (Nat.beq d (pending-head rx)) (Nat.blt 0 d)))
                  (if (Nat.beq s (:next-id w))
                      (accept (settle-reply (router-stream-rows (router-upd w x (router-served-row s true))) d v))
                      (if (reach-mem s (:streams rx))
                          (accept (router-upd (settle-reply w d v) x (router-served-row s false)))
                          (refuse w)))
                  (refuse w))))
;; the worker's tagged catch: [:ended] (tag rs-ended, v 0) or [:failed v], read by its T12
(a/defn router-stage-row [tag :- Nat, v :- Nat, x :- RouterRow] RouterRow
  (RouterRow.mk (:id x) (:state x) (:ctl x) (:streams x) (:pending x) (:t x) (:worker x) (:scope x) tag v (:handles x)))
(a/defn t-router-stage [w :- World, x :- Nat, tag :- Nat, v :- Nat] Outcome
  (match (router-find w x)
    none (refuse w)
    (some rx) (if (Bool.and (Nat.beq (:state rx) rs-running) (Bool.or (Nat.beq tag rs-ended) (Nat.beq tag rs-failed)))
                  (accept (router-upd w x (router-stage-row tag v)))
                  (refuse w))))
;; evidence (internal): the identities of the aliases router x's obligation delivers, FIFO order. Refused once
;; released: after T21 no obligation is live (its sweep ran the last ones), so there is nothing to deliver
(a/defn ev-other [x :- Nat, e :- RouterEv] Bool (Bool.not (Nat.beq (:id e) x)))
(a/defn t-router-ev [w :- World, x :- Nat, as :- (List Nat)] Outcome
  (if (:released w) (refuse w)
      (accept (set-ev w (List.cons RouterEv (RouterEv.mk x as) (tbl-filter (ev-other x) (:ev w)))))))

(a/defn transition [w :- World, it :- Item] Outcome
  (match it
    (create-source st kind v fresh) (if (create-in-scope-refused w st) (refuse w) (require-root-open w (Nat.beq kind sk-stream) (t1-create-source w st kind v fresh)))
    (create-source-top scope kind v fresh) (if (world-released w) (refuse w) (require-root-open w (Nat.beq kind sk-stream) (t1-create-source-top w scope kind v fresh)))
    (write x v) (t2-write w x v)
    (track st x k fresh) (if (in-cleanup w st) (refuse w) (t7-track w st x k fresh))
    (observe d cb fresh) (if (world-released w) (refuse w) (t8-observe w d cb fresh))
    (unobserve e) (t8-unobserve w e)
    (fire e tag val) (t9-fire w e tag val)
    (resource-ack z) (t15-resource-ack w z)
    (arm st kind k fresh) (if (arm-refused w st) (refuse w) (t17-arm w st kind k fresh))
    (resource-fire z tag val) (t-resource-fire w z tag val)
    (handle-drop x) (t-handle-drop w x)
    (pin x) (if (world-released w) (refuse w) (t20-pin w x))
    (unpin x) (t20-unpin w x)
    (create-comp st c i b) (if (create-refused w st) (refuse w) (t3-create w st c i b))
    (create-comp-top sc c i b) (if (world-released w) (refuse w) (t3-create-top w sc c i b))
    (spawn st b fresh ins loc) (if (create-in-scope-refused w st) (refuse w) (if (spawn-local-refused w st loc) (refuse w) (t4-spawn w st b fresh ins loc)))
    (spawn-top sc b fresh ins loc) (if (world-released w) (refuse w) (t4-spawn-top w sc b fresh ins loc))
    (start c fresh) (t5-start w c fresh)
    (await st ds m k fresh mine) (if (await-refused w st ds m) (refuse w) (t6-await w st ds m k fresh mine))
    (dispatch-comp c fresh) (t11-dispatch w c fresh)
    (complete st tag val chg) (if (complete-refused w st tag) (refuse w) (t12-complete w st tag val chg))
    (schedule r) (t-schedule w r)
    (host-await d fresh) (if (host-await-refused w d) (refuse w) (t22-host-await w d fresh))
    (host-unawait e) (t22-host-unawait w e)
    (handle-new x) (if (world-released w) (refuse w) (t-handle-new-own w x))
    (deliver x v) (t-deliver w x v)
    (post x v) (t-post w x v)
    (take st x k fresh) (if (take-refused w st x) (refuse w) (t-take w st x k fresh))
    (release x) (t-release w x)
    (finalize r) (t-finalize w r)
    (cancel r) (t14-host-cancel w r)
    (release-world) (t21-release-world w)
    (open-scope st s) (t-open-scope w st s)
    (close-scope s) (t-close-scope w s)
    (detach k s) (if (detach-local-refused w k s) (refuse w) (t-detach w k s))
    (finally-enter st) (t-finally-enter w st)
    (finally-exit st) (t-finally-exit w st)
    (slice-exit r) (t-slice-exit w r)
    (create-link st l) (if (create-refused w st) (refuse w) (require-root-open w true (t-create-link w st l)))
    (create-link-top sc l) (if (world-released w) (refuse w) (require-root-open w true (t-create-link-top w sc l)))
    (link-demand l k) (if (world-released w) (refuse w) (t-link-demand w l k))
    (link-realize l tag v n) (if (world-released w) (refuse w) (require-root-open w true (t-link-realize w l tag v n)))
    (append x v t) (if (world-released w) (refuse w) (require-root-open w true (t-append w x v t)))
    (close x tag v) (t-close w x tag v)
    (finally-leave st) (t-finally-leave w st)
    (own s m) (t-own w s m)
    (owned-done s c) (t-owned-done w s c)
    (drain ids) (t-drain w ids)
    (retire-local v) (t28-retire-local w v)
    (reject st x) (t-reject w st x)
    (rerun c) (t27-rerun w c)
    (inherit z) (t-inherit w z)
    (router-create st x) (if (create-in-scope-refused w st) (refuse w) (require-root-open w true (t-router-create w st x)))
    (router-create-top sc x) (if (world-released w) (refuse w) (require-root-open w true (t-router-create-top w sc x)))
    (router-sealed sc x v) (if (world-released w) (refuse w) (require-root-open w true (t-router-sealed w x v)))
    (router-sub st x d dec v a) (if (world-released w) (refuse w) (require-root-open w true (t-router-sub w st x d dec v a)))
    (router-serve x d s v) (if (world-released w) (refuse w) (require-root-open w true (t-router-serve w x d s v)))
    (router-stage x tag v) (t-router-stage w x tag v)
    (router-ev x as) (t-router-ev w x as)))

;; Z#56 (T21): a released world refuses the HOST's admissions (top-level creations, writes, observe,
;; pins, handles, host waits, source operations, cancel, close, detach), except while a run holds the
;; slice (Z#44: such items are that run's effects; a cleanup slice may still deliver, post, release,
;; write and close, Z#40). The scheduling choices, the cleanup slice items and resource completions
;; (fire, then ack: L2 joins) are no admissions.
(a/defn host-item [it :- Item] Bool
  (match it
    (create-source st kind v fresh) false
    (create-source-top scope kind v fresh) true
    (write x v) true
    (track st x k fresh) false
    (observe d cb fresh) true
    (unobserve e) true
    (fire e tag val) false
    (resource-ack z) false
    (arm st kind k fresh) false
    (resource-fire z tag val) false
    (handle-drop x) true
    (pin x) true
    (unpin x) true
    (create-comp st c i b) false
    (create-comp-top sc c i b) true
    (spawn st b fresh ins loc) false
    (spawn-top sc b fresh ins loc) true
    (start c fresh) false
    (await st ds m k fresh mine) false
    (dispatch-comp c fresh) false
    (complete st tag val chg) false
    (schedule r) false
    (host-await d fresh) true
    (host-unawait e) true
    (handle-new x) true
    (deliver x v) true
    (post x v) true
    (take st x k fresh) false
    (release x) true
    (finalize r) false
    (cancel r) true
    (release-world) false
    (open-scope st s) false
    (close-scope s) true
    (detach k s) true
    (finally-enter st) false
    (finally-exit st) false
    (slice-exit r) false
    (create-link st l) false
    (create-link-top sc l) true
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
    (router-create-top sc x) true
    (router-sealed sc x v) true
    (router-sub st x d dec v a) true
    (router-serve x d s v) false
    (router-stage x tag v) false
    (router-ev x as) false))
(a/defn slice-held [w :- World] Bool (tbl-any run-slice (:runs w)))
(a/defn host-item-refused [w :- World, it :- Item] Bool
  (Bool.and (:released w) (Bool.and (host-item it) (Bool.not (slice-held w)))))
(a/defn host-guarded-transition [w :- World, it :- Item] Outcome (if (host-item-refused w it) (refuse w) (transition w it)))

;; after an accepted transition, the `any` losers are cancelled
(a/defn then-cancel-losers [w :- World, o :- Outcome] Outcome (if (:accepted o) (accept (cancel-losers w (:world o))) o))
(a/defn raw [w :- World, it :- Item] Outcome (then-cancel-losers w (host-guarded-transition w it)))

;; the item's validity token (§2): step's item-token-ok (with the Z#6 acknowledgement token)
(a/defn raw-token-ok [w :- World, it :- Item] Bool (item-token-ok w it))

;; an accepted raw outcome is followed by Rule R; a refusal is the input world
(a/defn then-rule-r [o :- Outcome] Outcome (if (:accepted o) (accept (rule-r (:world o))) o))
(a/defn world-step [w :- World, it :- Item] Outcome (then-rule-r (raw w it)))

;; The sealed observation belongs to the head region. Updating it cannot
;; allocate an activation, add a reactive edge, or transfer physical control.
(a/defn set-head-boundary [b :- LexicalBoundary, fs :- (List Finalizer)] (List Finalizer)
  (match fs nil (List.nil Finalizer)
    (cons h t) (List.cons Finalizer (Finalizer.mk b (:at h) (:refs h) (:generation h)) t)))

(a/defn run-boundary [b :- LexicalBoundary, held :- Bool, index :- Nat, r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) (:act r) (:mode r)
             held index (set-head-boundary b (:finalizers r)) (:resources r)))

(a/defn register-lexical-region [w :- World, stamp :- Nat, region :- Nat] Outcome
  (match (tok-run w stamp)
    none (refuse w)
    (some r) (if (region-open-ok r)
               (accept (run-upd w (:id r)
                                (run-fin-push (Finalizer.mk LexicalBoundary.inactive (:effect-index r)
                                                           (List.nil Nat) region))))
               (refuse w))))

(a/defn registered-head [fs :- (List Finalizer), region :- Nat] Bool
  (match fs nil false
    (cons f rest) (Bool.and (fin-region f) (Nat.beq (:generation f) region))))

(a/defn t23-enter [w :- World, stamp :- Nat, body :- FinalizerBody] Outcome
  (match (tok-run w stamp)
    none (refuse w)
    (some r)
    (if (Bool.not (registered-head (:finalizers r) (:region body))) (refuse w)
      (accept (run-upd w (:id r)
                       (run-boundary (LexicalBoundary.executing body)
                                     true (:effect-index r)))))))

(a/defn wait-admissible [owned :- Bool, world-id :- Nat, r :- RunRow, b :- FinalizerBody, q :- CleanupWait] Bool
  (Bool.and owned
              (Bool.and (Nat.beq world-id (:origin (:token q)))
                (Bool.and (Nat.beq (:id r) (:run (:token q)))
                  (Bool.and (Nat.beq (:region b) (:region (:token q)))
                            (Nat.beq (:effect-index r) (:sequence (:token q))))))))

(a/defn t24-await [w :- World, stamp :- Nat, world-id :- Nat, owned :- Bool, q :- CleanupWait] Outcome
  (match (tok-run w stamp)
    none (refuse w)
    (some r)
    (match (:finalizers r)
      nil (refuse w)
      (cons h tail)
      (match (:boundary h)
        (inactive) (refuse w)
        (waiting b prior) (refuse w)
        (executing b)
        (if (wait-admissible owned world-id r b q)
          (accept (run-upd w (:id r)
                          (run-boundary (wait-boundary (:boundary h) q)
                                        false (+ (:effect-index r) 1))))
          (refuse w))))))

(a/defn dispatch-cleanup [w :- World, r :- RunRow, d :- CleanupDispatch] Outcome
  (if (Bool.or (slice-held w) (Bool.not (opt-some (:resume d)))) (refuse w)
    (accept (run-upd w (:id r)
                     (run-boundary (:boundary d)
                                   true (:effect-index r))))))

(a/defn t25-complete [w :- World, world-id :- Nat, t :- CleanupToken, failed :- Bool] Outcome
  (match (run-find w (:run t))
    none (refuse w)
    (some r)
    (match (:finalizers r)
      nil (refuse w)
      (cons h tail) (dispatch-cleanup w r (complete-boundary (:boundary h) world-id t failed)))))

(a/defn t26-exit [w :- World, stamp :- Nat, region :- Nat] Outcome
  (match (tok-run w stamp)
    none (refuse w)
    (some r)
    (match (:finalizers r)
      nil (refuse w)
      (cons h tail)
      (match (:boundary h)
        (inactive) (refuse w)
        (waiting b q) (refuse w)
        (executing b)
        (if (Nat.beq region (:region b))
          (accept (run-upd w (:id r) run-fin-pop)) (refuse w))))))

(a/structure LexicalExit [] (step Outcome) (control (Option ExitControl)))
(a/defn t26-finish [w :- World, stamp :- Nat, region :- Nat,
                     failed :- Bool, value :- Nat, requested :- Bool] LexicalExit
  (let [step (t26-exit w stamp region)
        refused (LexicalExit.mk step (Option.none ExitControl))]
    (if (:accepted step)
      (match (tok-run w stamp)
        none refused
        (some r) (match (:finalizers r)
          nil refused
          (cons f fs) (match (:boundary f)
            (inactive) refused
            (waiting b q) refused
            (executing b)
            (let [post (:world step)
                  report (if (Bool.and requested (Bool.and (run-unwinding r) failed))
                           (accept (set-close-failures post
                             (report-failure (CloseFailure.mk (:id r) region (:effect-index r) value)
                                             (:close-failures post))))
                           step)]
              (LexicalExit.mk report (Option.some ExitControl
                (select-exit b (:prior b) failed value (run-unwinding r))))))))
      refused)))
