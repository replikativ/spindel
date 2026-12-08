(ns ^:ansatz/lean spindel.rule
  "Rule R normalization and the cancel family (spec v1.5.1 §3.3, T13 with Z#18, T14, T15 with
  Z#6, T16, T10 one level), and the model's step `world-step w item = Rule R ∘ raw`,
  kernel-checked (Init only).

  Edits (Parts A-D): `drop-edges w p` keeps the edges with p and resyncs every computation's
  pending (exact pending without per-edge bookkeeping; `well-formed-drop-edges`). T14's local part
  `cancel-run-local w r rep`: act := done, mode := unwinding; R's activations are removed with
  every edge they are the creditor of (wait and savepoint members, wait edges on resources too,
  Z#6; dep members stay with C) by `drop-act`; armed resources -> cancelling; cleanup[R]
  (re)created; unless `rep` (cancel(R, replace), Y#2) the debtor side: wait creditors of R.of get
  err ::cancelled through T9 (`fire-edge`), a task without result completes with err ::cancelled,
  and for a computation's current run every armed dep edge on it is an invalidation (epoch step).
  T13 `retire-run` (Z#18): (1) C.run := none when R is C.run, (2) T16 local part on R.scope's
  subtree (every scope closed, every source owned there closed and finalized by T10), (3) run
  row and cleanup[R] removed, (4) the subtree's scopes removed when it is empty.

  Cascade (Part E): a worklist of `Job`s (jcancel r rep | jretire r | jclose s) with list fuel
  (`cascade-fuel`: initial jobs x (1 + #runs) + #runs x (2 + 2 #runs) + 1; acting jobs are guarded:
  a cancel acts on a non-done run, a retire on a retirable one). A cancel queues the cancels of
  the work owned by R.scope's subtree and then T13 on R; T13 and T16 queue the cancels of the
  subtree's remaining work. `cascade-done` says the worklist emptied: proved for every world with
  acts-alive (P4, spindel.progress.casc `cascade-done-ok`); the tests also check it.

  Transitions (Part F): `t14-cancel w r rep`, `t16-close-scope w s`, `t13-retire w r` (T13),
  `t15-resource-ack w z` (T15 with the Z#6 token `ack-tok-ok`: resource row and no edge with debtor z).
  engine.clj's `transition` routes the resource-ack item to `t15-resource-ack`.

  The model's step `world-step` (raw part + Rule R) and its theorems live in
  spindel.engine, after the transitions that create runs.

  Rule R (Part G): `normalize w` = `normalize-loop (normalize-fuel w') w'` with w' = `detach w`; a round
  (`normalize-round`) recomputes live, cancels (T14, cascading) every non-done run outside live,
  demotes every non-idle computation outside live (the live list of the round's start), and
  detaches orphans. `demote`: cancel C's non-done runs and the runs of the tasks in its basis,
  remove its dep edges (validity from them), then idle (I7 shape) if it has a result or handles > 0,
  a tombstone if it is the body entity of a cleanup entry (C1 Q6, §3.2: not idle, no validity,
  C.run still the stale cancelled run; model-only flag `tomb`, removed by the filter once T13 retires
  the run), else removed with every edge naming it. A tombstone is no stray (`comp-normalized`).
  `detach`: a source or task whose owner (/= 0) is no existing scope or computation gets owner
  0; a detached source is closed and finalized (T10). The loop stops when `normalized` holds;
  fuel = #non-done runs + #non-idle computations + 1 (`normalize-measure` + 1). `rule-r w` =
  `rule-r-filter (normalize w)`; `world-step w it` = accept (rule-r raw-world) when raw accepts,
  else the raw refusal.

  Theorems:
    well-formed-drop-edges, well-formed-cancel-run-local, well-formed-retire-run, well-formed-close-scope-local,
    well-formed-job-apply, well-formed-cascade (fuel induction), well-formed-t14-cancel/-refuse, well-formed-t16-close-scope/-refuse,
    well-formed-t15-resource-ack/-refuse/-l4, well-formed-demote, well-formed-detach, well-formed-normalize-round, well-formed-normalize-loop,
    well-formed-normalize                well-formed is preserved by every edit and by the loop
    normalized-runs              normalized w, r in runs, r not done -> in-live w r.id
    normalized-comps             normalized w, c in comps, c neither idle nor a tombstone -> in-live w c.id
    well-formed-filter-world             well-formed w, filter-safe-for K w -> well-formed (filter-world K w)
    well-formed-rule-r-filter, well-formed-rule-r, step-well-formed
                                 well-formed w, filter-safe (normalize raw-world) ->
                                 well-formed (:world (world-step w it))
    rule-r-filter-normalized     converged before/after -> the filter keeps `normalized`
    step-i3                      accepted, converged before/after the filter -> I3
    step-normalized, step-i4     ... and normalized (normalize raw-world) -> the step's world is
                                 normalized; every run that is not done is in its live set (I4)
    well-formed-raw, raw-refuse, raw-l4  the raw part (raw-l4: invalid token -> not accepted, Z#10)
    step-refuse, step-l4, step-accepted
                                 refusal -> (refuse w); invalid token -> (refuse w) (L4)
  Premises here (Bool flags, also checked by the tests after every step), each discharged later:
  `live-converged` before and after the filter (P1: fuel sufficiency of live, spindel.retain
  `live-converged-all`), `normalized` of the normalized world (P2: the loop terminates within its
  fuel, spindel.progress.casc `normalized-ok` / `rule-r-normalized-ok`), and `filter-safe` (a kept edge
  keeps its endpoints, a marked edge with a kept creditor is kept: P3, from I7 and the §3.2 edges,
  which well-formed does not carry; spindel.inv.copier `filter-safe-of-refs`, spindel.inv.base
  `step-rule-r-safe`).

  Readings (spec ambiguities, see the report):
    1. Work owned by S: the non-done runs of the tasks owned by a scope of S's subtree
       (descendants by parent links). Computations owned there are not cancelled (demand only).
    2. T14's children: the work owned by R.scope's whole subtree (explicit scopes R opened and
       the child run scopes included), not only R.scope's direct tasks.
    3. T16 closes every scope of the subtree, run scopes included.
    4. A cancelled task without result completes with err ::cancelled (`cancelled-code`, the
       reserved Nat 1) and is final (Z#39): its wait creditors and the dep edges on it fire
       (T9), then T10. Computation, current run: wait creditors also get err ::cancelled, dep creditors an
       epoch step (`invalidate`, never a delivery). Stale run: nothing.
    5. The head finalizer's cleanup slice is not represented: `slice` is unchanged by cancel; a
       cancelled run without finalizers, resources and slice retires at once.
    6. Subtree empty: all its scopes closed, and no task, fork marker or run scope in it.
       Closed sources and computations owned there do not hold it; sources are detached by
       normalization.
    7. Validity entry of a removed dep edge (Z#24): (debtor, seen), the version the edge last
       consumed; an edge that never consumed one gives (0, 0), and debtor 0 never exists, so
       the validity fails.
    8. Detach is state-based and runs before the loop and in every round; owners removed by
       the final filter (step 3) are detached by the next Rule R.
    9. T10 cascades (Z#25): `t10-finalize-debtor` = worklist `finalize-loop` with list fuel. Z#32:
       computations are never final (`comp-final` is false), so the cascade never adds a
       computation and T10 applies to tasks, deferreds and closed sources only.
   10. Only armed resources go to cancelling; fired ones wait for their acknowledgement (I9).
   11. Demotion and normalization cancel with an ordinary cancel (debtor side included).
       Demotion steps C.epoch when C.run is current (Z#42), so a run kept in cleanup is stale.
   15. cleanup[R] retains the run scope's current ancestors as storage (Z#38, Z#52: recomputed
       by every Rule R pass, `scope-ancestors` in retain's `cleanup-contrib`).
   12. T13 step 1 clears C.run or K.run (Z#25).
   13. Detach (Z#23) also gives a computation whose owner is removed owner := 0 (not cancelled).
   14. Rule R (Z#25): rounds of normalize + filter until a round leaves no orphan (`rule-r-loop`,
       list fuel 1 + #ids); `rule-r w = rule-r-round (rule-r-last-input w)` (`rule-r-eq`); the step
       theorems take their hypotheses about the last round (`rule-r-last-input`), and `rule-r-safe`
       is filter-safe for every round.
   16. Z#53: closing a source (T16/T13 `close-local`) or detaching it (Rule R step 3) first wakes
       its armed wait edges and its armed dep edges that are activation members (`wake-closed`,
       T9 with the closed source's `deb-result`: its value, or err ::closed = `closed-code` 2
       for a mailbox, semaphore or undelivered deferred), then T10 removes the remaining armed
       dep edges. Tracks (non-member dep edges) are not invalidated by a close."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]))

;; Reading map
;;
;;   Parts A-C  edits, row updates and queries the cancel family uses
;;   Part D     the local parts, without the cascade: cancel-run-local (T14), retire-run (T13),
;;              close-scope-local (T16)
;;   Part E     the cascade: run-cascade over a worklist of jobs (cascade-fuel, cascade-done)
;;   Part F     the transitions: t14-cancel, t16-close-scope, t13-retire, t15-resource-ack
;;   Part G     normalization: demote, detach, normalize-round; `normalize` loops until `normalized`
;;   Part I     the filter (rule-r-filter) removes what no live row reaches; it keeps well-formed
;;              when it is edge-safe (filter-safe-for). Rule R: rule-r-round = normalize, then the
;;              filter; `rule-r` repeats rounds until no row is orphaned (no-orphans).
;;              rule-r-last-input is the world the last round starts from.
;;   Part J     theorems: well-formed-rule-r, the normalized flag, I3 and I4 after Rule R
;;
;; `well-formed-<x>`: x keeps the base invariant `well-formed` (edits.clj).


;; ===========================================================================
;; Part A. Generic edits: an edge filter that keeps pending exact
;; ===========================================================================

(a/defn comp-resync [es :- (List EdgeRow), c :- CompRow] CompRow
  (comp-set-pending (marked-in (:id c) es) c))
(a/defn comps-resync [es :- (List EdgeRow), cs :- (List CompRow)] (List CompRow)
  (match cs nil (List.nil CompRow)
         (cons h t) (List.cons CompRow (comp-resync es h) (comps-resync es t))))

;; keep the edges with p; every computation's pending is the count of its marked in-edges
;; that remain (= the old count minus the removed marked ones, under pending-exact)
(a/defn drop-edges [w :- World, p :- (=> EdgeRow Bool)] World
  (set-comps (set-edges w (tbl-filter p (:edges w))) (comps-resync (tbl-filter p (:edges w)) (:comps w))))


;; ===========================================================================
;; Part B. Row updates (id-preserving; computations also keep pending)
;; ===========================================================================

;; the model's error code for ::cancelled (results are opaque Nats, A#1): the reserved Nat 1
;; (the engine interns ::cancelled to 1 in its log)
(a/defn cancelled-code [] Nat 1)
(a/defn res-cancelled [] RunResult (RunResult.mk res-err cancelled-code))

(a/defn run-cancel-row [r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) act-done mode-unwinding (:slice r)
             (:effect-index r) (:finalizers r) (:resources r)))

;; an armed resource is told to cancel; a fired one waits for its acknowledgement
(a/defn res-cancel-row [z :- ResRow] ResRow
  (if (Nat.beq (:phase z) rp-armed) (ResRow.mk (:id z) (:owner z) (:kind z) (:at z) rp-cancelling) z))
(a/defn comp-clear-run [c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) 0 (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c) (:basis c)
              (:adopt-basis c) (:adopt-baselines c) (:handles c) (:tomb c) (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))
;; I7 idle shape: no run, empty basis, no adoption; validity from the removed dep edges
(a/defn comp-make-idle [vs :- (List Valid), c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) 0 (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) true vs (List.nil Created)
              (List.nil Created) (List.nil AdoptBase) (:handles c) false (:restart c)
              (List.nil Nat) (List.nil PrefixRead) (:started c)))
;; C1 Q6 (§3.2 cleanup table, §3.3 step 1.3): a demoted computation with neither a result nor a
;; handle whose run is in cleanup stays as a tombstone: not idle, no validity, C.run still names its
;; (stale, epoch-stepped) cancelled run until T13; basis and adoption are released, as demote!
(a/defn comp-tomb-row [c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) false (List.nil Valid) (List.nil Created)
              (List.nil Created) (List.nil AdoptBase) (:handles c) true (:restart c)
              (List.nil Nat) (List.nil PrefixRead) (:started c)))
;; idle when it has a result or is held (Z#2: a handle; fork = snapshot: inherited at the cut b, id < b, until
;; T21), else the tombstone. An inherited computation outside live is demoted to idle, never removed.
(a/defn demote-idle [b :- Nat, c :- CompRow] Bool
  (Bool.or (Bool.not (Nat.beq (:tag (:result c)) res-none)) (held b (:id c) (:handles c))))
;; field by field (`comp-make-idle` when `demote-idle`, else `comp-tomb-row`), so every field the two
;; share is definitionally the old one
(a/defn comp-demote-row [b :- Nat, vs :- (List Valid), c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (if (demote-idle b c) 0 (:run c)) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (demote-idle b c)
              (if (demote-idle b c) vs (List.nil Valid)) (List.nil Created)
              (List.nil Created) (List.nil AdoptBase) (:handles c) (Bool.not (demote-idle b c)) (:restart c)
              (List.nil Nat) (List.nil PrefixRead) (:started c)))
(a/defn source-close-row [s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (:version s) false (:handles s) (:queue s)
                (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
(a/defn source-detach-row [s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) 0 (:kind s) (:state s) (:version s) false (:handles s) (:queue s)
                (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
(a/defn task-detach-row [t :- TaskRow] TaskRow (TaskRow.mk (:id t) 0 (:run t) (:result t) (:handles t) (:inputs t) (:local t)))
;; a cancelled task that has no result completes with err ::cancelled (reading 4)
(a/defn task-cancel-result [t :- TaskRow] TaskRow
  (if (Nat.beq (:tag (:result t)) res-none) (TaskRow.mk (:id t) (:owner t) (:run t) res-cancelled (:handles t) (:inputs t) (:local t)) t))

;; ===========================================================================
;; Part C. Queries: scope subtrees, owned work, T10 finalize
;; ===========================================================================

(a/defn parent-is [x :- Nat, s :- ScopeRow] Bool (Nat.beq (:parent s) x))
(a/defn child-scopes [w :- World, x :- Nat] (List Nat) (tbl-scan scope-id (parent-is x) (:scopes w)))
;; S and every scope below it (parent links reversed); fuel 2 + #scopes (each scope is the
;; child of one parent, so it is pushed at most once)
(a/defn scope-subtree [w :- World, s :- Nat] (List Nat)
  (:visited (reach-run-l (List.cons Nat 0 (List.cons Nat 0 (tbl-ids scope-id (:scopes w))))
                         (child-scopes w) (nz s))))

(a/defn task-owned-in [sub :- (List Nat), t :- TaskRow] Bool (reach-mem (:owner t) sub))
(a/defn source-owned-in [sub :- (List Nat), x :- SourceRow] Bool (reach-mem (:owner x) sub))
(a/defn fork-owned-in [sub :- (List Nat), f :- ForkRow] Bool (reach-mem (:owner f) sub))
(a/defn run-scoped-in [sub :- (List Nat), r :- RunRow] Bool (reach-mem (:scope r) sub))

;; the work a subtree owns: the non-done runs of the tasks it owns (reading 2)
(a/defn run-owned-by [w :- World, sub :- (List Nat), r :- RunRow] Bool
  (Bool.and (run-alive r) (opt-test (task-owned-in sub) (task-find w (:of r)))))
(a/defn owned-runs [w :- World, sub :- (List Nat)] (List Nat) (tbl-scan run-id (run-owned-by w sub) (:runs w)))

;; T10 finalize(d): remove the armed dep edges on d that are not unfilled members of an
;; activation (`finalize-one`), and cascade (Z#25): a creditor computation that becomes final
;; (D1: live and no dep edges; reading 9) is finalized in turn. A worklist with list fuel
;; 1 + #initial + #comps (a final computation has no dep edges, so it is never again the
;; creditor of a removed edge); `finalize-done` says the worklist emptied (tests check it).
(a/defn act-has-member [x :- Nat, a :- ActRow] Bool (mem-has x (:members a)))
(a/defn finalize-drops [as :- (List ActRow), d :- Nat, e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:kind e) ek-dep)
   (Bool.and (Nat.beq (:phase e) ph-armed)
    (Bool.and (Nat.beq (:debtor e) d) (Bool.not (tbl-any (act-has-member (:id e)) as))))))
(a/defn finalize-keeps [as :- (List ActRow), d :- Nat, e :- EdgeRow] Bool (Bool.not (finalize-drops as d e)))
(a/defn finalize-one [w :- World, d :- Nat] World (drop-edges w (finalize-keeps (:acts w) d)))
(a/defn edge-cred [e :- EdgeRow] Nat (:creditor e))
;; D1 for a computation: Z#32, computations are never final in layer 1 (T3 replacement and
;; explicit re-execution can always re-run them), so dep edges on them are never finalized
(a/defn comp-final [w :- World, c :- CompRow] Bool false)
(a/defn final-comp-id [w :- World, x :- Nat] Bool (opt-test (comp-final w) (comp-find w x)))
(a/structure FinRes [] (world World) (rest (List Nat)))
(a/defn finalize-loop [fuel :- (List Nat), w :- World, ds :- (List Nat)] FinRes
  (match fuel
    nil (FinRes.mk w ds)
    (cons h f) (match ds
                 nil (FinRes.mk w (List.nil Nat))
                 (cons d t) (finalize-loop f (finalize-one w d)
                              (List.append Nat t (tbl-filter (final-comp-id (finalize-one w d))
                                                   (tbl-scan edge-cred (finalize-drops (:acts w) d) (:edges w))))))))
(a/defn finalize-fuel [w :- World] (List Nat) (List.cons Nat 0 (List.cons Nat 0 (tbl-ids comp-id (:comps w)))))
(a/defn t10-finalize-debtor [w :- World, d :- Nat] World
  (:world (finalize-loop (finalize-fuel w) w (List.cons Nat d (List.nil Nat)))))
(a/defn finalize-done [w :- World, d :- Nat] Bool
  (match (:rest (finalize-loop (finalize-fuel w) w (List.cons Nat d (List.nil Nat)))) nil true (cons h t) false))

;; Z#53: closing a source wakes what waits on it, before T10: its armed wait edges (takes,
;; acquires, task awaits, host waits) and its armed dep edges that are activation members fire
;; (T9) with the source's final result, as do persistent observe edges that have not seen
;; it yet. The final result is `deb-result` of the closed row: the value of a signal, a
;; cell or a delivered deferred, err ::closed (`closed-code`, the reserved Nat 2) for a mailbox, a
;; semaphore or an undelivered deferred. A member delivery consumes its dep edge (final debtor,
;; Z#39); T10 then removes the remaining armed dep edges (tracks). No run stays parked on a
;; final debtor.
(a/defn close-wakes [as :- (List ActRow), d :- Nat, e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:debtor e) d)
            (Bool.or (Nat.beq (:kind e) ek-observe)
                     (Bool.or (Nat.beq (:kind e) ek-wait)
                              (Bool.and (Nat.beq (:kind e) ek-dep) (tbl-any (act-has-member (:id e)) as))))))
(a/defn wake-closed [w :- World, d :- Nat] World
  (nat-fold (fire-edge (deb-result w d)) w (tbl-scan edge-id (close-wakes (:acts w) d) (:edges w))))
;; C0 (§4.3 link): realizing a link is a deliver (engine `deliver-raw`: version 1, its dep and
;; observe edges fire, every wait edge on it fires, then T10) whose wait edges get `res` (an error
;; link gives err e, `source-result` with `fail`); `deliver-raw` x v = `deliver-res` x v (ok v)
(a/defn deliver-res [w :- World, x :- Nat, v :- Nat, res :- RunResult] World
  (t10-finalize-debtor (nat-fold (fire-edge res) (nat-fold (fire-edge res) (source-upd w x (source-write v)) (edges-onto x (:edges w)))
                             (waits-on x (:edges w))) x))
;; realize link x with value v (and next link n), or with the error v (fl): no realizer any more
(a/defn link-res [fl :- Bool, v :- Nat] RunResult (if fl (RunResult.mk res-err v) (RunResult.mk res-ok v)))
(a/defn realize-link [w :- World, x :- Nat, v :- Nat, fl :- Bool, n :- Nat] World
  (deliver-res (source-upd w x (link-done-row fl n)) x v (link-res fl v)))
;; an unrealized open link (a stream's tail, an unrealized pull link)
(a/defn link-open [s :- SourceRow] Bool
  (Bool.and (Nat.beq (:kind s) sk-link) (Bool.and (Nat.beq (:version s) 0) (:open s))))
(a/defn link-pending [w :- World, x :- Nat] Bool (opt-test link-open (source-find w x)))
;; ends link x, if it is still unrealized: the end (fl false), or the error v (fl true)
(a/defn end-link [w :- World, x :- Nat, fl :- Bool, v :- Nat] World
  (if (link-pending w x) (realize-link w x (if fl v 0) fl 0) w))
;; a stream ends its tail first (C0: T16 and every other close of a stream, close item, demotion)
(a/defn end-stream [w :- World, x :- Nat] World
  (match (source-find w x)
    none w
    (some s) (if (Nat.beq (:kind s) sk-stream) (end-link w (:tail s) false 0) w)))
;; closing a source makes it final (D1): wake (Z#53), then T10
(a/defn close-source-ended [w :- World, x :- Nat] World (t10-finalize-debtor (wake-closed (source-upd w x source-close-row) x) x))
(a/defn close-source [w :- World, x :- Nat] World (close-source-ended (end-stream w x) x))
(a/defn close-scope-id [w :- World, x :- Nat] World (scope-upd w x scope-close))

;; ---- §4.3 routers (PR 10(b)): the close obligation, once, inside the transition that triggers it:
;; the state; the tagged internal close of the control stream, then of the topic streams in ascending
;; id (`oblig-close`: the tail ends with the end, or with the error v; the tag is the obligation's,
;; never read from v); T realized (the end, or the error v); outside T21's wind-down (`winding`, the
;; phase :live) a fresh alias of T to each pending reply in FIFO order (`oblig-reply`: the aliases'
;; identities are host data, the evidence `ev` names them per router, Item.router-ev; an own T counts
;; each alias's handle); then R keeps only its state, T
;; and its allowances. Triggers: the worker's T12 (its staged outcome), its cancel (T14, every
;; cascade), T28 and T11's cut (spindel.engine). T16's backstop (§5 c) never acts here: a registered
;; obligation's worker run is alive (the creation starts it, and every end of that run runs the
;; obligation), so a closing scope's cancel reaches it first. Proved as `routers-live`
;; (spindel.inv.routers-live), whose other case is an unborn world that owes the obligation.
(a/defn router-is-worker [k :- Nat, x :- RouterRow] Bool
  (Bool.and (Nat.beq (:state x) rs-running) (Nat.beq (:worker x) k)))
(a/defn router-of-worker [k :- Nat, xs :- (List RouterRow)] (Option RouterRow)
  (match xs nil (Option.none RouterRow)
         (cons h t) (if (router-is-worker k h) (Option.some RouterRow h) (router-of-worker k t))))
(a/defn oblig-close [fl :- Bool, v :- Nat, w :- World, s :- Nat] World
  (match (source-find w s)
    none w
    (some x) (if (:open x) (close-source (end-link w (:tail x) fl v) s) w)))
(a/defn ev-of [x :- Nat, es :- (List RouterEv)] (List Nat)
  (match es nil (List.nil Nat) (cons h t) (if (Nat.beq (:id h) x) (:aliases h) (ev-of x t))))
(a/defn source-handle-inc [s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (:version s) (:open s) (+ (:handles s) 1) (:queue s)
                (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
;; a fresh alias of link t: an own row's starts a generation of its own (+1 handle); an inherited row's
;; carries nothing, and none is counted on a released world (GK: every count is 0 once released), as in the
;; engine's `fresh-alias!`. Neither reaches it: no obligation runs after T21's sweep (docs/readings.md R-RT-6)
(a/defn alias-count [w :- World, t :- Nat] World
  (if (Bool.or (inherited w t) (:released w)) w (source-upd w t source-handle-inc)))
(a/defn reply-open [s :- SourceRow] Bool
  (Bool.and (Nat.beq (:kind s) sk-deferred) (Bool.and (:open s) (Nat.beq (:version s) 0))))
(a/defn settle-reply [w :- World, d :- Nat, v :- Nat] World
  (if (opt-test reply-open (source-find w d)) (deliver-res w d v (RunResult.mk res-ok v)) w))
(a/defn oblig-reply [t :- Nat, w :- World, d :- Nat, a :- Nat] World (alias-count (settle-reply w d a) t))
(a/defn oblig-replies-of [t :- Nat, w :- World, ds :- (List Nat), as :- (List Nat)] World
  (match ds nil w
         (cons d dt) (match as nil (oblig-replies-of t (oblig-reply t w d 0) dt (List.nil Nat))
                            (cons a at) (oblig-replies-of t (oblig-reply t w d a) dt at))))
(a/defn router-done-row [tag :- Nat, x :- RouterRow] RouterRow
  (RouterRow.mk (:id x) tag 0 (List.nil Nat) (List.nil Nat) (:t x) 0 0 0 0 (:handles x)))
(a/defn oblig-tails [fl :- Bool, v :- Nat, w :- World, x :- RouterRow] World
  (end-link (nat-fold (oblig-close fl v) (oblig-close fl v w (:ctl x)) (:streams x)) (:t x) fl v))
(a/defn oblig-replies [w :- World, x :- RouterRow] World
  (if (:winding w) w (oblig-replies-of (:t x) w (:pending x) (ev-of (:id x) (:ev w)))))
(a/defn oblig-run [w :- World, x :- RouterRow, tag :- Nat, v :- Nat] World
  (router-upd (oblig-replies (oblig-tails (Bool.not (Nat.beq tag rs-ended)) v w x) x) (:id x) (router-done-row tag)))
;; E4/S4: an unborn world executes no obligation. One raised there (T12, T14 and every cascade, T28) is owed:
;; R stays running and its ID joins `owed` (ascending, once; the engine's W-OWED, whose registration leaves
;; the scope: the model's subtree emptiness reads none), to run at the activation (spindel.engine `act-owed`)
;; or be dropped at the discard (`release-unborn`). T21's sweep and the activation run theirs directly.
(a/defn owe-ins [x :- Nat, xs :- (List Nat)] (List Nat)
  (match xs nil (List.cons Nat x (List.nil Nat))
         (cons h t) (if (Nat.beq x h) xs
                        (if (Nat.blt x h) (List.cons Nat x xs) (List.cons Nat h (owe-ins x t))))))
(a/defn oblig-raise [w :- World, x :- RouterRow, tag :- Nat, v :- Nat] World
  (if (:unborn w) (set-owed w (owe-ins (:id x) (:owed w))) (oblig-run w x tag v)))
;; the obligation of the router whose registered worker is task k, if any
(a/defn oblig-worker [w :- World, k :- Nat, tag :- Nat, v :- Nat] World
  (match (router-of-worker k (:routers w)) none w (some x) (oblig-raise w x tag v)))

;; T16's local part on a subtree: every scope in it is closed, every source it owns is closed
(a/defn close-local [w :- World, sub :- (List Nat)] World
  (nat-fold close-source (nat-fold close-scope-id w sub) (tbl-scan source-id (source-owned-in sub) (:sources w))))

;; Z#56: the root scope is never removed, not even by T21's close of the whole tree: a subtree
;; holding a root-kind scope is never empty (Rule R's filter keeps the root scope: it is a root,
;; retain.clj `roots`, also after release)
(a/defn root-in [sub :- (List Nat), s :- ScopeRow] Bool (Bool.and (reach-mem (:id s) sub) (is-root-scope s)))
;; a subtree is empty when it has nothing but closed scopes: no task, run scope or fork marker
;; is owned by it (closed sources do not hold it: they are detached, reading 6)
(a/defn scope-closed-in [sub :- (List Nat), s :- ScopeRow] Bool
  (Bool.or (Bool.not (reach-mem (:id s) sub)) (Bool.not (:open s))))
;; and no scope outside it has its parent in it (always so for a converged subtree; the guard keeps
;; every remaining scope's parent without the convergence argument, literal I1, spindel.inv.i1-scopes)
(a/defn parent-outside [sub :- (List Nat), s :- ScopeRow] Bool
  (Bool.or (reach-mem (:id s) sub) (Bool.not (reach-mem (:parent s) sub))))
;; a done task whose run has retired is a tombstone: it no longer holds its owner scope (engine
;; `release-ownership!`, Z#56: ownership retention ends with the task's run; C1 sample 22, a
;; subtree cancelled at request time retires its tasks' runs before the scopes close)
(a/defn task-held-in [sub :- (List Nat), t :- TaskRow] Bool
  (Bool.and (task-owned-in sub t)
            (Bool.or (Nat.beq (:tag (:result t)) res-none) (Bool.not (Nat.beq (:run t) 0)))))
(a/defn subtree-empty [w :- World, sub :- (List Nat)] Bool
  (Bool.and (tbl-all (parent-outside sub) (:scopes w))
  (Bool.and (tbl-all (scope-closed-in sub) (:scopes w))
  (Bool.and (Bool.not (tbl-any (task-held-in sub) (:tasks w)))
  (Bool.and (Bool.not (tbl-any (fork-owned-in sub) (:forks w)))
  (Bool.and (Bool.not (tbl-any (run-scoped-in sub) (:runs w)))
            (Bool.not (tbl-any (root-in sub) (:scopes w)))))))))
(a/defn remove-if-empty [w :- World, sub :- (List Nat)] World
  (if (subtree-empty w sub) (nat-fold scope-del w sub) w))

;; ===========================================================================
;; Part D. T14 cancel (local part), T13 retire, T16 close (local part)
;; ===========================================================================

;; T14 notifies wait creditors with err ::cancelled without a coherent result.
;; For a computation's current run, every armed dep edge on it is invalidated (§4.5.3).
(a/defn fire-waits-cancelled [w :- World, d :- Nat] World
  (nat-fold (fire-edge res-cancelled) w (waits-on d (:edges w))))
(a/defn armed-dep-on [d :- Nat, e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:kind e) ek-dep) (Bool.and (Nat.beq (:debtor e) d) (Nat.beq (:phase e) ph-armed))))
(a/defn invalidate-id [w :- World, x :- Nat] World
  (match (edge-find w x)
    none w
    (some e) (if (Nat.beq (:phase e) ph-armed) (invalidate w e) w)))
(a/defn invalidate-dependents [w :- World, d :- Nat] World
  (nat-fold invalidate-id w (tbl-scan edge-id (armed-dep-on d) (:edges w))))
;; Z#39: a cancelled task is final: like a completion (T12), its wait creditors AND the dep
;; edges of computations awaiting it fire with err ::cancelled (a delivery to a current member,
;; else an invalidation). Persistent observers see the final result. T10 removes armed dep edges.
(a/defn on-task [k :- Nat, e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:debtor e) k)
            (Bool.or (Bool.or (Nat.beq (:kind e) ek-wait) (Nat.beq (:kind e) ek-dep))
                     (Nat.beq (:kind e) ek-observe))))
(a/defn fire-task-cancelled [w :- World, d :- Nat] World
  (t10-finalize-debtor (nat-fold (fire-edge res-cancelled) w (tbl-scan edge-id (on-task d) (:edges w))) d))
;; C0 (engine cancel! -> finish-task! -> link-cancelled!): a cancelled task that is a link's
;; realizer leaves that link without a realizer (rtask := 0) inside T14/T21
(a/defn rtask-is [k :- Nat, s :- SourceRow] Bool (Bool.and (Nat.beq (:kind s) sk-link) (Nat.beq (:rtask s) k)))
(a/defn clear-rtask [w :- World, x :- Nat] World (source-upd w x (link-set-rtask 0)))
(a/defn clear-rtasks [w :- World, k :- Nat] World
  (nat-fold clear-rtask w (tbl-scan source-id (rtask-is k) (:sources w))))
(a/defn debtor-side [w :- World, r :- RunRow] World
  (match (comp-find w (:of r))
    none (oblig-worker (clear-rtasks (fire-task-cancelled (task-upd w (:of r) task-cancel-result) (:of r)) (:of r)) (:of r) rs-cancelled cancelled-code)
    (some c) (if (Nat.beq (:epoch r) (:epoch c))
                 (invalidate-dependents (fire-waits-cancelled w (:of r)) (:of r))
                 w)))

;; cleanup[R] (§3.2 table, A#2): its run scope's subtree and the tasks and sources owned
;; there; the run row, run scope, body entity, resources, finalizer refs and the run scope's
;; current ancestors (Z#38, Z#52) are read from the run row by `cleanup-contrib` (retain)
(a/defn rows-of-sub [w :- World, sub :- (List Nat)] (List Nat)
  (nat-app sub (nat-app (tbl-scan task-id (task-owned-in sub) (:tasks w))
                        (tbl-scan source-id (source-owned-in sub) (:sources w)))))
;; Z#38/Z#52: cleanup[R] also retains its run scope's ancestors, but as the CURRENT chain read
;; from the parent fields at every Rule R pass (`scope-ancestors` in `cleanup-contrib`, retain),
;; not stored here: a detach that re-parents a scope of the chain moves the retention (I1)
(a/defn cleanup-rows-of [w :- World, r :- RunRow] (List Nat) (rows-of-sub w (scope-subtree w (:scope r))))
(a/defn cleanup-set [w :- World, rid :- Nat, rows :- (List Nat)] World
  (cleanup-ins (cleanup-del w rid) (CleanupRow.mk rid rows)))

(a/defn cancel-acts [w :- World, rid :- Nat] World
  (nat-fold drop-act w (tbl-scan act-id (act-of-run rid) (:acts w))))
(a/defn res-cancel [w :- World, z :- Nat] World (resource-upd w z res-cancel-row))
(a/defn cancel-res [w :- World, r :- RunRow] World (nat-fold res-cancel w (:resources r)))
;; cancel(R, replace) (Y#2, T11's predecessor) skips the debtor side of a computation run; it is
;; never issued for a task run, where the debtor side runs as for an ordinary cancel (so a
;; cancelled task always gets its result: the literal I10 proof, spindel.inv.copier)
(a/defn cancel-debtor [rep :- Bool, w :- World, r :- RunRow] World
  (if (Bool.and rep (comp-has w (:of r))) w (debtor-side w r)))

;; T14 on run r, local part: act := done, mode := unwinding; its activations go with their
;; wait/savepoint members (drop-act removes every edge an activation is the creditor of;
;; wait edges on resources too, Z#6); armed resources -> cancelling; cleanup[R]; the debtor
;; side unless `rep` (cancel(R, replace), Y#2). Children and T13 are cascade jobs.
(a/defn cancel-run-local [w :- World, r :- RunRow, rep :- Bool] World
  (cancel-debtor rep
    (cleanup-set (cancel-res (cancel-acts (run-upd w (:id r) run-cancel-row) (:id r)) r)
                 (:id r) (cleanup-rows-of w r))
    r))

;; T13 retire, in the order of Z#18: (1) C.run := none; (2) T16 on R.scope (local part; the
;; cancels are cascade jobs); (3) the run row and cleanup[R] go; (4) R.scope's subtree goes
;; when it is empty
;; Z#25(b): T13 step 1 clears C.run or K.run
(a/defn task-clear-run [t :- TaskRow] TaskRow (TaskRow.mk (:id t) (:owner t) 0 (:result t) (:handles t) (:inputs t) (:local t)))
(a/defn clear-task-run [w :- World, r :- RunRow] World
  (match (task-find w (:of r))
    none w
    (some t) (if (Nat.beq (:run t) (:id r)) (task-upd w (:of r) task-clear-run) w)))
(a/defn clear-comp-run [w :- World, r :- RunRow] World
  (match (comp-find w (:of r))
    none (clear-task-run w r)
    (some c) (if (Nat.beq (:run c) (:id r)) (comp-upd w (:of r) comp-clear-run) w)))
(a/defn t13-retire-with-subtree [w :- World, r :- RunRow, sub :- (List Nat)] World
  (remove-if-empty (cleanup-del (run-del (close-local (clear-comp-run w r) sub) (:id r)) (:id r)) sub))
(a/defn retire-run [w :- World, r :- RunRow] World (t13-retire-with-subtree w r (scope-subtree w (:scope r))))

;; T16 close-scope(S), local part
(a/defn t16-close-with-subtree [w :- World, sub :- (List Nat)] World (remove-if-empty (close-local w sub) sub))
(a/defn close-scope-local [w :- World, s :- Nat] World (t16-close-with-subtree w (scope-subtree w s)))


;; ===========================================================================
;; Part E. The cascade: a job worklist with list fuel (T14 children, T13 after cancel, T16)
;; ===========================================================================

(a/inductive Job []
  (jcancel [r Nat] [rep Bool])   ; T14 cancel(r) / cancel(r, replace)
  (jretire [r Nat])              ; T13 retire?(r)
  (jclose [s Nat]))              ; T16 close-scope(s)

(a/defn cancel-jobs [xs :- (List Nat)] (List Job)
  (match xs nil (List.nil Job) (cons h t) (List.cons Job (Job.jcancel h false) (cancel-jobs t))))

(a/defn job-apply [w :- World, j :- Job] World
  (match j
    (jcancel rid rep) (match (run-find w rid)
                        none w
                        (some r) (if (run-alive r) (cancel-run-local w r rep) w))
    (jretire rid) (match (run-find w rid)
                    none w
                    (some r) (if (retirable r) (retire-run w r) w))
    (jclose s) (if (scope-has w s) (close-scope-local w s) w)))

;; follow-up jobs, read from the world before the job: cancel's children (the work owned by
;; R.scope's subtree) then T13 on R; retire's and close's T16 cancels
(a/defn job-next [w :- World, j :- Job] (List Job)
  (match j
    (jcancel rid rep) (match (run-find w rid)
                        none (List.nil Job)
                        (some r) (if (run-alive r)
                                     (List.append Job (cancel-jobs (owned-runs w (scope-subtree w (:scope r))))
                                                  (List.cons Job (Job.jretire rid) (List.nil Job)))
                                     (List.nil Job)))
    (jretire rid) (match (run-find w rid)
                    none (List.nil Job)
                    (some r) (if (retirable r) (cancel-jobs (owned-runs w (scope-subtree w (:scope r))))
                                 (List.nil Job)))
    (jclose s) (if (scope-has w s) (cancel-jobs (owned-runs w (scope-subtree w s))) (List.nil Job))))

(a/structure Casc [] (world World) (rest (List Job)))

(a/defn cascade [fuel :- (List Nat), w :- World, js :- (List Job)] Casc
  (match fuel
    nil (Casc.mk w js)
    (cons h f) (match js
                 nil (Casc.mk w (List.nil Job))
                 (cons j t) (cascade f (job-apply w j) (List.append Job t (job-next w j))))))

;; fuel: a cancel or retire acts once per run (the guards); each acting job queues at most
;; #runs + 1 jobs, and each initial job at most #runs. `cascade-done` is the flag; that it holds is
;; P4 (spindel.progress.casc `cascade-done-ok`).
(a/defn rep-list [xs :- (List Nat), unit :- (List Nat)] (List Nat)
  (match xs nil (List.nil Nat) (cons h t) (List.append Nat unit (rep-list t unit))))
(a/defn job-zeros [js :- (List Job)] (List Nat)
  (match js nil (List.nil Nat) (cons h t) (List.cons Nat 0 (job-zeros t))))
(a/defn cascade-fuel [w :- World, js :- (List Job)] (List Nat)
  (List.cons Nat 0
    (List.append Nat (rep-list (job-zeros js) (List.cons Nat 0 (tbl-ids run-id (:runs w))))
      (rep-list (tbl-ids run-id (:runs w))
                (List.cons Nat 0 (List.cons Nat 0 (List.append Nat (tbl-ids run-id (:runs w)) (tbl-ids run-id (:runs w)))))))))

(a/defn cascade-run [w :- World, js :- (List Job)] Casc (cascade (cascade-fuel w js) w js))
(a/defn run-cascade [w :- World, js :- (List Job)] World (:world (cascade-run w js)))
(a/defn jobs-empty [js :- (List Job)] Bool (match js nil true (cons h t) false))
(a/defn cascade-done [w :- World, js :- (List Job)] Bool (jobs-empty (:rest (cascade-run w js))))


;; ===========================================================================
;; Part F. Transitions T14, T16, T13 (full) and T15 with Z#6
;; ===========================================================================

;; T14 as a transition: the run must exist and not be done
(a/defn t14-cancel [w :- World, rid :- Nat, rep :- Bool] Outcome
  (match (run-find w rid)
    none (refuse w)
    (some r) (if (run-alive r)
                 (accept (run-cascade w (List.cons Job (Job.jcancel rid rep) (List.nil Job))))
                 (refuse w))))

;; T16 close-scope(S): the scope must exist
(a/defn t16-close-scope [w :- World, s :- Nat] Outcome
  (if (scope-has w s) (accept (run-cascade w (List.cons Job (Job.jclose s) (List.nil Job)))) (refuse w)))

;; T13 with the Z#18 steps and the T16 cascade
(a/defn t13-retire [w :- World, rid :- Nat] World
  (run-cascade w (List.cons Job (Job.jretire rid) (List.nil Job))))

;; T15 (Z#6): the acknowledgement token needs the resource row and no edge with Z as debtor
(a/defn t15-resource-ack [w :- World, z :- Nat] Outcome
  (if (ack-tok-ok w z)
      (match (resource-find w z)
        none (refuse w)
        (some zr) (accept (t13-retire (ack-raw w z (:owner zr)) (:owner zr))))
      (refuse w)))

;; ===========================================================================
;; Part G. Rule R normalization: demote, detach, the loop
;; ===========================================================================

;; ---- demote (§3.3 step 1.3)

(a/defn run-alive-of [c :- Nat, r :- RunRow] Bool (Bool.and (run-alive r) (Nat.beq (:of r) c)))
;; the non-done runs of tasks named in ids (a basis)
(a/defn run-of-tasks [w :- World, ids :- (List Nat), r :- RunRow] Bool
  (Bool.and (run-alive r) (Bool.and (reach-mem (:of r) ids) (task-has w (:of r)))))
(a/defn demote-basis-ids [c :- CompRow] (List Nat)
  (List.append Nat (created-ids (:basis c)) (created-ids (:adopt-basis c))))
(a/defn demote-cancels [w :- World, c :- CompRow] (List Nat)
  (List.append Nat (tbl-scan run-id (run-alive-of (:id c)) (:runs w))
                   (tbl-scan run-id (run-of-tasks w (demote-basis-ids c)) (:runs w))))

;; validity entry of a removed dep edge (Z#24): (debtor, the version the edge last consumed),
;; i.e. its `seen`; an edge that never consumed a version gives the entry (0, 0), whose debtor
;; 0 never exists, so the validity fails and the computation must re-run (reading 7)
(a/defn comp-rank-of [w :- World, x :- Nat] Nat (match (comp-find w x) none 0 (some c) (:rank c)))
;; I14 (model-only fields): each entry carries the allocator and the creditor's rank at the demotion
(a/defn edge-valid [w :- World, e :- EdgeRow] Valid
  (if (:has-seen e) (Valid.mk (:debtor e) (:seen e) (:next-id w) (comp-rank-of w (:creditor e)) (:at e))
      (Valid.mk 0 0 (:next-id w) (comp-rank-of w (:creditor e)) 0)))
(a/defn valid-list [w :- World, es :- (List EdgeRow)] (List Valid)
  (match es nil (List.nil Valid) (cons h t) (List.cons Valid (edge-valid w h) (valid-list w t))))

;; Demotion pops C's incoming dependencies from last effect site to first.
;; The edge table is newest-first, which gives the pop order within a site.
;; Restoration may have allocated later sites first, so table order alone
;; is insufficient when the same computation goes idle a second time.
(a/defn insert-valid-site [v :- Valid, vs :- (List Valid)] (List Valid)
  (match vs
    nil (List.cons Valid v (List.nil Valid))
    (cons h t) (if (Nat.ble (:at h) (:at v))
                   (List.cons Valid v (List.cons Valid h t))
                   (List.cons Valid h (insert-valid-site v t)))))
(a/defn sort-valid-sites [vs :- (List Valid)] (List Valid)
  (match vs nil (List.nil Valid) (cons h t) (insert-valid-site h (sort-valid-sites t))))
(a/defn has-delivered-version [v :- Valid] Bool (Bool.not (Nat.beq (:debtor v) 0)))
(a/defn validity-certificate [w :- World, x :- Nat, vs :- (List Valid)] (List Valid)
  (if (tbl-all has-delivered-version vs)
      (sort-valid-sites vs)
      (List.cons Valid (Valid.mk 0 0 (:next-id w) (comp-rank-of w x) 0) (List.nil Valid))))

(a/defn dirty-cache [w :- World, x :- Nat] Bool
  (match (comp-find w x)
    none false
    (some c) (Bool.not (Bool.or (Nat.beq (:done-epoch c) 0) (Nat.beq (:done-epoch c) (:epoch c))))))
;; Z#64: a failed validation can leave a dirty computation with no edges.
(a/defn validity-of [w :- World, x :- Nat] (List Valid)
  (if (dirty-cache w x)
    (List.cons Valid (Valid.mk 0 0 (:next-id w) (comp-rank-of w x) 0) (List.nil Valid))
    (validity-certificate w x (valid-list w (tbl-filter (dep-of x) (:edges w))))))
(a/defn not-dep-of [c :- Nat, e :- EdgeRow] Bool (Bool.not (dep-of c e)))

;; kept: a result or held (Z#2: handles > 0; fork = snapshot: inherited, id < base): idle; or the body entity of
;; a cleanup entry: a tombstone (`comp-demote-row`, C1 Q6)
(a/defn demote-keep [w :- World, c :- CompRow] Bool
  (Bool.or (Bool.not (Nat.beq (:tag (:result c)) res-none))
           (Bool.or (held (:base w) (:id c) (:handles c)) (reach-mem (:id c) (cleanup-rows w)))))
(a/defn demote-finish [w :- World, cid :- Nat, vs :- (List Valid)] World
  (match (comp-find w cid)
    none w
    (some c) (if (demote-keep w c)
                 (comp-upd w cid (comp-demote-row (:base w) vs))
                 (comp-del (drop-edges w (edge-avoids cid)) cid))))
;; C0: the streams in C's basis end with the demotion (close-source realizes the tail as the end),
;; after C's dep edges are gone, as the engine's demote! (like its basis tasks, cancelled above)
(a/defn source-kind-at [w :- World, k :- Nat, x :- Nat] Bool
  (match (source-find w x) none false (some s) (Nat.beq (:kind s) k)))
(a/defn basis-streams [w :- World, c :- CompRow] (List Nat) (tbl-filter (source-kind-at w sk-stream) (created-ids (:basis c))))
(a/defn end-basis [w :- World, cid :- Nat] World
  (match (comp-find w cid) none w (some c) (nat-fold close-source w (basis-streams w c))))
(a/defn demote-edges [w :- World, cid :- Nat] World
  (demote-finish (end-basis (drop-edges w (not-dep-of cid)) cid) cid (validity-of w cid)))
;; Z#42: demotion steps the epoch when C.run is current (R.epoch = C.epoch; normalization may
;; have cancelled it earlier in the round, as the engine's demote! checks after its cancel), so
;; a run kept in cleanup is stale (I10)
(a/defn demote-cur [w :- World, c :- CompRow] Bool
  (match (run-find w (:run c))
    none false
    (some r) (Nat.beq (:epoch r) (:epoch c))))
(a/defn demote-epoch [w :- World, cid :- Nat, b :- Bool] World (if b (comp-upd w cid comp-inc-epoch) w))
(a/defn demote [w :- World, cid :- Nat] World
  (match (comp-find w cid)
    none w
    (some c) (if (:idle c) w (demote-edges (demote-epoch (run-cascade w (cancel-jobs (demote-cancels w c))) cid (demote-cur w c)) cid))))

;; ---- detach (§3.3 step 2): sources and tasks whose owner row is gone

(a/defn owner-gone [w :- World, o :- Nat] Bool
  (Bool.and (Bool.not (Nat.beq o 0)) (Bool.and (Bool.not (scope-has w o)) (Bool.not (comp-has w o)))))
(a/defn source-orphan [w :- World, x :- SourceRow] Bool (owner-gone w (:owner x)))
(a/defn task-orphan [w :- World, t :- TaskRow] Bool (owner-gone w (:owner t)))
;; a detached source is closed, hence final (T10)
(a/defn detach-source [w :- World, x :- Nat] World (t10-finalize-debtor (wake-closed (source-upd w x source-detach-row) x) x))
(a/defn detach-task [w :- World, x :- Nat] World (task-upd w x task-detach-row))
;; Z#23: a computation whose owner is removed gets owner := ⊥ (0), without being cancelled
(a/defn comp-orphan [w :- World, c :- CompRow] Bool (owner-gone w (:owner c)))
(a/defn comp-detach-row [c :- CompRow] CompRow
  (CompRow.mk (:id c) 0 (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c) (:basis c)
              (:adopt-basis c) (:adopt-baselines c) (:handles c) (:tomb c) (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))
(a/defn detach-comp [w :- World, x :- Nat] World (comp-upd w x comp-detach-row))
(a/defn detach [w :- World] World
  (nat-fold detach-comp
    (nat-fold detach-task (nat-fold detach-source w (tbl-scan source-id (source-orphan w) (:sources w)))
              (tbl-scan task-id (task-orphan w) (:tasks w)))
    (tbl-scan comp-id (comp-orphan w) (:comps w))))
;; no orphan left (I1's ownership half after the final detach, Z#25)
(a/defn no-orphans [w :- World] Bool
  (Bool.and (Bool.not (tbl-any (source-orphan w) (:sources w)))
            (Bool.and (Bool.not (tbl-any (task-orphan w) (:tasks w))) (Bool.not (tbl-any (comp-orphan w) (:comps w))))))

;; ---- the loop

(a/defn run-normalized [lv :- (List Nat), r :- RunRow] Bool (Bool.or (Bool.not (run-alive r)) (reach-mem (:id r) lv)))
;; a tombstone (C1 Q6) is demoted already: normalization leaves it to its cleanup entry
(a/defn comp-normalized [lv :- (List Nat), c :- CompRow] Bool (Bool.or (Bool.or (:idle c) (:tomb c)) (reach-mem (:id c) lv)))
(a/defn run-stray [lv :- (List Nat), r :- RunRow] Bool (Bool.not (run-normalized lv r)))
(a/defn comp-stray [lv :- (List Nat), c :- CompRow] Bool (Bool.not (comp-normalized lv c)))
(a/defn normalized-with [w :- World, lv :- (List Nat)] Bool
  (Bool.and (tbl-all (run-normalized lv) (:runs w)) (tbl-all (comp-normalized lv) (:comps w))))
;; §3.3: no non-done run and no non-idle computation outside live but the tombstones (C1 Q6)
(a/defn normalized [w :- World] Bool (normalized-with w (live-list w)))

;; one round: cancel (T14) the non-done runs outside live, demote the non-idle computations
;; outside live (live computed at the start of the round), detach the orphans
(a/defn normalize-round-with-live [w :- World, lv :- (List Nat)] World
  (detach (nat-fold demote (run-cascade w (cancel-jobs (tbl-scan run-id (run-stray lv) (:runs w))))
                    (tbl-scan comp-id (comp-stray lv) (:comps w)))))
(a/defn normalize-round [w :- World] World (normalize-round-with-live w (live-list w)))

(a/defn normalize-loop [fuel :- (List Nat), w :- World] World
  (match fuel nil w (cons h f) (if (normalized w) w (normalize-loop f (normalize-round w)))))

(a/defn comp-active [c :- CompRow] Bool (Bool.not (Bool.or (:idle c) (:tomb c))))
;; the measure #non-done runs + #non-idle computations, plus 1
(a/defn normalize-fuel [w :- World] (List Nat)
  (List.cons Nat 0 (List.append Nat (tbl-scan run-id run-alive (:runs w)) (tbl-scan comp-id comp-active (:comps w)))))
(a/defn normalize-measure [w :- World] Nat (+ (tbl-count run-alive (:runs w)) (tbl-count comp-active (:comps w))))

;; detach first: owners removed by the transition itself (T13 step 4) are detached even when
;; no round runs
(a/defn normalize [w :- World] World (normalize-loop (normalize-fuel (detach w)) (detach w)))


;; ===========================================================================
;; Part I. The filter preserves well-formed when it is edge-safe
;; ===========================================================================

;; filter-safe-for K w: a kept edge keeps its creditor (unless host) and its debtor, and a
;; marked edge whose creditor is kept is kept (so kept computations keep their pending)
(a/defn filter-keeps-ends [K :- (=> Nat Bool), e :- EdgeRow] Bool
  (Bool.or (Bool.not (K (:id e)))
           (Bool.and (Bool.or (host-cred e) (K (:creditor e))) (K (:debtor e)))))
(a/defn filter-keeps-marked [K :- (=> Nat Bool), e :- EdgeRow] Bool
  (Bool.or (Bool.not (Bool.and (:marked e) (K (:creditor e)))) (K (:id e))))
(a/defn filter-safe-for [K :- (=> Nat Bool), w :- World] Bool
  (Bool.and (tbl-all (filter-keeps-ends K) (:edges w)) (tbl-all (filter-keeps-marked K) (:edges w))))
;; for Rule R's keep set (live computed once)
(a/defn filter-safe [w :- World] Bool
  (filter-safe-for (keep-with w (live-list w) (cleanup-rows w) (storage w)) w))


;; ---- Rule R: rounds until no orphan (Z#25)

;; One Rule R round = normalization, then the filter (§3.3 step 3). Z#25(a): detach runs once
;; more after the filter; when the filter removed an owner, that detach can close a source and
;; finalize it, so the model runs another round (normalize starts with detach) until a round
;; leaves no orphan. `rule-r-loop` with list fuel 1 + #ids; the result is always the output of a
;; last round, whose input is `rule-r-last-input` (`rule-r-loop-eq`); `rounds-safe-loop` collects the filter-safe
;; hypothesis of every round, `no-orphans` of the result is the loop's flag (tests check both).
(a/defn rule-r-round [w :- World] World (rule-r-filter (normalize w)))
;; w1 is the output of the previous round
(a/defn rule-r-loop [fuel :- (List Nat), w1 :- World] World
  (match fuel
    nil w1
    (cons h f) (if (no-orphans w1) w1 (rule-r-loop f (rule-r-round w1)))))
(a/defn rule-r-fuel [w :- World] (List Nat) (List.cons Nat 0 (all-ids w)))
(a/defn rule-r [w :- World] World (rule-r-loop (rule-r-fuel w) (rule-r-round w)))
;; the input of the last round
(a/defn last-input-loop [fuel :- (List Nat), w0 :- World] World
  (match fuel
    nil w0
    (cons h f) (if (no-orphans (rule-r-round w0)) w0 (last-input-loop f (rule-r-round w0)))))
(a/defn rule-r-last-input [w :- World] World (last-input-loop (rule-r-fuel w) w))
;; filter-safe for every round
(a/defn rounds-safe-loop [fuel :- (List Nat), w0 :- World] Bool
  (match fuel
    nil (filter-safe (normalize w0))
    (cons h f) (Bool.and (filter-safe (normalize w0))
                         (if (no-orphans (rule-r-round w0)) true (rounds-safe-loop f (rule-r-round w0))))))
(a/defn rule-r-safe [w :- World] Bool (rounds-safe-loop (rule-r-fuel w) w))

