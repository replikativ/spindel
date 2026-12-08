(ns ^:ansatz/lean spindel.retain
  "Retention (spec v1.5.1 §3): roots, retention edges, `live`, storage, the cleanup table's
  rows, §3.4 admissions and the Rule R filter (§3.3 step 3), kernel-checked (Init only).

  A node is a global row id (notes/history/PLAN.md). `retain-succ w x` collects the §3.2
  successors contributed by EVERY row whose id is x, in every table (with unique ids that
  is the dispatch on the one table holding x; without them nothing breaks). Each table's
  part is `tbl-gather (id-is <p>-id x) <p>-contrib rows`.

  §3.2 as modelled (one line per table; `nz n` = [n] unless n = 0):
    scope S      parent (nz); every task K with K.owner = S that runs (K.run /= 0 and the
                 run row K.run exists with act /= done); every fork marker with owner = S
    run R        only when R.act /= done: scope (nz); body entity `of` (nz); every activation
                 with run = R; R.resources; every savepoint edge whose creditor is an
                 activation of R. No extra reason for its creations (Z#2).
    comp C       only when not idle: C.run when its row exists and (it is current, i.e.
                 R.epoch = C.epoch, or C is needs-run and R.act /= done); every dep edge with
                 creditor C; basis ids; adoption-basis ids; the debtors of the adoption
                 baselines (Z#21)
    task K       K.run (nz)
    act A        the edges of A.members (Z#7: members are (edge, slot index) pairs)
    edge E       E.debtor (nz)
    pub P        none: an own publication is a root (keyed by its savepoint resource), not a retainer
    resource Z   Z.owner (nz) while Z is an armed savepoint (§3.1 roots 5 and 6 reach the parked run)
    source, other resources, fork marker: none
  Readings:
    1. Z#1: `C.run` is the latest run; needs-run iff done-epoch /= epoch and (C.run = none
       or C.run is not current). The current run and the re-entry predecessor are both
       C.run, so one guarded lookup of C.run's row covers both.
    2. \"the task runs it owns\": the scope retains the TASK (task -> run is its own edge),
       while the task runs. Same closure as scope -> K.run -> body entity K.
    3. Z#2: a run keeps no reason for what it created; finished children of a loop task go
       unless a handle admits them (§3.4).
    4. Savepoint edges are retained explicitly (creditor activation of R) and also as
       members of that activation.
    5. 0 is \"none\" and never a successor, except through lists (members, resources,
       basis) that hold 0 only in a malformed world.

  Roots (§3.1): root-kind scopes (Z#56: also after release-world, the root scope is never
  removed; T21 revokes the host's roots below); pins (Z#16: a multiset, a pinned id
  occurs count times); observe edges and host-wait edges (root 7, Z#27: `is-observe` is
  `host-cred`, kind wait with creditor 0 included); open explicit
  scopes; pending-activation (nz, root 5: the instance's pending savepoint resource, set by `Item.inherit`);
  the world's own publications whose savepoint resource is armed (`armed-pub`, root 6, Z#4: keyed by the
  resource id, inserted by T17 with kind `rk-savepoint`; the host's handle on a publication plays no part).
  Both reach the parked run's entity through the resource's `res-contrib`.

  `live w` = `reach-run-l (live-fuel-list w) (retain-succ w) (roots w)`, the list-fuel
  worklist (= reach-run at the list's length, reach-run-l-eq); the fuel is 1 + |roots| + the
  sum of |retain-succ w y| over `all-ids w`, always enough (`live-converged-all`, P1; the
  oracle still asserts `converged`). `in-live w x`.

  Storage (X#7, Z#3): `storage w` = the refs of the finalizers of the runs in live(W); kept
  by the filter, not expanded, not in live. (Refs are sources by Z#3; not checked here.)

  Cleanup table (A#2): `cleanup-rows w` = for every entry: its run, its `rows` list (the
  scope subtree and owned rows are recorded there by the transitions), and from the run
  row (when present) its scope, body entity, resources and finalizer refs, closed upward under
  the scopes' CURRENT parent fields (`anc-close`: the run scope's chain of Z#38/Z#52, read at
  every Rule R pass, not stored; `scope-anc-filter`/`anc-close-filter`: the filter keeps it).

  §3.4 `admitted w y` (Z#2, Z#5): a computation that is held (`held`) and idle or fresh
  (done-epoch = none) (policy: keep while held; it must go when no longer held, may go earlier, we
  never drop by policy); every held source; a completed task (result tag /= none) that is held.
  Held (fork = snapshot): handles > 0, or the row was inherited at the world's cut (id < `base`,
  until T21). Own publications are host data outside `all-ids` (§8.2) and admit nothing. Field
  trimming (an idle
  computation keeps only some fields) is not modelled.

  `keep-fn w y` = in-live | cleanup-rows | admitted | storage (I3 of v1.5.1: live ∪ storage
  ∪ cleanup ∪ admitted). `rule-r-filter w` removes
  every row (all id-keyed tables) whose id fails keep-fn; cleanup, pins and the scalar
  fields are unchanged. Only the filter: normalization (cancel/demote/detach) is step.clj.

  Theorems:
    reach-mem-nat-mem    reach-mem x xs = nat-mem x xs
    in-live-iff          converged -> (in-live w x = true <-> Reach (retain-succ w) (roots w) x)
    succ-filter-agree    for any K that contains a succ-closed L: L x ->
                         retain-succ (filter-world K w) x = retain-succ w x
    roots-filter         roots (filter-world K w) = roots w when K holds on the roots
    live-filter-reach    converged w -> Reach in the filtered world <-> Reach in w
    in-live-filter       converged w, converged w' -> in-live w' y = in-live w y
    keep-filter          converged w, converged w' -> keep-fn w' y = keep-fn w y
    rule-r-i3            converged w, converged w' -> every id of w' passes keep-fn w'
    rule-r-live          converged w, converged w' -> in-live w' y = in-live w y
    rule-r-i3            converged w, converged w' -> tbl-all (keep-fn w') (all-ids w') = true
    rule-r-idem          converged w, converged w' -> rule-r-filter w' = w'
  (w' = rule-r-filter w; converged = live-converged.) No normalization hypothesis is
  needed: the filter keeps every live row unchanged, and a live node's successors only read
  rows that are live or whose absence cannot change the answer. Every scan returns
  successors (live, so kept); the three guards that read another row (task-running reads
  K.run's row, sp-edge-of reads the creditor activation, comp-run-ok reads C.run's row) are
  true only when that row's id is itself a successor, and a filtered-out row makes the guard
  false in both worlds (guard-keep). `converged w'` is a premise here; fuel sufficiency (P1) is
  `live-converged-all` below; reach-run-frame shows the worklist runs identically at equal fuel."
  (:require [ansatz.core :as a]
            [spindel.edits]
            [spindel.reach :refer :all]
            [spindel.state :refer :all]))

;; ---------------------------------------------------------------------------
;; Generic table helpers

;; keep the rows whose id passes K
(a/defn tbl-keep [A :- Type :implicit, K :- (=> Nat Bool), idf :- (=> A Nat), xs :- (List A)] (List A)
  (match xs nil (List.nil A)
         (cons h t) (if (K (idf h)) (List.cons A h (tbl-keep K idf t)) (tbl-keep K idf t))))

;; concatenate f r over the rows r with p r
(a/defn tbl-gather [A :- Type :implicit, p :- (=> A Bool), f :- (=> A (List Nat)), xs :- (List A)] (List Nat)
  (match xs nil (List.nil Nat)
         (cons h t) (if (p h) (List.append Nat (f h) (tbl-gather p f t)) (tbl-gather p f t))))

;; ids of the rows with p r
(a/defn tbl-scan [A :- Type :implicit, idf :- (=> A Nat), p :- (=> A Bool), xs :- (List A)] (List Nat)
  (match xs nil (List.nil Nat)
         (cons h t) (if (p h) (List.cons Nat (idf h) (tbl-scan idf p t)) (tbl-scan idf p t))))

(a/defn tbl-any [A :- Type :implicit, p :- (=> A Bool), xs :- (List A)] Bool
  (match xs nil false (cons h t) (Bool.or (p h) (tbl-any p t))))

(a/defn opt-test [A :- Type :implicit, g :- (=> A Bool), o :- (Option A)] Bool
  (match o none false (some r) (g r)))

(a/defn id-is [A :- Type :implicit, idf :- (=> A Nat), x :- Nat, r :- A] Bool (Nat.beq (idf r) x))

(a/defn nz [n :- Nat] (List Nat)
  (if (Nat.beq n 0) (List.nil Nat) (List.cons Nat n (List.nil Nat))))

(a/defn created-ids [xs :- (List Created)] (List Nat)
  (match xs nil (List.nil Nat) (cons h t) (List.cons Nat (:id h) (created-ids t))))

(a/defn fin-refs [fs :- (List Finalizer)] (List Nat)
  (match fs nil (List.nil Nat) (cons h t) (List.append Nat (:refs h) (fin-refs t))))

;; ---------------------------------------------------------------------------
;; §3.2 retention edges

(a/defn run-alive [r :- RunRow] Bool (Bool.not (Nat.beq (:act r) act-done)))

;; task K runs: K.run /= 0 and its run row exists with act /= done
(a/defn task-running [w :- World, t :- TaskRow] Bool
  (Bool.and (Bool.not (Nat.beq (:run t) 0)) (opt-test run-alive (run-find w (:run t)))))
(a/defn owned-running-task [w :- World, s :- Nat, t :- TaskRow] Bool
  (Bool.and (Nat.beq (:owner t) s) (task-running w t)))
(a/defn owned-fork [s :- Nat, f :- ForkRow] Bool (Nat.beq (:owner f) s))

(a/defn scope-contrib [w :- World, s :- ScopeRow] (List Nat)
  (List.append Nat (nz (:parent s))
    (List.append Nat (tbl-scan task-id (owned-running-task w (:id s)) (:tasks w))
                     (tbl-scan fork-id (owned-fork (:id s)) (:forks w)))))

(a/defn act-of-run [x :- Nat, a :- ActRow] Bool (Nat.beq (:run a) x))
(a/defn sp-edge-of [w :- World, x :- Nat, e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:kind e) ek-savepoint) (opt-test (act-of-run x) (act-find w (:creditor e)))))

(a/defn run-contrib [w :- World, r :- RunRow] (List Nat)
  (if (run-alive r)
    (List.append Nat (nz (:scope r))
    (List.append Nat (nz (:of r))
    (List.append Nat (tbl-scan act-id (act-of-run (:id r)) (:acts w))
    (List.append Nat (:resources r)
                     (tbl-scan edge-id (sp-edge-of w (:id r)) (:edges w))))))
    (List.nil Nat)))

;; the run C.run is retained: current, or C needs a run and it is not done (reading 1)
(a/defn comp-run-ok [c :- CompRow, r :- RunRow] Bool
  (Bool.or (Nat.beq (:epoch r) (:epoch c))
           (Bool.and (Bool.not (Nat.beq (:done-epoch c) (:epoch c))) (run-alive r))))
(a/defn comp-run-succ [w :- World, c :- CompRow] (List Nat)
  (if (opt-test (comp-run-ok c) (run-find w (:run c)))
    (List.cons Nat (:run c) (List.nil Nat))
    (List.nil Nat)))
(a/defn dep-of [x :- Nat, e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:kind e) ek-dep) (Nat.beq (:creditor e) x)))

;; the debtors of the adoption baselines (Z#21)
(a/defn base-debtors [xs :- (List AdoptBase)] (List Nat)
  (match xs nil (List.nil Nat) (cons h t) (List.cons Nat (:source h) (base-debtors t))))

(a/defn comp-contrib [w :- World, c :- CompRow] (List Nat)
  (if (:idle c)
    (List.nil Nat)
    (List.append Nat (comp-run-succ w c)
    (List.append Nat (tbl-scan edge-id (dep-of (:id c)) (:edges w))
    (List.append Nat (created-ids (:basis c))
    (List.append Nat (created-ids (:adopt-basis c)) (base-debtors (:adopt-baselines c))))))))

(a/defn task-contrib [t :- TaskRow] (List Nat) (nz (:run t)))
(a/defn act-contrib [x :- ActRow] (List Nat) (member-edges (:members x)))
(a/defn edge-contrib [e :- EdgeRow] (List Nat) (nz (:debtor e)))
;; §3.1 roots 5 and 6 reach the parked run's entity through its savepoint: an armed savepoint resource
;; retains its owner run (engine `savepoint-held?`, verify `savepoint-roots`), which retains its entity while
;; alive (`run-contrib`)
(a/defn res-held [z :- ResRow] Bool (Bool.and (Nat.beq (:kind z) rk-savepoint) (Nat.beq (:phase z) rp-armed)))
(a/defn res-contrib [z :- ResRow] (List Nat) (if (res-held z) (nz (:owner z)) (List.nil Nat)))

(a/defn retain-succ [w :- World, x :- Nat] (List Nat)
  (List.append Nat (tbl-gather (id-is scope-id x) (scope-contrib w) (:scopes w))
  (List.append Nat (tbl-gather (id-is comp-id x) (comp-contrib w) (:comps w))
  (List.append Nat (tbl-gather (id-is task-id x) task-contrib (:tasks w))
  (List.append Nat (tbl-gather (id-is run-id x) (run-contrib w) (:runs w))
  (List.append Nat (tbl-gather (id-is act-id x) act-contrib (:acts w))
  (List.append Nat (tbl-gather (id-is edge-id x) edge-contrib (:edges w))
                   (tbl-gather (id-is resource-id x) res-contrib (:res w)))))))))

;; ---------------------------------------------------------------------------
;; §3.1 roots, live

(a/defn is-root-scope [s :- ScopeRow] Bool (Nat.beq (:kind s) scope-root))
(a/defn is-open-explicit [s :- ScopeRow] Bool (Bool.and (Nat.beq (:kind s) scope-explicit) (:open s)))
;; observe edges and pending host-wait edges (root 7, Z#27): the edges whose creditor is the host
(a/defn is-observe [e :- EdgeRow] Bool (host-cred e))
(a/defn edge-armed [e :- EdgeRow] Bool (Nat.beq (:phase e) ph-armed))
;; root 6 (Z#4), for the world's own publications: the savepoint resource keyed by the row is an armed
;; savepoint (engine `savepoint-held?`: own = W-ARMED; the host's handle is not tracked, verify `savepoint-roots`)
(a/defn armed-pub [w :- World, p :- PubRow] Bool (opt-test res-held (resource-find w (:id p))))

;; §4.3 routers (PR 10(b)): R is kept while its close obligation is registered (running), while a
;; `Router` holds an allowance (handles > 0), or inherited at the cut (`held`). A kept R retains its
;; control stream, topic streams and pending replies (cleared by its transition) and its terminal link
;; T. R is no node of the id space (`all-ids`): a kept R's successors are roots, and the filter keeps
;; exactly the kept routers.
(a/defn router-kept [b :- Nat, x :- RouterRow] Bool
  (Bool.or (Nat.beq (:state x) rs-running) (held b (:id x) (:handles x))))
(a/defn router-contrib [x :- RouterRow] (List Nat)
  (List.append Nat (nz (:ctl x)) (List.append Nat (:streams x) (List.append Nat (:pending x) (nz (:t x))))))
(a/defn router-roots [w :- World] (List Nat) (tbl-gather (router-kept (:base w)) router-contrib (:routers w)))

(a/defn roots [w :- World] (List Nat)
  (List.append Nat (tbl-scan scope-id is-root-scope (:scopes w))
  (List.append Nat (:pins w)
  (List.append Nat (tbl-scan edge-id is-observe (:edges w))
  (List.append Nat (tbl-scan scope-id is-open-explicit (:scopes w))
  (List.append Nat (nz (:pending-act w))
  (List.append Nat (tbl-scan pub-id (armed-pub w) (:pubs w))
                   (router-roots w))))))))

(a/defn succ-all [w :- World, ys :- (List Nat)] (List Nat)
  (match ys nil (List.nil Nat) (cons h t) (List.append Nat (retain-succ w h) (succ-all w t))))

;; One list cell per unit of fuel: 1 + |roots| + the sum of |retain-succ w y| over all ids.
;; A list, not a Nat: the compiled Nat-fuel worklist is too slow (reach-closure-l).
(a/defn live-fuel-list [w :- World] (List Nat)
  (List.cons Nat 0 (List.append Nat (roots w) (succ-all w (all-ids w)))))

(a/defn live [w :- World] ReachResult
  (reach-run-l (live-fuel-list w) (retain-succ w) (roots w)))
(a/defn live-list [w :- World] (List Nat) (:visited (live w)))
(a/defn live-converged [w :- World] Bool (:converged (live w)))
(a/defn in-live [w :- World, x :- Nat] Bool (reach-mem x (live-list w)))

;; ---------------------------------------------------------------------------
;; Cleanup table rows (A#2), finalizer storage, §3.4 admissions

(a/defn run-stored [r :- RunRow] (List Nat)
  (List.cons Nat (:scope r) (List.cons Nat (:of r)
    (List.append Nat (:resources r) (fin-refs (:finalizers r))))))
;; Z#38/Z#52: cleanup[R] retains its run scope's CURRENT ancestor chain, followed through the
;; scopes' parent fields when the keep set is computed (each Rule R pass), not stored with the
;; entry, so a detach that re-parents a scope of the chain moves the retention to the new parent.
;; Worklist over the parent links with fuel 2 + #scopes (one successor per scope).
(a/defn scope-up [w :- World, x :- Nat] (List Nat)
  (match (scope-find w x) none (List.nil Nat) (some s) (nz (:parent s))))
(a/defn scope-anc-fuel [w :- World] (List Nat)
  (List.cons Nat 0 (List.cons Nat 0 (tbl-ids scope-id (:scopes w)))))
(a/defn scope-ancestors [w :- World, s :- Nat] (List Nat)
  (:visited (reach-run-l (scope-anc-fuel w) (scope-up w) (scope-up w s))))
;; the rows an entry retains are closed upward: every retained scope keeps its current chain (the
;; run scope's chain of Z#52; a scope of the stored subtree has its parent in the subtree or is the
;; run scope, so in reachable worlds this adds nothing else; ids that are not scopes add nothing)
(a/defn anc-all [w :- World, xs :- (List Nat)] (List Nat)
  (match xs nil (List.nil Nat) (cons h t) (List.append Nat (scope-ancestors w h) (anc-all w t))))
(a/defn anc-close [w :- World, xs :- (List Nat)] (List Nat) (List.append Nat xs (anc-all w xs)))
(a/defn opt-rows [o :- (Option RunRow)] (List Nat)
  (match o none (List.nil Nat) (some r) (run-stored r)))
;; §3.2 cleanup table (Z#56): an entry retains "the rows it owns that have no other reason", and a done task leaves
;; its owner scope when its run retires (T13), so a task with a result and no run is no longer among them.
;; `held-rows` keeps the stored ids that still name a scope, a source, or a task that is not done or still has its
;; run, read from the tables at each Rule R pass like the ancestor chain. An id with no row retains nothing either
;; way, so filtering keeps every entry's rows as they are (`held-rows-filter`).
(a/defn task-holds-owner [t :- TaskRow] Bool
  (Bool.or (Nat.beq (:tag (:result t)) res-none) (Bool.not (Nat.beq (:run t) 0))))
(a/defn any-row [A :- Type :implicit, r :- A] Bool true)
(a/defn stored-held [w :- World, y :- Nat] Bool
  (Bool.or (opt-test any-row (scope-find w y))
           (Bool.or (opt-test any-row (source-find w y)) (opt-test task-holds-owner (task-find w y)))))
(a/defn held-rows [w :- World, ys :- (List Nat)] (List Nat)
  (match ys nil (List.nil Nat)
         (cons h t) (if (stored-held w h) (List.cons Nat h (held-rows w t)) (held-rows w t))))
(a/defn cleanup-base [w :- World, c :- CleanupRow] (List Nat)
  (List.cons Nat (:run c) (List.append Nat (held-rows w (:rows c)) (opt-rows (run-find w (:run c))))))
(a/defn cleanup-contrib [w :- World, c :- CleanupRow] (List Nat) (anc-close w (cleanup-base w c)))
(a/defn cleanup-rows-in [w :- World, cs :- (List CleanupRow)] (List Nat)
  (match cs nil (List.nil Nat)
         (cons h t) (List.append Nat (cleanup-contrib w h) (cleanup-rows-in w t))))
(a/defn cleanup-rows [w :- World] (List Nat) (cleanup-rows-in w (:cleanup w)))

;; storage (X#7, Z#3): the finalizer refs of the runs in live
(a/defn stored-run [lv :- (List Nat), r :- RunRow] Bool (reach-mem (:id r) lv))
(a/defn run-refs [r :- RunRow] (List Nat) (fin-refs (:finalizers r)))
(a/defn storage-seeds [w :- World, lv :- (List Nat)] (List Nat)
  (tbl-gather (stored-run lv) run-refs (:runs w)))
;; C1c stage B (Z#71): a fork marker keeps itself and its owner scope (with the owner's ancestors, by the
;; closure below). A marker is a counted owned fork (engine W-OWNED-N) or, in a world that has not normalized
;; yet, an inherited one (W-NORMALIZE). Both are keep reasons of the engine's remove-scope-if-empty!; the engine
;; has no filter over scope rows (question 17), so in the model they are storage, not reachability.
(a/defn fork-keep [fs :- (List ForkRow)] (List Nat)
  (match fs nil (List.nil Nat)
         (cons h t) (List.cons Nat (:id h) (List.cons Nat (:owner h) (fork-keep t)))))
(a/defn storage-gather [w :- World, lv :- (List Nat)] (List Nat)
  (List.append Nat (storage-seeds w lv) (fork-keep (:forks w))))
;; closed upward like the cleanup rows (refs are sources by Z#3 and layer 1 registers none, so
;; this adds nothing in practice; it keeps every retained scope's parent, I1)
(a/defn storage-with [w :- World, lv :- (List Nat)] (List Nat) (anc-close w (storage-gather w lv)))
(a/defn storage [w :- World] (List Nat) (storage-with w (live-list w)))

(a/defn adm-comp [b :- Nat, y :- Nat, c :- CompRow] Bool
  (Bool.and (Nat.beq (:id c) y)
            (Bool.and (Bool.or (:idle c) (Nat.beq (:done-epoch c) 0)) (held b y (:handles c)))))
(a/defn adm-source [b :- Nat, y :- Nat, x :- SourceRow] Bool
  (Bool.and (Nat.beq (:id x) y) (held b y (:handles x))))
(a/defn adm-task [b :- Nat, y :- Nat, t :- TaskRow] Bool
  (Bool.and (Nat.beq (:id t) y)
            (Bool.and (Bool.not (Nat.beq (:tag (:result t)) res-none)) (held b y (:handles t)))))
(a/defn admitted [w :- World, y :- Nat] Bool
  (Bool.or (tbl-any (adm-comp (:base w) y) (:comps w))
  (Bool.or (tbl-any (adm-source (:base w) y) (:sources w))
           (tbl-any (adm-task (:base w) y) (:tasks w)))))

;; ---------------------------------------------------------------------------
;; Rule R step 3: the filter

(a/defn keep-with [w :- World, lv :- (List Nat), cl :- (List Nat), st :- (List Nat), y :- Nat] Bool
  (Bool.or (reach-mem y lv) (Bool.or (reach-mem y cl) (Bool.or (admitted w y) (reach-mem y st)))))

(a/defn keep-fn [w :- World, y :- Nat] Bool
  (keep-with w (live-list w) (cleanup-rows w) (storage w) y))

(a/defn filter-world [K :- (=> Nat Bool), w :- World] World
  (World.mk (tbl-keep K scope-id (:scopes w)) (tbl-keep K comp-id (:comps w))
            (tbl-keep K task-id (:tasks w)) (tbl-keep K run-id (:runs w))
            (tbl-keep K source-id (:sources w)) (tbl-keep K edge-id (:edges w))
            (tbl-keep K act-id (:acts w)) (tbl-keep K resource-id (:res w))
            (:cleanup w) (tbl-keep K pub-id (:pubs w)) (:pins w) (tbl-keep K fork-id (:forks w))
            (:pending-act w) (:released w) (:next-id w) (:close-failures w) (:base w)
            (tbl-filter (router-kept (:base w)) (:routers w)) (:winding w) (:ev w) (:unborn w) (:owed w)))

;; live is computed once and shared by the keep set
(a/defn rule-r-filter-with-live [w :- World, lv :- (List Nat)] World
  (filter-world (keep-with w lv (cleanup-rows w) (storage-with w lv)) w))
(a/defn rule-r-filter [w :- World] World (rule-r-filter-with-live w (live-list w)))
