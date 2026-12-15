(ns ^:ansatz/lean spindel.step
  "Raw transitions of the spindel engine (spec v1.5.1 §5.1): the effect of each modelled
  host/slice operation BEFORE Rule R, and the Item type. Here are the transitions T2, T7, T9,
  T18-T20, T8's unobserve and T1 at top level (the kinds without a stream), and the parts of
  T1, T8, T15 and T17. Every item is routed by spindel.engine's `transition`; the model's
  step is spindel.engine/world-step = Rule R (rule.clj) of engine's `raw`.

  Items: the payload order of every constructor (the engine emits exactly this order; the
  runtime form is [tag field ...], tag = the constructor index). `st` = the acting run's
  stamp (= run id), `fresh` = the FIRST id the item allocates (refused unless = next-id;
  multi-row items allocate consecutively in the listed order), `tag val` = a result
  (none 0 / ok 1 / err 2), `k` = an opaque continuation, `ds`/`mine` = lists of ids.
    tag item                                   transition   allocates (in order)
     0  create-source st kind v fresh          T1 in a run  source
     1  create-source-top scope kind v fresh   T1 top level source
     2  write x v                              T2           -
     3  track st x k fresh                     T7           dep edge (none on a task run, or when
                                                            the site's edge is reused)
     4  observe d cb fresh                     T8           observe edge, then the reactivation
                                                            edges of a valid idle d (engine)
     5  unobserve e                            T8           -
     6  fire e tag val                         T9           -
     7  resource-ack z                         T15 (+T13)   -
     8  arm st kind k fresh                    T17 + T6     resource, then its `one` activation (cont k),
                                                            then the activation's wait edge on the
                                                            resource (Z#55: ONE body effect; kind
                                                            timer 0 | offload 2; the run parks;
                                                            effect-index advances once; spindel.engine)
     9  resource-fire z tag val                T18 (+T9)    -
    10  handle-drop x                          T19          -
    11  pin x                                  T20          -
    12  unpin x                                T20          -
    13  create-comp st c inputs body           T3 in a run  the computation when c is absent (c
                                                            must then be next-id); inputs = a
                                                            list of interned Nats
    14  create-comp-top scope c inputs body    T3 top level same
    15  spawn st body fresh inputs local       T4 in a run  task, run, run scope; nothing when fresh
                                                            names a task of the computation's
                                                            basis/adoption basis (re-spawn, §5.2;
                                                            inputs must equal the task's)
    16  spawn-top scope body fresh inputs local T4 top level task, run, run scope (Z#77: `local` is the
                                                            fork-local option; the task is fork-local
                                                            when it is set or its owner scope is)
    17  start c fresh                          T5           run, run scope
    18  await st ds mode k fresh mine          T6           activation (always, Z#28), then the
                                                            reactivation edges of valid idle
                                                            debtors (in a computation), then one
                                                            member edge per distinct debtor in
                                                            debtor-list order (none when reused)
    19  dispatch-comp c fresh                  T11          run, run scope
    20  complete st tag val                    T12          -
    21  schedule r                             D0 scheduling choice (slice to run r)  -
    22  host-await d fresh                     T22          host-wait edge
    23  host-unawait e                         T22          -
    24  handle-new x                           Z#29         -
    25  deliver x v                            §4.3 deferred (fires, T10)  -
    26  post x v                               §4.3 mailbox -
    27  take st x k fresh                      §4.3 take (mailbox) / acquire (semaphore)
                                                            activation, then its wait edge (both
                                                            always allocated, also when consumed
                                                            at once)
    28  release x                              §4.3 semaphore  -
    29  finalize r                             B3/B8 cleanup slice of r's head finalizer (scheduling) -
    30  cancel r                               T14 host cancel of a task's run r  -
    31  release-world                          T21          -
    32  open-scope st s                        T16 open (with-scope)  explicit scope s (= fresh)
    33  close-scope s                          T16 close (with-scope end)  -
    34  detach k s                             Q10 detach task k to open scope s  -
    35  finally-enter st                       B3 a finally region opens (body)  -
    36  finally-exit st                        B3 the innermost region closes (body, or the
                                                            cleanup slice of an unwinding run;
                                                            committed at the block's start) -
    37  slice-exit r                           Z#35 the slice of a cancelled run returns (after
                                                            its last finally block; T13) -
    38  create-link st l                       C0 a pull head in a run      link (owned by the root
                                                            scope; in a computation recorded in its
                                                            basis, and `l` naming a link of its
                                                            basis/adoption basis adopts it: nothing)
    39  create-link-top scope l                C0 a pull head on the host   link
    40  link-demand l k                        C0 demand on an unrealized pull link without a live
                                                            realizer (after T6/T22's commit)
                                                            k = l: queued vector step. Otherwise
                                                            task k (handles 0, root scope), run,
                                                            run scope (T4's order)
    41  link-realize l tag v n                 C0 at vector start or after T12: tag 1 realizes l with
                                                            [v n], tag 0 the end, tag 2 the error v
                                                            the next pull link n (tag 1 only)
    42  append x v t                           C0 stream append            the new tail link t
    43  close x tag v                          C0 stream close (tag 0 end, 2 error) -
    44  finally-leave st                       C1 the finally clause entered by the last
                                                            `finally-exit` ends (normally or by a
                                                            throw; engine `leave-finalizer!`) -
    45  own s m                                C1c stage B: own-child!'s count at the `(fork)`
                                                            effect (engine `[:fork r c]` in the parent;
                                                            s = the forking run's `cur-scope`, m = the
                                                            child cell); counted only when not released
                                                            and s is open and not the root
                                                            fork marker (id = the child world's)
    46  owned-done s c                         C1c stage B: `[:owned-done s c]`, the marker c of
                                                            scope s goes, then Z#18 at s -
    47  drain ids                              C1c stage B: `[:normalize]`, the inherited markers
                                                            ids (W-NORMALIZE) go, then Z#18 at their
                                                            owners -
    48  retire-run v                         Z#77 T28: `[:retire-local]`, the first item of a
                                                            world derived from one with fork-local
                                                            runs: every run of a fork-local task is
                                                            retired, nothing runs; a task without a
                                                            result gets err v (v = ::forked) -
    49  reject st x                            §5.2 a creation of a computation run rejected its
                                                            predecessor x in the basis (a body
                                                            restart's kept prefix, T11): x joins
                                                            the adoption basis -
    50  rerun c                                T27 (§4.1, engine `rerun!`): the host writes
                                                            computation c's implicit rerun source;
                                                            an idle c is invalidated, a live one is
                                                            due again (`restart`) and marks from c
                                                            (spindel.engine `t27-rerun`) -
    51  inherit z                              §8.1/§8.2 (internal): the first state of a derived
                                                            world (fork, fork effect, instance). The
                                                            own publications start empty (inherited
                                                            savepoints are dormant, not root 6) and the
                                                            pending activation is z (root 5; 0 for a
                                                            fork); Rule R follows, as after every item
                                                            (the engine's `inherited-savepoints!` at the
                                                            child's first turn). Refused once released
                                                            (spindel.engine `t-inherit`) -
  A stream is created by T1 (`create-source(-top)` with kind `sk-stream`, spindel.engine), which
  also allocates its first tail link (id = the stream's + 1).
  Indices 0-24 are unchanged; later items get the next indices.

  Outcome {world accepted}. Refusal = (input world, false). Validity tokens (§2, V#5) have
  one check per kind: `run-tok-ok` (run with that stamp exists, slice, mode normal or
  unwinding with a head finalizer), `fire-tok-ok` (edge exists and is armed), `res-tok-ok`
  (resource row exists); `item-token-ok` picks the item's (true for host operations without
  a token). An invalid token is a refusal: world unchanged (L4).

  Body effects (T1, T7, T17) advance the run's `effect-index` by one; `at` of what they
  create is the index before the effect. Z#55: `arm` (T17 and its park, spindel.engine) is one
  effect; `arm-raw` adds the resource only, the park advances the index.

  Theorems (kernel-checked when the namespace loads):
    tN-inv     well-formed w -> well-formed (:world (tN w ...)), for every transition, with no
               further precondition (the transitions check what they need: e.g. T7 checks that
               the creditor computation and the debtor source exist, so `edge-ok-in` holds)
    tN-refuse  (:accepted o) = false -> (:world o) = w
    tN-l4      token check false -> (:world o) = w   (t7, t9, t18; t15 in rule, t17 in engine)
  and per helper: well-formed-fire-edge (T9 on any edge), well-formed-write-raw, well-formed-ack-raw, ...
  The same three statements for every item are engine's well-formed-transition, transition-refuse
  and transition-l4.
  The primitive edit lemmas they compose are in spindel.edits (appended section).

  Modelled semantics and readings (see also the report's ambiguity list):
  - T1: kinds signal..semaphore (rerun sources are implicit, not created by T1); a new
    source has version 0, open, handles 1 (the creator's handle); inside a computation run
    the owner is the computation and the creation is recorded in its basis with at.
  - T2: version += 1, state := v (deltas are not modelled, A#1); every dep and observe edge
    on x fires (T9); the creditors of the ARMED dep edges on x (Z#59: a fired edge starts no
    marking) and every computation reachable from them through reversed dep edges (any phase)
    are computed with spindel.reach's worklist (`dirty-run`), and every dep edge whose
    debtor is among them is marked (`mark-edge`, exact pending).
  - T7: only signals and cells are trackable. Inside a computation: a new dep edge at
    at = effect-index with baseline = current (state, version); cont = k unless the run
    holds finalizers or resources (§2); an adoption baseline for (at, x) is consumed. Inside
    a task: snapshot read, no edge (only effect-index advances). Otherwise refuse.
  - T7 re-reading a site: when the computation already has a dep edge at (at, x) (a prefix
    edge kept by T11, or E re-armed with its old baseline on restart, Z#22) it is reused
    (re-armed, baseline and seen advance to the current state); no fresh id is used then.
  - Edge `seen : Nat?` (Z#15) is the pair (has-seen, seen); none = (false, 0). Dep edges set
    it to the version they consumed (track read, delivery), which is the validity version of
    Z#24.
  - T8: observe (spindel.engine's `t8-observe`, which first validates an idle computation)
    registers an observe edge (`observe-edge`: creditor host = 0, phase armed) after `edge-ok-in`
    (the debtor exists). Z#15: when d can be read at once (`observe-ready`: a source other than
    an open, undelivered deferred or link; a completed task; a live computation) it is delivered
    at once (seen := version); otherwise seen = none. unobserve removes an observe edge.
  - T9 (`fire-edge`): only an armed edge fires. dep: if it is a member of an activation of
    the creditor's current run and the debtor is available (I13: a computation only while
    live) it is delivered (re-armed with the debtor's current baseline, seen := its version,
    slot filled), otherwise an invalidation (edge fired, creditor epoch += 1, once per fired
    edge). wait: fired, and its activation's slot is filled if the activation's run is
    current. observe: delivered when seen = none or seen < version (seen := version); stays
    armed (persistent). Slots (Z#7): `members` is a list of (edge, slot index); a fire fills
    every index listed with the edge and removes those entries (`act-fill`); `one`/`all`
    resume when remaining = 0, `any` on the first fill, `all` on its first err slot (Z#61
    fail-fast: `fill-fails`, the filled row has remaining 0) (`resume`: the activation and
    every edge it is the creditor of are removed, i.e. its wait members including the losers;
    run act := active). The loser tasks of a resolved `any`, and of an `all` that failed
    fast, are cancelled by spindel.engine (it needs the cascade). TODO: savepoint edges
    (`fire-savepoint-todo`, layer 2).
  - T13: `retirable` = act done, no slice, no finalizers, no resources. The retirement (the
    run row and cleanup[R] go, the run scope closes by the T16 cascade, Z#18) is
    spindel.rule's `t13-retire`.
  - T15 (Z#6, spindel.rule's `t15-resource-ack`): refused while an edge has Z as debtor
    (`ack-tok-ok`); removes Z from res, from its run's resources and its cleanup rows
    (`ack-raw`), then T13.
  - T17 (Z#55, the item lives in spindel.engine): `arm-raw` adds a new armed resource owned by
    the run with at = effect-index to the run's resources (no index step); engine's `arm-park` then
    parks the run on a `one` activation over the resource's wait edge (take-park), advancing the
    index once.
  - T18: only an armed resource fires (once); phase := fired; every armed wait edge whose
    debtor is z fires (T9) (Z#6: edges-ref-ok admits a resource debtor for wait edges).
  - T19: handles -= 1 on the computation/task/source/publication with that id (searched
    in that order); handles = 0 or no row refuses.
  - T20 (Z#16): `pins` is a multiset (the count of x is its multiplicity, `pin-count`; a row
    is a root while it occurs, `pin-count-pos`); pin adds one occurrence of a computation or
    source id; unpin removes one and is refused at count 0."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer [reach-run reach-mem]]
            [spindel.retain :refer [opt-test]]))

(a/load-init!)

;; ===========================================================================
;; Part A. Outcome, items, validity tokens
;; ===========================================================================

(a/structure Outcome [] (world World) (accepted Bool))
(a/defn accept [w :- World] Outcome (Outcome.mk w true))
(a/defn refuse [w :- World] Outcome (Outcome.mk w false))

;; One constructor per modelled host/slice operation. `st` = run stamp (body-effect token),
;; `fresh` = the id the engine allocated (must be next-id), `tag`/`val` = a RunResult.
(a/inductive Item []
  (create-source [st Nat] [kind Nat] [v Nat] [fresh Nat])          ; T1 inside a run
  (create-source-top [scope Nat] [kind Nat] [v Nat] [fresh Nat])   ; T1 at top level
  (write [x Nat] [v Nat])                                          ; T2 host write
  (track [st Nat] [x Nat] [k Nat] [fresh Nat])                     ; T7
  (observe [d Nat] [cb Nat] [fresh Nat])                           ; T8
  (unobserve [e Nat])                                              ; T8
  (fire [e Nat] [tag Nat] [val Nat])                               ; T9 (cross-world / external fire)
  (resource-ack [z Nat])                                           ; T15 (+ T13)
  (arm [st Nat] [kind Nat] [k Nat] [fresh Nat])                    ; T17 + park on its wait edge (Z#55)
  (resource-fire [z Nat] [tag Nat] [val Nat])                      ; T18 (+ T9)
  (handle-drop [x Nat])                                            ; T19
  (pin [x Nat])                                                    ; T20
  (unpin [x Nat])                                                  ; T20
  (create-comp [st Nat] [c Nat] [inputs (List Nat)] [body Nat])    ; T3 inside a run
  (create-comp-top [scope Nat] [c Nat] [inputs (List Nat)] [body Nat]) ; T3 at top level
  (spawn [st Nat] [body Nat] [fresh Nat] [inputs (List Nat)] [local Bool])      ; T4 inside a run (§5.2 re-spawn; Z#77 local)
  (spawn-top [scope Nat] [body Nat] [fresh Nat] [inputs (List Nat)] [local Bool]) ; T4 at top level
  (start [c Nat] [fresh Nat])                                      ; T5
  (await [st Nat] [ds (List Nat)] [mode Nat] [k Nat] [fresh Nat] [mine (List Nat)]) ; T6
  (dispatch-comp [c Nat] [fresh Nat])                              ; T11
  (complete [st Nat] [tag Nat] [val Nat] [chg Bool])               ; T12 (chg: the engine recorded :changed)
  (schedule [r Nat])                                               ; scheduling choice (D0)
  (host-await [d Nat] [fresh Nat])                                 ; T22
  (host-unawait [e Nat])                                           ; T22
  (handle-new [x Nat])                                             ; Z#29
  (deliver [x Nat] [v Nat])                                        ; §4.3 deferred (T10)
  (post [x Nat] [v Nat])                                           ; §4.3 mailbox
  (take [st Nat] [x Nat] [k Nat] [fresh Nat])                      ; §4.3 mailbox take / semaphore acquire
  (release [x Nat])                                                ; §4.3 semaphore
  (finalize [r Nat])                                               ; B3/B8 cleanup slice (scheduling)
  (cancel [r Nat])                                                 ; T14 from the host on a task's run
  (release-world)                                                  ; T21
  (open-scope [st Nat] [s Nat])                                    ; T16 open (with-scope)
  (close-scope [s Nat])                                            ; T16 close (with-scope end)
  (detach [k Nat] [s Nat])                                         ; Q10 detach (§5.2)
  (finally-enter [st Nat])                                         ; a finally region opens (B3)
  (finally-exit [st Nat])                                          ; a finally region closes (B3)
  (slice-exit [r Nat])                                             ; a cancelled run's slice returns (Z#35)
  (create-link [st Nat] [l Nat])                                   ; C0 create-link in a run (pull head)
  (create-link-top [scope Nat] [l Nat])                            ; C0 create-link on the host
  (link-demand [l Nat] [k Nat])                                    ; C0 demand starts the realizer task k
  (link-realize [l Nat] [tag Nat] [v Nat] [n Nat])                 ; C0 the realizer's completion realizes l
  (append [x Nat] [v Nat] [t Nat])                                 ; C0 stream append (new tail t)
  (close [x Nat] [tag Nat] [v Nat])                                ; C0 stream close (end 0 / error 2)
  (finally-leave [st Nat])                                         ; C1 a finally clause ends (B8)
  (own [s Nat] [m Nat])                                            ; C1c B: the owned-fork count ([:fork r c])
  (owned-done [s Nat] [c Nat])                                     ; C1c B: [:owned-done s c]
  (drain [ids (List Nat)])                                         ; C1c B: [:normalize] (W-NORMALIZE)
  (retire-local [v Nat])                                           ; Z#77 T28: [:retire-local] (internal)
  (reject [st Nat] [x Nat])                                        ; §5.2: a rejected basis predecessor joins the adoption basis
  (rerun [c Nat])                                                  ; T27: the host writes computation c's rerun source
  (inherit [z Nat])                                                ; §8.1/§8.2: a derived world's first state (internal)
  (router-create [st Nat] [x Nat])                                 ; §4.3 pub in a run (R = x)
  (router-create-top [scope Nat] [x Nat])                          ; §4.3 pub on the host
  (router-sealed [scope Nat] [x Nat] [v Nat])                      ; §4.3 pub queued behind a seal (failed v)
  (router-sub [st Nat] [x Nat] [d Nat] [dec Nat] [v Nat] [a Nat])  ; §4.3 sub (st 0 on the host; dec 0/1/2/3)
  (router-serve [x Nat] [d Nat] [s Nat] [v Nat])                   ; §4.3 the worker serves reply d from stream s
  (router-stage [x Nat] [tag Nat] [v Nat])                         ; §4.3 the worker's tagged outcome
  (router-ev [x Nat] [as (List Nat)]))                             ; evidence: the aliases x's obligation delivers

;; ---- validity tokens (§2, V#5): one check per token kind

(a/defn run-stamp [r :- RunRow] Nat (:stamp r))
(a/defn fins-empty [fs :- (List Finalizer)] Bool (match fs nil true (cons h t) false))
(a/defn nats-empty [xs :- (List Nat)] Bool (match xs nil true (cons h t) false))

;; R.slice, and mode normal, or mode unwinding with a head finalizer (the slice that runs is
;; then the head finalizer's: the model does not track which code a slice executes).
(a/defn run-valid [r :- RunRow] Bool
  (Bool.and (:slice r)
            (Bool.or (Nat.beq (:mode r) mode-normal)
                     (Bool.and (Nat.beq (:mode r) mode-unwinding) (Bool.not (fins-empty (:finalizers r)))))))

;; body effect / completion token: the run with that stamp, if the token is valid
(a/defn tok-run [w :- World, st :- Nat] (Option RunRow)
  (match (tbl-find run-stamp st (:runs w))
    none (Option.none RunRow)
    (some r) (if (run-valid r) (Option.some RunRow r) (Option.none RunRow))))
(a/defn run-tok-ok [w :- World, st :- Nat] Bool
  (match (tok-run w st) none false (some r) true))
;; fire token: the edge exists and is armed
(a/defn fire-tok-ok [w :- World, x :- Nat] Bool
  (match (edge-find w x) none false (some e) (Nat.beq (:phase e) ph-armed)))
;; resource fire / acknowledgement token: the resource row exists
(a/defn res-tok-ok [w :- World, z :- Nat] Bool (resource-has w z))

;; ===========================================================================
;; Part B. Row updates (each keeps the row id; the lemmas say which fields it keeps)
;; ===========================================================================

(a/defn run-tick [r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) (:act r) (:mode r) (:slice r)
             (+ (:effect-index r) 1) (:finalizers r) (:resources r)))
;; Z#55: arming adds the resource; the effect's index step is the park's (engine `arm-park`)
(a/defn run-arm [z :- Nat, r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) (:act r) (:mode r) (:slice r)
             (:effect-index r) (:finalizers r) (List.cons Nat z (:resources r))))
(a/defn run-unres [z :- Nat, r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) (:act r) (:mode r) (:slice r)
             (:effect-index r) (:finalizers r) (nat-del z (:resources r))))
(a/defn run-set-act [n :- Nat, r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) n (:mode r) (:slice r)
             (:effect-index r) (:finalizers r) (:resources r)))
;; Z#50: a fill wakes its run only when the run is parked (a done run stays done)
(a/defn wake-act [n :- Nat] Nat (if (Nat.beq n act-parked) act-active n))
(a/defn run-wake [r :- RunRow] RunRow
  (RunRow.mk (:id r) (:of r) (:stamp r) (:epoch r) (:scope r) (wake-act (:act r)) (:mode r) (:slice r)
             (:effect-index r) (:finalizers r) (:resources r)))

(a/defn comp-add-basis [b :- Created, c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c)
              (List.cons Created b (:basis c)) (:adopt-basis c) (:adopt-baselines c) (:handles c) (:tomb c) (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))
(a/defn adopt-other [site :- Nat, x :- Nat, b :- AdoptBase] Bool
  (Bool.not (Bool.and (Nat.beq (:site b) site) (Nat.beq (:source b) x))))
(a/defn prefix-read-other [site :- Nat, d :- Nat, p :- PrefixRead] Bool
  (Bool.not (Bool.and (Nat.beq site (:site p)) (Nat.beq d (:debtor p)))))
(a/defn comp-consume-adopt [site :- Nat, x :- Nat, c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c)
              (:basis c) (:adopt-basis c) (tbl-filter (adopt-other site x) (:adopt-baselines c)) (:handles c) (:tomb c) (:restart c)
              (:prefix-creations c) (tbl-filter (prefix-read-other site x) (:prefix-reads c)) (:started c)))
(a/defn comp-inc-epoch [c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (+ (:epoch c) 1) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c)
              (:basis c) (:adopt-basis c) (:adopt-baselines c) (:handles c) (:tomb c) (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))
;; T27 (§4.1, the host write to a computation's rerun source): a live computation must re-run
;; (`restart`); an idle one loses its validity entries, replaced by the sentinel whose debtor 0 names no
;; computation (so it never validates). The sentinel's model-only I14 witness is (stamp n, crank 0) with
;; n the allocator, above every recorded entry (spindel.inv.i14).
(a/defn comp-set-restart [c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c)
              (:basis c) (:adopt-basis c) (:adopt-baselines c) (:handles c) (:tomb c) true
              (:prefix-creations c) (:prefix-reads c) (:started c)))
(a/defn comp-invalidate-row [n :- Nat, c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c)
              (List.cons Valid (Valid.mk 0 0 n 0 0) (List.nil Valid))
              (:basis c) (:adopt-basis c) (:adopt-baselines c) (:handles c) (:tomb c) (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))
(a/defn comp-dec-handles [c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c) (:validity c)
              (:basis c) (:adopt-basis c) (:adopt-baselines c) (- (:handles c) 1) (:tomb c) (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))

(a/defn source-write [v :- Nat, s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) v (+ (:version s) 1) (:open s) (:handles s) (:queue s)
                (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
(a/defn source-dec-handles [s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (:version s) (:open s) (- (:handles s) 1) (:queue s)
                (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
(a/defn task-dec-handles [t :- TaskRow] TaskRow
  (TaskRow.mk (:id t) (:owner t) (:run t) (:result t) (- (:handles t) 1) (:inputs t) (:local t)))
(a/defn pub-dec-handles [p :- PubRow] PubRow
  (PubRow.mk (:id p) (:edge p) (:basis p) (- (:handles p) 1)))
(a/defn scope-close [s :- ScopeRow] ScopeRow (ScopeRow.mk (:id s) (:parent s) (:kind s) false))
(a/defn res-set-phase [p :- Nat, z :- ResRow] ResRow
  (ResRow.mk (:id z) (:owner z) (:kind z) (:at z) p))
(a/defn cleanup-drop [z :- Nat, c :- CleanupRow] CleanupRow (CleanupRow.mk (:run c) (nat-del z (:rows c))))

;; Z#15: `seen : Nat?` is the pair (has-seen, seen); none = (false, 0)
(a/defn edge-set-phase [p :- Nat, e :- EdgeRow] EdgeRow
  (EdgeRow.mk (:id e) (:kind e) (:creditor e) (:debtor e) (:cont e) (:at e) p
              (:marked e) (:has-seen e) (:seen e) (:has-base e) (:base-value e) (:base-version e) (:send-code e)))
;; a delivered dep edge returns to armed with its new baseline (§4.2); it consumed version
;; `ver`, which is its `seen` (Z#24)
(a/defn edge-rearm [v :- Nat, ver :- Nat, e :- EdgeRow] EdgeRow
  (EdgeRow.mk (:id e) (:kind e) (:creditor e) (:debtor e) (:cont e) (:at e) ph-armed
              (:marked e) true ver true v ver (:send-code e)))
(a/defn edge-set-seen [n :- Nat, e :- EdgeRow] EdgeRow
  (EdgeRow.mk (:id e) (:kind e) (:creditor e) (:debtor e) (:cont e) (:at e) (:phase e)
              (:marked e) true n (:has-base e) (:base-value e) (:base-version e) (:send-code e)))

;; ---- activation slots (Z#7): a fire of edge x fills every slot index listed with x
(a/defn slot-set [k :- Nat, i :- Nat, v :- RunResult, xs :- (List RunResult)] (List RunResult)
  (match xs nil (List.nil RunResult)
         (cons h t) (List.cons RunResult (if (Nat.beq k i) v h) (slot-set (+ k 1) i v t))))
(a/defn slots-fill [x :- Nat, v :- RunResult, ms :- (List Member), sl :- (List RunResult)] (List RunResult)
  (match ms nil sl
         (cons h t) (slots-fill x v t (if (Nat.beq (:edge h) x) (slot-set 0 (:idx h) v sl) sl))))
(a/defn mem-is [x :- Nat, m :- Member] Bool (Nat.beq (:edge m) x))
(a/defn mem-other [x :- Nat, m :- Member] Bool (Bool.not (Nat.beq (:edge m) x)))
;; Z#61 (spec T6): an `all` activation fails fast: an err filled into it ends the wait
(a/defn fill-fails [v :- RunResult, a :- ActRow] Bool
  (Bool.and (Nat.beq (:mode a) am-all) (Nat.beq (:tag v) res-err)))
;; fill: the slots of x's entries get v, the entries go (unfilled members only, X#4), remaining
;; drops by the number of entries; a failing fill of an `all` leaves nothing to wait for
;; (remaining 0, the engine's A-WINNER: `act-done?` is remaining = 0 or a winner)
(a/defn act-fill [x :- Nat, v :- RunResult, a :- ActRow] ActRow
  (ActRow.mk (:id a) (:run a) (:mode a) (tbl-filter (mem-other x) (:members a))
             (slots-fill x v (:members a) (:slots a))
             (if (fill-fails v a) 0 (- (:remaining a) (tbl-count (mem-is x) (:members a)))) (:cont a) (:spawned a)))

;; ===========================================================================
;; Part C. T9 fire (and the resume of a `one` activation)
;; ===========================================================================

;; the current state and version of a debtor (source or computation; 0 otherwise)
(a/defn deb-value [w :- World, d :- Nat] Nat
  (match (source-find w d)
    none (match (comp-find w d) none 0 (some c) (:val (:result c)))
    (some s) (:state s)))
(a/defn deb-version [w :- World, d :- Nat] Nat
  (match (source-find w d)
    none (match (comp-find w d) none 0 (some c) (:version c))
    (some s) (:version s)))

;; run rid exists and is current: a task run, or a computation run with R.epoch = C.epoch
(a/defn run-current [w :- World, rid :- Nat] Bool
  (match (run-find w rid)
    none false
    (some r) (match (comp-find w (:of r)) none true (some c) (Nat.beq (:epoch r) (:epoch c)))))
;; ... and is a run of computation c
(a/defn run-current-of [w :- World, rid :- Nat, c :- Nat] Bool
  (match (run-find w rid)
    none false
    (some r) (Bool.and (Nat.beq (:of r) c) (run-current w rid))))

;; the activation that has edge x among its unfilled members
(a/defn act-with-member [x :- Nat, as :- (List ActRow)] (Option ActRow)
  (match as nil (Option.none ActRow)
         (cons h t) (if (mem-has x (:members h)) (Option.some ActRow h) (act-with-member x t))))

;; derived status (§2): live = not idle, done-epoch = epoch, pending = 0
(a/defn comp-live [c :- CompRow] Bool
  (Bool.and (Bool.not (:idle c)) (Bool.and (Nat.beq (:done-epoch c) (:epoch c)) (Nat.beq (:pending c) 0))))
;; I13: a slot is filled from a computation only while it is live; other debtors always
(a/defn deb-avail [w :- World, d :- Nat] Bool
  (match (comp-find w d) none true (some c) (comp-live c)))
;; Z#53: the model's error code for ::closed, the reserved Nat 2 (::cancelled = 1, rule.clj
;; `cancelled-code`; the engine's opaque values start at 3)
(a/defn closed-code [] Nat 2)
;; a source delivered once (§4.3): a deferred, or a link (C0: deferred-like for finality/awaiting)
(a/defn once-kind [k :- Nat] Bool (Bool.or (Nat.beq k sk-deferred) (Nat.beq k sk-link)))
;; a source without a value (Z#53): a mailbox, a semaphore, an undelivered deferred or link
(a/defn source-valueless [s :- SourceRow] Bool
  (Bool.or (Nat.beq (:kind s) sk-mailbox)
   (Bool.or (Nat.beq (:kind s) sk-semaphore)
            (Bool.and (once-kind (:kind s)) (Nat.beq (:version s) 0)))))
;; what a source delivers: its state as ok; once closed (final), a source without a value gives
;; err ::closed (Z#53); a link realized with an error (C0) gives err (its state)
(a/defn source-result [s :- SourceRow] RunResult
  (if (:fail s) (RunResult.mk res-err (:state s))
      (if (Bool.and (Bool.not (:open s)) (source-valueless s))
          (RunResult.mk res-err closed-code)
          (RunResult.mk res-ok (:state s)))))
;; the result a debtor delivers: a computation's or task's result, a source's `source-result`
(a/defn deb-result [w :- World, d :- Nat] RunResult
  (match (comp-find w d)
    none (match (task-find w d)
           none (match (source-find w d)
                  none (RunResult.mk res-ok (deb-value w d))
                  (some s) (source-result s))
           (some t) (:result t))
    (some c) (:result c)))

;; Resume (T6): the activation is removed with its wait (and savepoint) members, i.e. every
;; edge it is the creditor of; dep members are the computation's and stay. The run becomes
;; active if it is parked (Z#50: otherwise it stays as it is, a done run is never revived);
;; its next slice is a scheduling choice, not modelled here.
(a/defn resume [w :- World, a :- ActRow] World
  (run-upd (drop-act w (:id a)) (:run a) run-wake))

;; Fill the slots of edge x in activation a with v (T6, T9, Z#7). `one`/`all` resume when
;; remaining reaches 0, `any` on its first fill, `all` also on its first err (Z#61: `act-fill`
;; sets remaining to 0); otherwise the activation is updated.
(a/defn act-ready [a :- ActRow] Bool (Bool.or (Nat.beq (:mode a) am-select) (Bool.or (Nat.beq (:mode a) am-any) (Nat.beq (:remaining a) 0))))
(a/defn fill-slot [w :- World, a :- ActRow, x :- Nat, v :- RunResult] World
  (if (act-ready (act-fill x v a)) (resume w a) (act-upd w (:id a) (act-fill x v))))

;; §4.5.3: a dep fire that is not a delivery is an invalidation: epoch step, edge stays fired
(a/defn invalidate [w :- World, e :- EdgeRow] World
  (comp-upd (edge-upd w (:id e) (edge-set-phase ph-fired)) (:creditor e) comp-inc-epoch))

;; D1 final debtors: a closed source, a delivered deferred or realized link (version > 0, §4.3),
;; a completed task; never a computation (Z#32)
(a/defn source-delivered [s :- SourceRow] Bool (Bool.and (once-kind (:kind s)) (Nat.blt 0 (:version s))))
(a/defn deb-final [w :- World, d :- Nat] Bool
  (match (source-find w d)
    none (match (task-find w d)
           none false
           (some t) (Bool.not (Nat.beq (:tag (:result t)) res-none)))
    (some s) (Bool.or (Bool.not (:open s)) (source-delivered s))))

;; §4.2: a delivered dep edge returns to armed with its new baseline, unless its debtor is
;; final; then it is removed (Z#39)
(a/defn dep-consumed [w :- World, e :- EdgeRow] World
  (if (deb-final w (:debtor e))
      (remove-edge w (:id e))
      (edge-upd w (:id e) (edge-rearm (deb-value w (:debtor e)) (deb-version w (:debtor e))))))
(a/defn deliver-dep [w :- World, e :- EdgeRow, a :- ActRow] World
  (fill-slot (dep-consumed w e) a (:id e)
             (deb-result w (:debtor e))))
(a/defn fire-dep [w :- World, e :- EdgeRow] World
  (match (act-with-member (:id e) (:acts w))
    none (invalidate w e)
    (some a) (if (Bool.and (run-current-of w (:run a) (:creditor e)) (deb-avail w (:debtor e)))
                 (deliver-dep w e a)
                 (invalidate w e))))

;; a host wait (creditor 0, T22) is delivered to the host and consumed
(a/defn fire-wait-act [res :- RunResult, w :- World, e :- EdgeRow] World
  (match (act-find w (:creditor e))
    none (edge-upd w (:id e) (edge-set-phase ph-fired))
    (some a) (if (run-current w (:run a))
                 (fill-slot (edge-upd w (:id e) (edge-set-phase ph-fired)) a (:id e) res)
                 (edge-upd w (:id e) (edge-set-phase ph-fired)))))
(a/defn fire-wait [res :- RunResult, w :- World, e :- EdgeRow] World
  (if (Nat.beq (:creditor e) 0) (remove-edge w (:id e)) (fire-wait-act res w e)))

;; observe edges are persistent: a fire delivers (value, version) to the host and sets
;; seen := version; a version <= seen is a no-op (§4.2); seen = none delivers (Z#15)
(a/defn observe-new [e :- EdgeRow, ver :- Nat] Bool (Bool.or (Bool.not (:has-seen e)) (Nat.blt (:seen e) ver)))
(a/defn fire-observe [w :- World, e :- EdgeRow] World
  (if (observe-new e (deb-version w (:debtor e)))
      (edge-upd w (:id e) (edge-set-seen (deb-version w (:debtor e))))
      w))

;; TODO(savepoint, layer 2): fill, resume once, remove the edge, publication keeps its basis.
(a/defn fire-savepoint-todo [w :- World, e :- EdgeRow] World w)

;; T9 fire(E, result). The result is delivered to the resumed continuation (opaque: A#1), so
;; it does not enter the state; it is kept as a parameter for the oracle's trace.
(a/defn fire-edge [res :- RunResult, w :- World, x :- Nat] World
  (match (edge-find w x)
    none w
    (some e) (if (Nat.beq (:phase e) ph-armed)
                 (if (Nat.beq (:kind e) ek-dep) (fire-dep w e)
                     (if (Nat.beq (:kind e) ek-wait) (fire-wait res w e)
                         (if (Nat.beq (:kind e) ek-observe) (fire-observe w e)
                             (fire-savepoint-todo w e))))
                 w)))

;; ===========================================================================
;; Part D. Transitions
;; ===========================================================================

;; ---- T1 create-source: the parts, and the top-level form for the kinds without a stream
;; (spindel.engine's `t1-create-source` and `t1-create-source-top` are the transitions)

(a/defn source-kind-ok [kind :- Nat] Bool (Nat.ble kind sk-semaphore))
(a/defn in-comp [w :- World, r :- RunRow] Bool (comp-has w (:of r)))
;; §5.2: inside a computation run the owner is the computation, inside a task run its run scope
(a/defn source-owner [w :- World, r :- RunRow] Nat (if (in-comp w r) (:of r) (:scope r)))
(a/defn new-source [id :- Nat, owner :- Nat, kind :- Nat, v :- Nat] SourceRow
  (SourceRow.mk id owner kind v 0 true 1 (List.nil Nat) 0 0 0 false v))
;; §5.2: a computation run records the creation in its basis, with at = effect-index
(a/defn record-basis [w :- World, r :- RunRow, id :- Nat] World
  (if (in-comp w r) (comp-upd w (:of r) (comp-add-basis (Created.mk id (:effect-index r)))) w))

(a/defn scope-open-at [w :- World, s :- Nat] Bool
  (match (scope-find w s) none false (some sc) (:open sc)))

(a/defn t1-create-nonstream-top [w :- World, scope :- Nat, kind :- Nat, v :- Nat, fresh :- Nat] Outcome
  (if (Bool.and (Bool.and (Nat.beq fresh (:next-id w)) (source-kind-ok kind)) (scope-open-at w scope))
      (accept (bump (source-ins w (new-source (:next-id w) scope kind v))))
      (refuse w)))

;; ---- T2 write (signals and cells)

(a/defn writable [s :- SourceRow] Bool
  (Bool.and (:open s) (Bool.or (Nat.beq (:kind s) sk-signal) (Nat.beq (:kind s) sk-cell))))

;; ids of the dep and observe edges whose debtor is d (the edges a write to d fires)
(a/defn edges-onto [d :- Nat, es :- (List EdgeRow)] (List Nat)
  (match es nil (List.nil Nat)
         (cons h t) (if (Bool.and (Nat.beq (:debtor h) d)
                                  (Bool.or (Nat.beq (:kind h) ek-dep) (Nat.beq (:kind h) ek-observe)))
                        (List.cons Nat (:id h) (edges-onto d t))
                        (edges-onto d t))))

;; creditors of the dep edges on d: the reverse dep graph, as a successor function for reach
(a/defn dep-creditors [es :- (List EdgeRow), d :- Nat] (List Nat)
  (match es nil (List.nil Nat)
         (cons h t) (if (Bool.and (Nat.beq (:debtor h) d) (Nat.beq (:kind h) ek-dep))
                        (List.cons Nat (:creditor h) (dep-creditors t d))
                        (dep-creditors t d))))

(a/defn edge-count [es :- (List EdgeRow)] Nat
  (match es nil 0 (cons h t) (+ (edge-count t) 1)))

;; creditors of the ARMED dep edges on d: the computations a write to d invalidates (Z#59)
(a/defn armed-creditors [es :- (List EdgeRow), d :- Nat] (List Nat)
  (match es nil (List.nil Nat)
         (cons h t) (if (Bool.and (Bool.and (Nat.beq (:debtor h) d) (Nat.beq (:kind h) ek-dep)) (Nat.beq (:phase h) ph-armed))
                        (List.cons Nat (:creditor h) (armed-creditors t d))
                        (armed-creditors t d))))

;; the computations reachable from `roots` through reversed dep edges (any phase), roots included.
;; Fuel 2|E|+1 >= |roots| + sum |succ v| + 1 (each dep edge is one successor entry, the roots are
;; dep creditors), so the worklist converges; the well-formed theorems do not depend on it (tests
;; check `converged`).
(a/defn dirty-from [w :- World, roots :- (List Nat)] ReachResult
  (reach-run (+ (* 2 (edge-count (:edges w))) 1) (dep-creditors (:edges w)) roots))
;; §4.5.1 (Z#59): a write to x marks from the computations whose dep edge on x fires (was armed),
;; then follows their dep out-edges in any phase. A fired edge on x starts no marking.
(a/defn dirty-run [w :- World, x :- Nat] ReachResult (dirty-from w (armed-creditors (:edges w) x)))
(a/defn dirty-set [w :- World, x :- Nat] (List Nat) (:visited (dirty-run w x)))
;; every computation reachable from c through reversed dep edges, any phase (T3's mark-from)
(a/defn cone-set [w :- World, c :- Nat] (List Nat) (:visited (dirty-from w (dep-creditors (:edges w) c))))

;; ids of the dep edges whose debtor is in m: the in-edges from computations being marked
(a/defn mark-targets [m :- (List Nat), es :- (List EdgeRow)] (List Nat)
  (match es nil (List.nil Nat)
         (cons h t) (if (Bool.and (Nat.beq (:kind h) ek-dep) (reach-mem (:debtor h) m))
                        (List.cons Nat (:id h) (mark-targets m t))
                        (mark-targets m t))))

(a/defn write-raw [w :- World, x :- Nat, v :- Nat] World
  (nat-fold mark-edge
            (nat-fold (fire-edge (RunResult.mk res-ok v)) (source-upd w x (source-write v)) (edges-onto x (:edges w)))
            (mark-targets (dirty-set w x) (:edges w))))

(a/defn t2-write [w :- World, x :- Nat, v :- Nat] Outcome
  (match (source-find w x)
    none (refuse w)
    (some s) (if (writable s) (accept (write-raw w x v)) (refuse w))))

;; ---- T7 track

(a/defn trackable [s :- SourceRow] Bool
  (Bool.or (Nat.beq (:kind s) sk-signal) (Nat.beq (:kind s) sk-cell)))
;; §2 re-entrant sites: cont = k only without finalizers and outstanding resources
;; (a track reads one source, like a mode-`one` await)
(a/defn track-cont [r :- RunRow, k :- Nat] Nat
  (if (Bool.and (fins-empty (:finalizers r)) (nats-empty (:resources r))) k cont-restart))
;; §4.4: the baseline is the current state; a first track's delivery is <nil, value, nil>, an
;; adopted site's is <adopted baseline, value>; either way the baseline then is the current state
(a/defn track-edge [r :- RunRow, x :- Nat, s :- SourceRow, k :- Nat] EdgeRow
  (EdgeRow.mk 0 ek-dep (:of r) x (track-cont r k) (:effect-index r) ph-armed false true (:version s)
              true (:state s) (:version s) 0))
;; re-reading a site whose edge exists (a prefix edge kept by T11, or E re-armed with its old
;; baseline on restart, Z#22): the edge is reused; the baseline advances to the current state
(a/defn edge-reread [c :- Nat, s :- SourceRow, e :- EdgeRow] EdgeRow
  (EdgeRow.mk (:id e) (:kind e) (:creditor e) (:debtor e) c (:at e) ph-armed (:marked e) true (:version s)
              true (:state s) (:version s) (:send-code e)))
;; the dep edge of computation c at site `at` on debtor d
(a/defn site-edge-p [c :- Nat, at :- Nat, d :- Nat, e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:kind e) ek-dep)
            (Bool.and (Nat.beq (:creditor e) c) (Bool.and (Nat.beq (:at e) at) (Nat.beq (:debtor e) d)))))
(a/defn site-edge [es :- (List EdgeRow), c :- Nat, at :- Nat, d :- Nat] (Option EdgeRow)
  (match es nil (Option.none EdgeRow)
         (cons h t) (if (site-edge-p c at d h) (Option.some EdgeRow h) (site-edge t c at d))))
(a/defn opt-some [A :- Type :implicit, o :- (Option A)] Bool (match o none false (some r) true))

;; Z#48: on a closed (final) source the read delivers once and the edge is consumed in the same
;; commit (as an await on a final debtor, T6/T10); a new edge's id stays allocated
(a/defn track-fin [s :- SourceRow, y :- Nat, w :- World] World (if (:open s) w (remove-edge w y)))
(a/defn track-new [w :- World, r :- RunRow, x :- Nat, s :- SourceRow, k :- Nat] World
  (comp-upd (track-fin s (:next-id w) (insert-edge-fresh w (track-edge r x s k))) (:of r) (comp-consume-adopt (:effect-index r) x)))
(a/defn track-raw [w :- World, r :- RunRow, x :- Nat, s :- SourceRow, k :- Nat] World
  (run-upd (match (site-edge (:edges w) (:of r) (:effect-index r) x)
             none (track-new w r x s k)
             (some e) (comp-upd (track-fin s (:id e) (edge-upd w (:id e) (edge-reread (track-cont r k) s)))
                                (:of r) (comp-consume-adopt (:effect-index r) x)))
           (:id r) run-tick))

(a/defn track-deliverable [w :- World, r :- RunRow, x :- Nat, fresh :- Nat] Bool
  (Bool.and (run-current w (:id r))
            (Bool.or (Nat.beq fresh (:next-id w)) (opt-some (site-edge (:edges w) (:of r) (:effect-index r) x)))))
(a/defn t7-track [w :- World, st :- Nat, x :- Nat, k :- Nat, fresh :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r)
    (match (source-find w x)
      none (refuse w)
      (some s)
      (if (trackable s)
          (if (comp-has w (:of r))
              (if (track-deliverable w r x fresh)
                  (accept (track-raw w r x s k)) (refuse w))
              (if (task-has w (:of r)) (accept (run-upd w (:id r) run-tick)) (refuse w)))
          (refuse w)))))

;; the id of the edge T7 writes for run r reading source x
(a/defn track-edge-id [w :- World, r :- RunRow, x :- Nat] Nat
  (match (site-edge (:edges w) (:of r) (:effect-index r) x) none (:next-id w) (some e) (:id e)))

;; ---- T8 observe / unobserve

;; T8 observe is spindel.engine's `t8-observe` (it validates an idle computation first); its edge:
;; Z#15: registration delivers at once when d can be read at once (seen := its version): a signal
;; or cell; a deferred or link once delivered or closed (Z#53); a completed task (tasks carry no
;; version: seen := 0); a live computation. The consuming sources (mailbox, semaphore, Z#54) and
;; streams have no observer contract; the engine delivers their raw state once (spec T8), and so
;; does the model. Otherwise seen = none and the first delivery is the settle or the deferred's
;; delivery (d is demanded by the T5/T11 item that follows, reading in the docstring)
(a/defn observe-ready [w :- World, d :- Nat] Bool
  (match (source-find w d)
    none (match (task-find w d)
           none (match (comp-find w d) none false (some c) (comp-live c))
           (some t) (Bool.not (Nat.beq (:tag (:result t)) res-none)))
    (some s) (Bool.or (Bool.not (once-kind (:kind s))) (Bool.or (Bool.not (:open s)) (Nat.blt 0 (:version s))))))
(a/defn observe-edge [w :- World, d :- Nat, cb :- Nat] EdgeRow
  (EdgeRow.mk 0 ek-observe 0 d cb 0 ph-armed false (observe-ready w d) (if (observe-ready w d) (deb-version w d) 0)
              false 0 0 0))

(a/defn t8-unobserve [w :- World, x :- Nat] Outcome
  (match (edge-find w x)
    none (refuse w)
    (some e) (if (Nat.beq (:kind e) ek-observe) (accept (remove-edge w x)) (refuse w))))

;; ---- T9 fire as an item (an external / cross-world fire carrying the edge id)

(a/defn coherent-wait-fire [w :- World, e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:kind e) ek-wait))
    (match (comp-find w (:debtor e)) none true (some c) (comp-live c))))

(a/defn t9-fire-ok [w :- World, x :- Nat] Bool
  (Bool.and (fire-tok-ok w x) (opt-test (coherent-wait-fire w) (edge-find w x))))

(a/defn t9-fire [w :- World, x :- Nat, tag :- Nat, v :- Nat] Outcome
  (if (t9-fire-ok w x) (accept (fire-edge (RunResult.mk tag v) w x)) (refuse w)))

;; ---- T13's predicate and T15's edit (the transitions are spindel.rule's `t13-retire` and
;; `t15-resource-ack`: the Z#18 retirement with the T16 cascade)

(a/defn retirable [r :- RunRow] Bool
  (Bool.and (Nat.beq (:act r) act-done)
            (Bool.and (Bool.not (:slice r))
                      (Bool.and (fins-empty (:finalizers r)) (nats-empty (:resources r))))))

;; remove Z from res, from its run's resources and from its run's cleanup rows
(a/defn ack-raw [w :- World, z :- Nat, owner :- Nat] World
  (cleanup-upd (run-upd (resource-del w z) owner (run-unres z)) owner (cleanup-drop z)))

;; T15 (Z#6): the acknowledgement token needs the resource row and no edge with Z as debtor
(a/defn ack-tok-ok [w :- World, z :- Nat] Bool
  (Bool.and (resource-has w z) (tbl-all (no-debtor z) (:edges w))))

;; ---- T17 arm (Z#55): the resource part; the item (resource, activation, wait edge, park) is
;; spindel.engine's `t17-arm`

(a/defn res-kind-ok [kind :- Nat] Bool (Nat.ble kind rk-op))
(a/defn arm-raw [w :- World, r :- RunRow, kind :- Nat] World
  (run-upd (bump (resource-ins w (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed)))
           (:id r) (run-arm (:next-id w))))

;; ---- T18 resource-fire

;; ids of the wait edges parked on resource z
(a/defn waits-on [z :- Nat, es :- (List EdgeRow)] (List Nat)
  (match es nil (List.nil Nat)
         (cons h t) (if (Bool.and (Nat.beq (:debtor h) z) (Nat.beq (:kind h) ek-wait))
                        (List.cons Nat (:id h) (waits-on z t))
                        (waits-on z t))))

(a/defn t18-resource-fire [w :- World, z :- Nat, tag :- Nat, v :- Nat] Outcome
  (match (resource-find w z)
    none (refuse w)
    (some zr) (if (Nat.beq (:phase zr) rp-armed)
                  (accept (nat-fold (fire-edge (RunResult.mk tag v)) (resource-upd w z (res-set-phase rp-fired))
                                    (waits-on z (:edges w))))
                  (refuse w))))

;; ---- T19 handle-drop (only the counter; the §3.4 consequences are Rule R's)
;; The handle names a computation, task, source or publication; handles = 0 refuses.

;; a router's allowance (§4.3: dropping the last `Router` ends its generation)
(a/defn router-dec-handles [x :- RouterRow] RouterRow
  (RouterRow.mk (:id x) (:state x) (:ctl x) (:streams x) (:pending x) (:t x) (:worker x) (:scope x)
                (:staged x) (:staged-val x) (- (:handles x) 1)))
(a/defn drop-router-handle [w :- World, x :- Nat] Outcome
  (match (router-find w x)
    none (refuse w)
    (some r) (if (Nat.blt 0 (:handles r)) (accept (router-upd w x router-dec-handles)) (refuse w))))
(a/defn drop-pub-handle [w :- World, x :- Nat] Outcome
  (match (pub-find w x)
    none (drop-router-handle w x)
    (some p) (if (Nat.blt 0 (:handles p)) (accept (pub-upd w x pub-dec-handles)) (refuse w))))
(a/defn drop-source-handle [w :- World, x :- Nat] Outcome
  (match (source-find w x)
    none (drop-pub-handle w x)
    (some s) (if (Nat.blt 0 (:handles s)) (accept (source-upd w x source-dec-handles)) (refuse w))))
(a/defn drop-task-handle [w :- World, x :- Nat] Outcome
  (match (task-find w x)
    none (drop-source-handle w x)
    (some t) (if (Nat.blt 0 (:handles t)) (accept (task-upd w x task-dec-handles)) (refuse w))))
(a/defn t19-handle-drop [w :- World, x :- Nat] Outcome
  (match (comp-find w x)
    none (drop-task-handle w x)
    (some c) (if (Nat.blt 0 (:handles c)) (accept (comp-upd w x comp-dec-handles)) (refuse w))))

;; ---- T20 pin / unpin (Z#16: pins : id -> count, encoded as a multiset: the count of x is its
;; multiplicity in `pins`, `pin-count`; a row is a root while it occurs, i.e. count > 0)

(a/defn nat-eq-to [x :- Nat, y :- Nat] Bool (Nat.beq y x))
(a/defn pin-count [x :- Nat, ps :- (List Nat)] Nat (tbl-count (nat-eq-to x) ps))
;; remove one occurrence
(a/defn nat-del1 [x :- Nat, xs :- (List Nat)] (List Nat)
  (match xs nil (List.nil Nat) (cons h t) (if (Nat.beq h x) t (List.cons Nat h (nat-del1 x t)))))

;; a pin names a computation, a source or a task (engine `kind-ok?` :pin; a pinned task keeps
;; its row as a root, like any pin)
(a/defn pin-target [w :- World, x :- Nat] Bool
  (Bool.or (comp-has w x) (Bool.or (source-has w x) (task-has w x))))
(a/defn t20-pin [w :- World, x :- Nat] Outcome
  (if (pin-target w x)
      (accept (set-pins w (List.cons Nat x (:pins w))))
      (refuse w)))

;; an unpin at count 0 is refused (Z#16)
(a/defn t20-unpin [w :- World, x :- Nat] Outcome
  (if (nat-mem x (:pins w)) (accept (set-pins w (nat-del1 x (:pins w)))) (refuse w)))

;; ===========================================================================
;; Part E. The item's validity token
;; ===========================================================================

;; the item's validity token (§2), true for host operations that carry none; the step that
;; routes the items is spindel.engine's `transition`
(a/defn item-token-ok [w :- World, it :- Item] Bool
  (match it
    (create-source st kind v fresh) (run-tok-ok w st)
    (create-source-top scope kind v fresh) true
    (write x v) true
    (track st x k fresh) (run-tok-ok w st)
    (observe d cb fresh) true
    (unobserve e) true
    (fire e tag val) (fire-tok-ok w e)
    (resource-ack z) (ack-tok-ok w z)
    (arm st kind k fresh) (run-tok-ok w st)
    (resource-fire z tag val) (res-tok-ok w z)
    (handle-drop x) true
    (pin x) true
    (unpin x) true
    (create-comp st c i b) (run-tok-ok w st)
    (create-comp-top sc c i b) true
    (spawn st b fresh ins loc) (run-tok-ok w st)
    (spawn-top sc b fresh ins loc) true
    (start c fresh) true
    (await st ds m k fresh mine) (run-tok-ok w st)
    (dispatch-comp c fresh) true
    (complete st tag val chg) (run-tok-ok w st)
    (schedule r) true
    (host-await d fresh) true
    (host-unawait e) true
    (handle-new x) true
    (deliver x v) true
    (post x v) true
    (take st x k fresh) (run-tok-ok w st)
    (release x) true
    (finalize r) true
    (cancel r) true
    (release-world) true
    (open-scope st s) (run-tok-ok w st)
    (close-scope s) true
    (detach k s) true
    (finally-enter st) (run-tok-ok w st)
    (finally-exit st) (run-tok-ok w st)
    (slice-exit r) true
    (create-link st l) (run-tok-ok w st)
    (create-link-top sc l) true
    (link-demand l k) true
    (link-realize l tag v n) true
    (append x v t) true
    (close x tag v) true
    (finally-leave st) (run-tok-ok w st)
    (own s m) true
    (owned-done s c) true
    (drain ids) true
    (retire-local v) true
    (reject st x) (run-tok-ok w st)
    (rerun c) true
    (inherit z) true
    (router-create st x) (run-tok-ok w st)
    (router-create-top sc x) true
    (router-sealed sc x v) true
    (router-sub st x d dec v a) (if (Nat.beq st 0) true (run-tok-ok w st))
    (router-serve x d s v) true
    (router-stage x tag v) true
    (router-ev x as) true))
