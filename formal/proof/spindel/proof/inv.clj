(ns ^:ansatz/lean spindel.proof.inv
  "Layer-1 safety invariants of spec v1.5.1 §6 over the model's step `world-step`
  (spindel.engine), kernel-checked (Init only).

  Part A: one executable Bool predicate per invariant (the tripwire the random drivers and the
  oracle run after every commit; names `inv-iN-*`). The predicates are the ones that HOLD on the
  model; the spec's literal readings that the model falsifies are kept as `lit-*` predicates
  and their counterexamples are tests (test/spindel/inv_test.clj, notes/history/PLAN.md findings).
  Part B: I13 as transition guards (A#5) and L1 as the corollary of I3 (A#3).
  Part C: I10's D0 half (`inv-i10-slice`) preserved by every step.
  Part D: I9 (an unwinding run has no activation) preserved by every step.
  Part E: I5's wait half (no wait edge without its activation) from I2 (well-formed).

  Proof architecture (Parts C, D): one lemma per World function on the path of `world-step`
  (`sl-<f>` for I10, `s9-<f>` for I9), mirroring the well-formed proofs of step/rule/engine: a
  frame lemma (rfl) per primitive edit of a table the predicate does not read, a specific lemma
  per edit of the tables it reads, and the composites by their case structure. The `s9-` chain
  was generated from the `sl-` chain by renaming (scratch script; only the edits of runs and
  acts needed new proofs), so a further invariant costs its primitive lemmas plus the composites
  where it is not preserved edit by edit (I9: `s9-cancel-acts`, T14 sets `unwinding` and removes
  the run's activations in one transition).

  Theorems:
    i13-fire-dep-live, i13-fire-dep-stale, i13-fire-wait-stale, i13-complete-stale,
    i13-complete-raw-stale      I13 as guards of T9 (delivery) and T12 (result)
    step-l1, step-l1-comp, step-l1-run   L1: after an accepted step a row outside live is in a
                                cleanup entry, admitted or in storage; a computation outside live is
                                idle or a tombstone (C1 Q6), a run outside live is done (honest flags of step-i3/-i4)
    step-i10-slice              inv-i10-slice w -> inv-i10-slice (world-step w it) (no hypothesis)
    i10-slice-count, step-d0    with unique run ids: at most one run holds the slice
    step-i9                     well-formed w, inv-i9 w -> inv-i9 (world-step w it)
    step-i5-wait                well-formed w, rule-r-safe -> every wait edge has its activation

  Readings (the literal `lit-*` predicates were falsified by the counterexamples of
  test/spindel/inv_test.clj; the alignment pass, spec Z#38-Z#42, resolved every one, and
  the literal readings now run as a second tripwire in the random drivers and in the oracle):
    I1   scopes: non-root -> parent 0 (Z#26 computation run scope), existing, or the scope is
         held by a cleanup entry (the literal `lit-i1-scope` without the exemption holds since
         Z#52: cleanup retains the CURRENT parent chain, inv_test literal-i1-reparent-resolved, and
         is proved through the step in spindel.inv.i1-scopes, `step-lit-i1-scope-total`); tasks: owner 0 (detached) or an existing
         scope/computation; resources: an existing run; sources: detached (owner 0) and
         closed, or an existing scope/computation owner; computations (Z#23): owner 0 or
         existing; runs: the entity (computation or task) exists, and so does the run scope.
    I5   a wait edge's creditor is the host (0) or an existing activation; an observe edge's
         `seen` never exceeds its debtor's version. Literal `lit-i5-dep-final` (no armed dep
         edge on a final debtor): T14 makes a cancelled task final and fires its dep creditors
         (Z#39), T9/T11 remove a consumed edge on a final debtor, T7 on a closed source consumes
         its edge in the same commit (Z#48).
    I7   an idle computation: no run, no adoption basis/baselines, no dep edge as creditor,
         pending 0. Literal `lit-i7-basis` (empty basis): T1 is refused in a cleanup slice (Z#40).
    I8   only the literal forms (`lit-i8-runs`: detach re-parents the run scope, Z#41;
         `lit-i8-sources`: no T1 in a cleanup slice, Z#40); proved through the step in
         spindel.inv.i8 (`step-lit-i8-total`, under the model-only guard `cur-closed`: P10).
    I9   an unwinding run has no activation (hence no savepoint edge: their creditor is an
         activation). Literal `lit-i9-res` (its resources cancelling or fired): no arm in a
         cleanup slice (Z#40).
    I10  `inv-i10-slice` (D0: at most one run holds the slice, given unique ids), every run of a
         computation that is not done is C.run (`inv-i10-comp`; so at most one), every run of a
         task K is K.run and a task without result has its run, not done (`inv-i10-task`).
         Literal `lit-i10-current` (at most one run with R.epoch = C.epoch): demotion steps the
         epoch of a computation whose C.run is current (Z#42).
    I11a every id is the root scope or the world record, in storage, or reachable through §3.2
         from the obligations (open explicit scopes, non-done runs, outstanding resources,
         observe edges and host waits, pins, rows with handles > 0, pending-activation), the
         cleanup rows or §3.4 admissions (`inv-i11a`; proved through the step in spindel.inv.i11,
         `step-i11a-total`)."
  (:require [ansatz.core :as a]
            [spindel.inv :refer :all]
            [spindel.state :refer :all]
            [spindel.proof.state :refer :all]
            [spindel.cleanup :refer :all]
            [spindel.proof.cleanup :refer :all]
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
            [spindel.proof.engine :refer :all]))

;; ===========================================================================
;; Part B. I13 as transition guards (A#5, W#1) and L1 (A#3)
;; ===========================================================================

;; T9 fills a slot from a computation only while it is live: a dep fire whose debtor is a
;; computation that is not live is an invalidation (epoch step), never a delivery
(a/theorem i13-fire-dep-live [w :- World, e :- EdgeRow, c :- CompRow]
  (=> (= (comp-find w (:debtor e)) (Option.some CompRow c)) (= (comp-live c) false)
      (= (fire-dep w e) (invalidate w e)))
  (intros hc hl)
  (have ha (= (deb-avail w (:debtor e)) false)) (simp only [deb-avail hc hl])
  (cases hm (act-with-member (:id e) (:acts w))) (case' [some a]) (case' [none])
  (simp only [fire-dep hm])
  (simp only [fire-dep hm ha Bool.and_false]))

;; a fire into an activation of a stale run is not delivered (§4.5.4): dep edges ...
(a/theorem i13-fire-dep-stale [w :- World, e :- EdgeRow, a :- ActRow]
  (=> (= (act-with-member (:id e) (:acts w)) (Option.some ActRow a))
      (= (run-current-of w (:run a) (:creditor e)) false)
      (= (fire-dep w e) (invalidate w e)))
  (intros hm hs)
  (simp only [fire-dep hm hs Bool.false_and]))

;; ... and wait edges: the edge is only marked fired, no slot is filled
(a/theorem i13-fire-wait-stale [res :- RunResult, w :- World, e :- EdgeRow, a :- ActRow]
  (=> (= (act-find w (:creditor e)) (Option.some ActRow a)) (= (run-current w (:run a)) false)
      (= (fire-wait-act res w e) (edge-upd w (:id e) (edge-set-phase ph-fired))))
  (intros hm hs)
  (simp only [fire-wait-act hm hs]))

;; T12 sets a result only for a current run: a stale computation run's completion leaves the
;; computation (and every other row) as it is
(a/theorem i13-complete-stale [w :- World, r :- RunRow, res :- RunResult, chg :- Bool, c :- CompRow]
  (=> (= (comp-find w (:of r)) (Option.some CompRow c)) (= (Nat.beq (:epoch r) (:epoch c)) false)
      (= (complete-body w r res chg) (Casc.mk w (List.nil Job))))
  (intros hc he)
  (simp only [complete-body hc he]))

;; the computation complete-raw looks up is the one before the run's own row update
(a/theorem comp-find-run-upd [w :- World, x :- Nat, f :- (=> RunRow RunRow), d :- Nat]
  (= (comp-find (run-upd w x f) d) (comp-find w d)) (rfl))

(a/theorem i13-complete-raw-stale [w :- World, r :- RunRow, res :- RunResult, chg :- Bool, c :- CompRow]
  (=> (= (comp-find w (:of r)) (Option.some CompRow c)) (= (Nat.beq (:epoch r) (:epoch c)) false)
      (= (complete-raw w r res chg)
         (finalize-if-final (run-cascade (retire-after (run-upd w (:id r) run-complete-row) (:id r))
                                    (List.cons Job (Job.jretire (:id r)) (List.nil Job)))
                       (:of r))))
  (intros hc he)
  (have hc2 (= (comp-find (run-upd w (:id r) run-complete-row) (:of r)) (Option.some CompRow c)))
  (rw [comp-find-run-upd]) (exact hc)
  (simp only [complete-raw (i13-complete-stale (run-upd w (:id r) run-complete-row) r res chg c hc2 he)]))

;; L1 (prompt reclamation) as the corollary of I3: after an accepted step every row that is not
;; in live(W) is in a cleanup entry, admitted by §3.4 or in storage; a computation outside live
;; is idle (demoted) and a run outside live is done
(a/theorem step-l1 [w :- World, it :- Item, y :- Nat]
  (=> (= (:accepted (raw w it)) true)
      (= (live-converged (normalize (rule-r-last-input (:world (raw w it))))) true)
      (= (live-converged (rule-r (:world (raw w it)))) true)
      (List.Mem y (all-ids (:world (world-step w it))))
      (= (in-live (:world (world-step w it)) y) false)
      (= (Bool.or (in-cleanup-rows (:world (world-step w it)) y)
                  (Bool.or (admitted (:world (world-step w it)) y)
                           (reach-mem y (storage (:world (world-step w it)))))) true))
  (intros ha hc hc2 hm hl)
  (have hi := (step-i3 w it ha hc hc2))
  (have hk := (tbl-all-mem Nat (keep-fn (:world (world-step w it))) y (all-ids (:world (world-step w it))) hi hm))
  (simp only [in-live] at hl)
  (simp only [keep-fn keep-with hl Bool.false_or] at hk)
  (simp only [in-cleanup-rows])
  (exact hk))

(a/theorem step-l1-comp [w :- World, it :- Item, c :- CompRow]
  (=> (= (:accepted (raw w it)) true)
      (= (live-converged (normalize (rule-r-last-input (:world (raw w it))))) true)
      (= (live-converged (rule-r (:world (raw w it)))) true)
      (= (normalized (normalize (rule-r-last-input (:world (raw w it))))) true)
      (List.Mem c (:comps (:world (world-step w it))))
      (= (in-live (:world (world-step w it)) (:id c)) false)
      (= (Bool.or (:idle c) (:tomb c)) true))
  (intros ha hc hc2 hn hm hl)
  (cases hi (:idle c))
  (cases ht (:tomb c))
  (have hl2 := (normalized-comps (:world (world-step w it)) c (step-normalized w it ha hc hc2 hn) hm hi ht))
  (rw [hl] at hl2) (exact hl2)
  (simp only [Bool.or_true])
  (simp only [Bool.true_or]))

(a/theorem step-l1-run [w :- World, it :- Item, r :- RunRow]
  (=> (= (:accepted (raw w it)) true)
      (= (live-converged (normalize (rule-r-last-input (:world (raw w it))))) true)
      (= (live-converged (rule-r (:world (raw w it)))) true)
      (= (normalized (normalize (rule-r-last-input (:world (raw w it))))) true)
      (List.Mem r (:runs (:world (world-step w it))))
      (= (in-live (:world (world-step w it)) (:id r)) false)
      (= (run-alive r) false))
  (intros ha hc hc2 hn hm hl)
  (cases hr (run-alive r))
  (rfl)
  (have hl2 := (step-i4 w it r ha hc hc2 hn hm hr))
  (rw [hl] at hl2) (simp at hl2))

;; ===========================================================================
;; Part C. I10, D0 half: at most one run holds the slice
;;
;; `i10-slice-at x w`: every run holding the slice has id x. Every edit except the two
;; scheduling choices (`schedule`, `finalize`: run-enter-row, guarded by "no run holds the
;; slice") preserves it for EVERY x: no other row function sets `slice`. `sl-<f>` lemmas:
;; i10-slice-at x w -> i10-slice-at x (f w ...). With unique run ids (ids-ok, in well-formed)
;; `inv-i10-slice` = at most one run holds the slice.
;; ===========================================================================

;; a generic fold lemma for any Bool world predicate
(a/theorem nat-fold-pres [P :- (=> World Bool), f :- (=> World Nat World),
                          hf :- (forall [w :- World, x :- Nat] (=> (= (P w) true) (= (P (f w x)) true))),
                          xs :- (List Nat)]
  (forall [w :- World] (=> (= (P w) true) (= (P (nat-fold f w xs)) true)))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intros w hw) (simp only [nat-fold]) (exact hw)
  (intros w hw) (simp only [nat-fold]) (exact (ih _ (hf w h hw))))

(defmacro ^:private defsl-frames
  "sl-<name>: (= (i10-slice-at x <edit>) (i10-slice-at x w)) by rfl, for edits that leave `runs`."
  [& edits]
  `(do ~@(for [[nm params app] (partition 3 edits)]
           `(a/theorem ~(symbol (str "sl-" nm)) [~'x :- ~'Nat, ~'w :- ~'World ~@params]
              (~'= (~'i10-slice-at ~'x ~app) (~'i10-slice-at ~'x ~'w)) (~'rfl)))))

(defmacro ^:private sl-table-edits [& specs]
  (vec (mapcat (fn [[prefix row]]
                 [(symbol (str prefix "-ins")) ['r :- row] (list (symbol (str prefix "-ins")) 'w 'r)
                  (symbol (str prefix "-del")) ['y :- 'Nat] (list (symbol (str prefix "-del")) 'w 'y)
                  (symbol (str prefix "-upd")) ['y :- 'Nat 'f :- (list '=> row row)]
                  (list (symbol (str prefix "-upd")) 'w 'y 'f)])
               (partition 2 specs))))

(defmacro ^:private defsl-tables [& specs]
  `(defsl-frames ~@(macroexpand `(sl-table-edits ~@specs))))

(defsl-tables scope ScopeRow comp CompRow task TaskRow source SourceRow edge EdgeRow act ActRow
  resource ResRow cleanup CleanupRow pub PubRow fork ForkRow router RouterRow)
(defsl-frames
  set-routers [v :- (List RouterRow)] (set-routers w v)
  set-winding [v :- Bool] (set-winding w v)
  set-ev [v :- (List RouterEv)] (set-ev w v)
  set-unborn [v :- Bool] (set-unborn w v)
  set-owed [v :- (List Nat)] (set-owed w v)
  set-pins [v :- (List Nat)] (set-pins w v)
  set-pubs [v :- (List PubRow)] (set-pubs w v)
  set-pending-act [v :- Nat] (set-pending-act w v)
  set-released [v :- Bool] (set-released w v)
  set-base [v :- Nat] (set-base w v)
  set-edges [v :- (List EdgeRow)] (set-edges w v)
  set-comps [v :- (List CompRow)] (set-comps w v)
  set-next-id [v :- Nat] (set-next-id w v)
  bump [] (bump w)
  insert-edge [e :- EdgeRow] (insert-edge w e)
  insert-edge-fresh [e :- EdgeRow] (insert-edge-fresh w e)
  drop-cred-edges [a :- Nat] (drop-cred-edges w a)
  drop-act [a :- Nat] (drop-act w a)
  drop-edges [p :- (=> EdgeRow Bool)] (drop-edges w p)
  cleanup-set [rid :- Nat, rows :- (List Nat)] (cleanup-set w rid rows)
  close-scope-id [s :- Nat] (close-scope-id w s)
  res-cancel [z :- Nat] (res-cancel w z)
  finalize-one [d :- Nat] (finalize-one w d))

(a/theorem sl-run-upd [x :- Nat, w :- World, y :- Nat, f :- (=> RunRow RunRow), hf :- (keeps-slice x f)]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (run-upd w y f)) true))
  (intro h)
  (simp only [i10-slice-at run-upd set-runs] at h)
  (simp only [i10-slice-at run-upd set-runs])
  (have hin (forall [r :- RunRow] (=> (= (slice-only x r) true) (= (Nat.beq (run-id r) y) true) (= (slice-only x (f r)) true))))
  (intros r hr hy) (exact (hf r hr))
  (have hout (forall [r :- RunRow] (=> (= (slice-only x r) true) (= (Nat.beq (run-id r) y) false) (= (slice-only x r) true))))
  (intros r hr hy) (exact hr)
  (exact (tbl-all-upd RunRow run-id y f (slice-only x) (slice-only x) hin hout (:runs w) h)))

(a/theorem sl-run-del [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (run-del w y)) true))
  (intro h)
  (simp only [i10-slice-at run-del set-runs] at h)
  (simp only [i10-slice-at run-del set-runs])
  (have hout (forall [r :- RunRow] (=> (= (slice-only x r) true) (= (Nat.beq (run-id r) y) false) (= (slice-only x r) true))))
  (intros r hr hy) (exact hr)
  (exact (tbl-all-del RunRow run-id y (slice-only x) (slice-only x) hout (:runs w) h)))

(a/theorem sl-run-ins [x :- Nat, w :- World, r :- RunRow]
  (=> (= (:slice r) false) (= (i10-slice-at x w) true) (= (i10-slice-at x (run-ins w r)) true))
  (intros hr h)
  (simp only [i10-slice-at run-ins set-runs tbl-ins] at h)
  (simp only [i10-slice-at run-ins set-runs tbl-ins tbl-all slice-only hr Bool.not_false Bool.true_or Bool.true_and])
  (exact h))

(a/theorem sl-filter-world [x :- Nat, K :- (=> Nat Bool), w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (filter-world K w)) true))
  (intro h)
  (simp only [i10-slice-at filter-world] at h)
  (simp only [i10-slice-at filter-world])
  (exact (tbl-all-keep-same RunRow K run-id (slice-only x) (:runs w) h)))

;; the run row functions other than run-enter-row
(defmacro ^:private defkeeps [& specs]
  `(do ~@(for [[f params] (partition 2 specs)]
           `(a/theorem ~(symbol (str "keeps-" f)) [~'x :- ~'Nat ~@params]
              (~'keeps-slice ~'x ~(if (seq params) (cons f (map first (partition 3 params))) f))
              (~'unfold ~'keeps-slice) (~'intros ~'r ~'h)
              (~'simp ~'only [~f ~'slice-only] ~'at ~'h)
              (~'simp ~'only [~f ~'slice-only ~'h])))))

(defkeeps run-tick [] run-arm [z :- Nat] run-unres [z :- Nat] run-set-act [n :- Nat] run-wake []
  run-cancel-row [] run-fin-push [fz :- Finalizer] run-fin-pop [] run-fin-exit [])

(defmacro ^:private defkeeps-off [& specs]
  `(do ~@(for [f specs]
           `(a/theorem ~(symbol (str "keeps-" f)) [~'x :- ~'Nat]
              (~'keeps-slice ~'x ~f)
              (~'unfold ~'keeps-slice) (~'intros ~'r ~'h)
              (~'simp ~'only [~f ~'slice-only ~'Bool.not_false ~'Bool.true_or])))))

(defkeeps-off run-complete-row run-park-row run-tick-park run-fin-pop-end)

;; the slice holder: if every run with the slice has id x, inv-i10-slice holds
(a/theorem slice-holder-of [x :- Nat, rs :- (List RunRow)]
  (=> (= (tbl-all (slice-only x) rs) true) (= (tbl-any run-slice rs) true) (= (slice-holder rs) x))
  (induction rs)
  (case' [cons h t ih])
  (case' [nil])
  (intros ha hb) (simp [tbl-any] at hb)
  (intros ha hb)
  (simp only [tbl-all Bool.and_eq_true] at ha)
  (cases hs (:slice h))
  (simp only [tbl-any run-slice hs Bool.false_or] at hb)
  (simp only [slice-holder hs]) (exact (ih (And.right ha) hb))
  (have h1 := (And.left ha))
  (simp only [slice-only hs Bool.not_true Bool.false_or] at h1)
  (simp only [slice-holder hs]) (exact (Nat.eq_of_beq_eq_true h1)))

(a/theorem slice-none [y :- Nat, rs :- (List RunRow)]
  (=> (= (tbl-any run-slice rs) false) (= (tbl-all (slice-only y) rs) true))
  (induction rs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hb) (simp [tbl-all])
  (intro hb)
  (simp only [tbl-any run-slice Bool.or_eq_false_iff] at hb)
  (simp only [tbl-all slice-only (And.left hb) Bool.not_false Bool.true_or Bool.true_and])
  (exact (ih (And.right hb))))

(a/theorem i10-slice-intro [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (inv-i10-slice w) true))
  (intro h)
  (simp only [inv-i10-slice i10-slice-at] at h)
  (simp only [inv-i10-slice i10-slice-at])
  (cases hb (tbl-any run-slice (:runs w)))
  (exact (slice-none _ (:runs w) hb))
  (rw [(slice-holder-of x (:runs w) h hb)]) (exact h))

(a/theorem i10-slice-elim [w :- World]
  (=> (= (inv-i10-slice w) true) (= (i10-slice-at (slice-holder (:runs w)) w) true))
  (intro h) (simp only [inv-i10-slice] at h) (exact h))

;; ---- step.clj: T9 fire and the raw transitions

(a/theorem sl-resume [x :- Nat, w :- World, a :- ActRow]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (resume w a)) true))
  (intro h) (simp only [resume])
  (exact (sl-run-upd x _ _ _ (keeps-run-wake x) (Eq.trans (sl-drop-act x w (:id a)) h))))

(a/theorem sl-fill-slot [x :- Nat, w :- World, a :- ActRow, y :- Nat, v :- RunResult]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (fill-slot w a y v)) true))
  (intro h)
  (cases hm (act-ready (act-fill y v a)))
  (simp only [fill-slot hm sl-act-upd]) (exact h)
  (simp only [fill-slot hm]) (exact (sl-resume x w a h)))

(a/theorem sl-invalidate [x :- Nat, w :- World, e :- EdgeRow]
  (= (i10-slice-at x (invalidate w e)) (i10-slice-at x w))
  (simp only [invalidate sl-comp-upd sl-edge-upd]))

(a/theorem sl-remove-edge [x :- Nat, w :- World, y :- Nat]
  (= (i10-slice-at x (remove-edge w y)) (i10-slice-at x w))
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [remove-edge hf])
  (cases hm (:marked e))
  (all_goals (simp only [remove-edge hf hm sl-comp-upd sl-edge-del])))

(a/theorem sl-dep-consumed [x :- Nat, w :- World, e :- EdgeRow]
  (= (i10-slice-at x (dep-consumed w e)) (i10-slice-at x w))
  (cases hf (deb-final w (:debtor e)))
  (all_goals (simp only [dep-consumed hf sl-edge-upd sl-remove-edge])))

(a/theorem sl-fire-dep [x :- Nat, w :- World, e :- EdgeRow]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (fire-dep w e)) true))
  (intro h)
  (cases ha (act-with-member (:id e) (:acts w))) (case' [some a]) (case' [none])
  (simp only [fire-dep ha sl-invalidate]) (exact h)
  (cases hc (Bool.and (run-current-of w (:run a) (:creditor e)) (deb-avail w (:debtor e))))
  (simp only [fire-dep ha hc sl-invalidate]) (exact h)
  (simp only [fire-dep ha hc deliver-dep])
  (exact (sl-fill-slot x _ a _ _ (Eq.trans (sl-dep-consumed x w e) h))))

(a/theorem sl-fire-wait-act [x :- Nat, res :- RunResult, w :- World, e :- EdgeRow]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (fire-wait-act res w e)) true))
  (intro h)
  (cases ha (act-find w (:creditor e))) (case' [some a]) (case' [none])
  (simp only [fire-wait-act ha sl-edge-upd]) (exact h)
  (cases hc (run-current w (:run a)))
  (simp only [fire-wait-act ha hc sl-edge-upd]) (exact h)
  (simp only [fire-wait-act ha hc]) (exact (sl-fill-slot x _ a _ _ (Eq.trans (sl-edge-upd x w _ _) h))))

(a/theorem sl-mark-edge [x :- Nat, w :- World, y :- Nat]
  (= (i10-slice-at x (mark-edge w y)) (i10-slice-at x w))
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [mark-edge hf])
  (cases hm (:marked e))
  (all_goals (simp only [mark-edge hf hm sl-comp-upd sl-edge-upd])))

(a/theorem sl-unmark-edge [x :- Nat, w :- World, y :- Nat]
  (= (i10-slice-at x (unmark-edge w y)) (i10-slice-at x w))
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [unmark-edge hf])
  (cases hm (:marked e))
  (all_goals (simp only [unmark-edge hf hm sl-comp-upd sl-edge-upd])))

(a/theorem sl-fire-wait [x :- Nat, res :- RunResult, w :- World, e :- EdgeRow]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (fire-wait res w e)) true))
  (intro h)
  (cases hc (Nat.beq (:creditor e) 0))
  (simp only [fire-wait hc]) (exact (sl-fire-wait-act x res w e h))
  (simp only [fire-wait hc sl-remove-edge]) (exact h))

(a/theorem sl-fire-observe [x :- Nat, w :- World, e :- EdgeRow]
  (= (i10-slice-at x (fire-observe w e)) (i10-slice-at x w))
  (cases hs (observe-new e (deb-version w (:debtor e))))
  (all_goals (simp only [fire-observe hs sl-edge-upd])))

(a/theorem sl-fire-edge [x :- Nat, res :- RunResult, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (fire-edge res w y)) true))
  (intro h)
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [fire-edge hf]) (exact h)
  (cases hp (Nat.beq (:phase e) ph-armed))
  (simp only [fire-edge hf hp]) (exact h)
  (cases hk1 (Nat.beq (:kind e) ek-dep))
  (cases hk2 (Nat.beq (:kind e) ek-wait))
  (cases hk3 (Nat.beq (:kind e) ek-observe))
  (simp only [fire-edge hf hp hk1 hk2 hk3 fire-savepoint-todo]) (exact h)
  (simp only [fire-edge hf hp hk1 hk2 hk3 sl-fire-observe]) (exact h)
  (simp only [fire-edge hf hp hk1 hk2]) (exact (sl-fire-wait x res w e h))
  (simp only [fire-edge hf hp hk1]) (exact (sl-fire-dep x w e h)))

(a/theorem sl-fold-fire [x :- Nat, res :- RunResult, w :- World, ys :- (List Nat)]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (nat-fold (fire-edge res) w ys)) true))
  (exact (nat-fold-pres (i10-slice-at x) (fire-edge res) (fn [w2 :- World, y :- Nat] (sl-fire-edge x res w2 y)) ys w)))

(a/theorem sl-fold-frame [x :- Nat, f :- (=> World Nat World),
                          hf :- (forall [w :- World, y :- Nat] (= (i10-slice-at x (f w y)) (i10-slice-at x w))),
                          w :- World, ys :- (List Nat)]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (nat-fold f w ys)) true))
  (have hf2 (forall [w2 :- World, y :- Nat] (=> (= (i10-slice-at x w2) true) (= (i10-slice-at x (f w2 y)) true))))
  (intros w2 y hw) (rw [(hf w2 y)]) (exact hw)
  (exact (nat-fold-pres (i10-slice-at x) f hf2 ys w)))

(a/theorem sl-record-basis [x :- Nat, w :- World, r :- RunRow, y :- Nat]
  (= (i10-slice-at x (record-basis w r y)) (i10-slice-at x w))
  (cases hc (in-comp w r))
  (all_goals (simp only [record-basis hc sl-comp-upd])))

(a/theorem sl-t1-create-nonstream-top [x :- Nat, w :- World, sc :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t1-create-nonstream-top w sc kind v fresh))) true))
  (intro h)
  (cases hg (Bool.and (Bool.and (Nat.beq fresh (:next-id w)) (source-kind-ok kind)) (scope-open-at w sc)))
  (simp only [t1-create-nonstream-top hg refuse]) (exact h)
  (simp only [t1-create-nonstream-top hg accept sl-bump sl-source-ins]) (exact h))

(a/theorem sl-write-raw [x :- Nat, w :- World, s :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (write-raw w s v)) true))
  (intro h) (simp only [write-raw])
  (exact (sl-fold-frame x mark-edge (sl-mark-edge x) _ _
           (sl-fold-fire x _ _ _ (Eq.trans (sl-source-upd x w s _) h)))))

(a/theorem sl-t2-write [x :- Nat, w :- World, s :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t2-write w s v))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t2-write hf refuse]) (exact h)
  (cases hw (writable sr))
  (simp only [t2-write hf hw refuse]) (exact h)
  (simp only [t2-write hf hw accept]) (exact (sl-write-raw x w s v h)))

(a/theorem sl-track-fin [x :- Nat, sr :- SourceRow, y :- Nat, w :- World]
  (= (i10-slice-at x (track-fin sr y w)) (i10-slice-at x w))
  (cases ho (:open sr))
  (case [true] (simp only [track-fin ho]))
  (case [false] (simp only [track-fin ho sl-remove-edge])))

(a/theorem sl-track-raw [x :- Nat, w :- World, r :- RunRow, s :- Nat, sr :- SourceRow, k :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (track-raw w r s sr k)) true))
  (intro h)
  (cases hs (site-edge (:edges w) (:of r) (:effect-index r) s)) (case' [some e]) (case' [none])
  (simp only [track-raw hs track-new])
  (exact (sl-run-upd x _ _ _ (keeps-run-tick x) (Eq.trans (sl-comp-upd x _ _ _) (Eq.trans (sl-track-fin x _ _ _) (Eq.trans (sl-insert-edge-fresh x w _) h)))))
  (simp only [track-raw hs])
  (exact (sl-run-upd x _ _ _ (keeps-run-tick x) (Eq.trans (sl-comp-upd x _ _ _) (Eq.trans (sl-track-fin x _ _ _) (Eq.trans (sl-edge-upd x w _ _) h))))))

(a/theorem sl-t7-track [x :- Nat, w :- World, st :- Nat, s :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t7-track w st s k fresh))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t7-track ht refuse]) (exact h)
  (cases hs (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t7-track ht hs refuse]) (exact h)
  (cases hk (trackable sr))
  (simp only [t7-track ht hs hk refuse]) (exact h)
  (cases hc (comp-has w (:of r)))
  (cases hta (task-has w (:of r)))
  (simp only [t7-track ht hs hk hc hta refuse]) (exact h)
  (simp only [t7-track ht hs hk hc hta accept]) (exact (sl-run-upd x w _ _ (keeps-run-tick x) h))
  (cases hg (track-deliverable w r s fresh))
  (simp only [t7-track ht hs hk hc hg refuse]) (exact h)
  (simp only [t7-track ht hs hk hc hg accept]) (exact (sl-track-raw x w r s sr k h)))

(a/theorem sl-t8-unobserve [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t8-unobserve w y))) true))
  (intro h)
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [t8-unobserve hf refuse]) (exact h)
  (cases hk (Nat.beq (:kind e) ek-observe))
  (simp only [t8-unobserve hf hk refuse]) (exact h)
  (simp only [t8-unobserve hf hk accept sl-remove-edge]) (exact h))

(a/theorem sl-t9-fire [x :- Nat, w :- World, y :- Nat, tag :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t9-fire w y tag v))) true))
  (intro h)
  (cases hg (t9-fire-ok w y))
  (simp only [t9-fire hg refuse]) (exact h)
  (simp only [t9-fire hg accept]) (exact (sl-fire-edge x _ w y h)))

(a/theorem sl-ack-raw [x :- Nat, w :- World, z :- Nat, o :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (ack-raw w z o)) true))
  (intro h) (simp only [ack-raw sl-cleanup-upd])
  (exact (sl-run-upd x _ _ _ (keeps-run-unres x z) (Eq.trans (sl-resource-del x w z) h))))

(a/theorem sl-t18-resource-fire [x :- Nat, w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t18-resource-fire w z tag v))) true))
  (intro h)
  (cases hf (resource-find w z)) (case' [some zr]) (case' [none])
  (simp only [t18-resource-fire hf refuse]) (exact h)
  (cases hp (Nat.beq (:phase zr) rp-armed))
  (simp only [t18-resource-fire hf hp refuse]) (exact h)
  (simp only [t18-resource-fire hf hp accept])
  (exact (sl-fold-fire x _ _ _ (Eq.trans (sl-resource-upd x w z _) h))))

(a/theorem sl-drop-router-handle [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (drop-router-handle w y))) true))
  (intro h)
  (cases hp (router-find w y)) (case' [some p]) (case' [none])
  (simp only [drop-router-handle hp refuse]) (exact h)
  (cases hh (Nat.blt 0 (:handles p)))
  (all_goals (simp only [drop-router-handle hp hh refuse accept sl-router-upd]))
  (all_goals (exact h)))

(a/theorem sl-drop-pub-handle [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (drop-pub-handle w y))) true))
  (intro h)
  (cases hp (pub-find w y)) (case' [some p]) (case' [none])
  (simp only [drop-pub-handle hp]) (exact (sl-drop-router-handle x w y h))
  (cases hh (Nat.blt 0 (:handles p)))
  (all_goals (simp only [drop-pub-handle hp hh refuse accept sl-pub-upd]))
  (all_goals (exact h)))

(a/theorem sl-drop-source-handle [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (drop-source-handle w y))) true))
  (intro h)
  (cases hs (source-find w y)) (case' [some s]) (case' [none])
  (simp only [drop-source-handle hs]) (exact (sl-drop-pub-handle x w y h))
  (cases hh (Nat.blt 0 (:handles s)))
  (all_goals (simp only [drop-source-handle hs hh refuse accept sl-source-upd]))
  (all_goals (exact h)))

(a/theorem sl-drop-task-handle [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (drop-task-handle w y))) true))
  (intro h)
  (cases ht (task-find w y)) (case' [some t]) (case' [none])
  (simp only [drop-task-handle ht]) (exact (sl-drop-source-handle x w y h))
  (cases hh (Nat.blt 0 (:handles t)))
  (all_goals (simp only [drop-task-handle ht hh refuse accept sl-task-upd]))
  (all_goals (exact h)))

(a/theorem sl-t19 [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t19-handle-drop w y))) true))
  (intro h)
  (cases hc (comp-find w y)) (case' [some c]) (case' [none])
  (simp only [t19-handle-drop hc]) (exact (sl-drop-task-handle x w y h))
  (cases hh (Nat.blt 0 (:handles c)))
  (all_goals (simp only [t19-handle-drop hc hh refuse accept sl-comp-upd]))
  (all_goals (exact h)))

(a/theorem sl-t20-pin [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t20-pin w y))) true))
  (intro h)
  (cases hg (pin-target w y))
  (all_goals (simp only [t20-pin hg refuse accept sl-set-pins]))
  (all_goals (exact h)))

(a/theorem sl-t20-unpin [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t20-unpin w y))) true))
  (intro h)
  (cases hg (nat-mem y (:pins w)))
  (all_goals (simp only [t20-unpin hg refuse accept sl-set-pins]))
  (all_goals (exact h)))

;; ---- rule.clj: T10, T13, T14, T16, the cascade, Rule R

(a/theorem sl-finalize-loop [x :- Nat, fuel :- (List Nat)]
  (forall [w :- World, ds :- (List Nat)]
    (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (finalize-loop fuel w ds))) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w ds hw) (simp only [finalize-loop]) (exact hw)
  (intros w ds hw)
  (cases ds)
  (simp only [finalize-loop]) (exact hw)
  (rename_i d t)
  (simp only [finalize-loop])
  (exact (ih _ _ (Eq.trans (sl-finalize-one x w d) hw))))

(a/theorem sl-t10-finalize-debtor [x :- Nat, w :- World, d :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (t10-finalize-debtor w d)) true))
  (intro h) (simp only [t10-finalize-debtor]) (exact (sl-finalize-loop x _ w _ h)))

(a/theorem sl-deliver-res [x :- Nat, w :- World, s :- Nat, v :- Nat, res :- RunResult]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (deliver-res w s v res)) true))
  (intro h) (simp only [deliver-res])
  (exact (sl-t10-finalize-debtor x _ s (sl-fold-fire x _ _ _ (sl-fold-fire x _ _ _ (Eq.trans (sl-source-upd x w s _) h))))))

(a/theorem sl-realize-link [x :- Nat, w :- World, s :- Nat, v :- Nat, fl :- Bool, n :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (realize-link w s v fl n)) true))
  (intro h) (simp only [realize-link])
  (exact (sl-deliver-res x _ s v _ (Eq.trans (sl-source-upd x w s _) h))))

(a/theorem sl-end-link [x :- Nat, w :- World, s :- Nat, fl :- Bool, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (end-link w s fl v)) true))
  (intro h)
  (cases hp (link-pending w s))
  (simp only [end-link hp]) (exact h)
  (simp only [end-link hp]) (exact (sl-realize-link x w s _ fl 0 h)))

(a/theorem sl-end-stream [x :- Nat, w :- World, s :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (end-stream w s)) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [end-stream hf]) (exact h)
  (cases hk (Nat.beq (:kind sr) sk-stream))
  (simp only [end-stream hf hk]) (exact h)
  (simp only [end-stream hf hk]) (exact (sl-end-link x w _ false 0 h)))

(a/theorem sl-close-source-ended [x :- Nat, w :- World, s :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (close-source-ended w s)) true))
  (intro h) (simp only [close-source-ended wake-closed])
  (exact (sl-t10-finalize-debtor x _ s (sl-fold-fire x _ _ _ (Eq.trans (sl-source-upd x w s _) h)))))

(a/theorem sl-close-source [x :- Nat, w :- World, s :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (close-source w s)) true))
  (intro h) (simp only [close-source]) (exact (sl-close-source-ended x _ s (sl-end-stream x w s h))))


(a/theorem sl-close-local [x :- Nat, w :- World, sub :- (List Nat)]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (close-local w sub)) true))
  (intro h) (simp only [close-local])
  (exact (nat-fold-pres (i10-slice-at x) close-source (sl-close-source x) _ _
           (sl-fold-frame x close-scope-id (sl-close-scope-id x) w sub h))))

(a/theorem sl-remove-if-empty [x :- Nat, w :- World, sub :- (List Nat)]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (remove-if-empty w sub)) true))
  (intro h)
  (cases he (subtree-empty w sub))
  (simp only [remove-if-empty he]) (exact h)
  (simp only [remove-if-empty he]) (exact (sl-fold-frame x scope-del (sl-scope-del x) w sub h)))

(a/theorem sl-invalidate-id [x :- Nat, w :- World, y :- Nat]
  (= (i10-slice-at x (invalidate-id w y)) (i10-slice-at x w))
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [invalidate-id hf])
  (cases hp (Nat.beq (:phase e) ph-armed))
  (all_goals (simp only [invalidate-id hf hp sl-invalidate])))

(a/theorem sl-clear-rtasks [x :- Nat, w :- World, k :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (clear-rtasks w k)) true))
  (intro h) (simp only [clear-rtasks])
  (exact (sl-fold-frame x clear-rtask (fn [w2 :- World, y :- Nat] (sl-source-upd x w2 y (link-set-rtask 0))) w _ h)))

;; §4.3 the close obligation
(a/theorem sl-oblig-close [x :- Nat, fl :- Bool, v :- Nat, w :- World, s :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-close fl v w s)) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [oblig-close hf]) (exact h)
  (cases ho (:open sr))
  (simp only [oblig-close hf ho]) (exact h)
  (simp only [oblig-close hf ho]) (exact (sl-close-source x _ s (sl-end-link x w _ fl v h))))
(a/theorem sl-alias-count [x :- Nat, w :- World, t :- Nat]
  (= (i10-slice-at x (alias-count w t)) (i10-slice-at x w))
  (cases hi (Bool.or (inherited w t) (:released w)))
  (all_goals (simp only [alias-count hi sl-source-upd])))
(a/theorem sl-settle-reply [x :- Nat, w :- World, d :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (settle-reply w d v)) true))
  (intro h)
  (cases hr (opt-test reply-open (source-find w d)))
  (simp only [settle-reply hr]) (exact h)
  (simp only [settle-reply hr]) (exact (sl-deliver-res x w d v _ h)))
(a/theorem sl-oblig-reply [x :- Nat, t :- Nat, w :- World, d :- Nat, a :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-reply t w d a)) true))
  (intro h) (simp only [oblig-reply sl-alias-count]) (exact (sl-settle-reply x w d a h)))
(a/theorem sl-oblig-replies-of [x :- Nat, t :- Nat, ds :- (List Nat)]
  (forall [w :- World, as :- (List Nat)] (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-replies-of t w ds as)) true)))
  (induction ds)
  (case [nil] (intros w as h) (simp only [oblig-replies-of]) (exact h))
  (case [cons d dt ih]
    (intros w as h)
    (cases as)
    (case [nil] (simp only [oblig-replies-of]) (exact (ih _ _ (sl-oblig-reply x t w d 0 h))))
    (case [cons a at] (simp only [oblig-replies-of]) (exact (ih _ _ (sl-oblig-reply x t w d a h))))))
(a/theorem sl-oblig-tails [x :- Nat, fl :- Bool, v :- Nat, w :- World, r :- RouterRow]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-tails fl v w r)) true))
  (intro h) (simp only [oblig-tails])
  (exact (sl-end-link x _ _ fl v (nat-fold-pres (i10-slice-at x) (oblig-close fl v) (sl-oblig-close x fl v) _ _ (sl-oblig-close x fl v w _ h)))))
(a/theorem sl-oblig-replies [x :- Nat, w :- World, r :- RouterRow]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-replies w r)) true))
  (intro h)
  (cases hw (:winding w))
  (simp only [oblig-replies hw]) (exact (sl-oblig-replies-of x (:t r) (:pending r) w _ h))
  (simp only [oblig-replies hw]) (exact h))
(a/theorem sl-oblig-run [x :- Nat, w :- World, r :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-run w r tag v)) true))
  (intro h) (simp only [oblig-run sl-router-upd])
  (exact (sl-oblig-replies x _ r (sl-oblig-tails x _ v w r h))))
(a/theorem sl-oblig-raise [x :- Nat, w :- World, r :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-raise w r tag v)) true))
  (intro h)
  (cases hu (:unborn w))
  (case [false] (simp only [oblig-raise hu]) (exact (sl-oblig-run x w r tag v h)))
  (case [true] (simp only [oblig-raise hu sl-set-owed]) (exact h)))
(a/theorem sl-oblig-worker [x :- Nat, w :- World, k :- Nat, tag :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-worker w k tag v)) true))
  (intro h)
  (cases hf (router-of-worker k (:routers w))) (case' [some r]) (case' [none])
  (simp only [oblig-worker hf]) (exact h)
  (simp only [oblig-worker hf]) (exact (sl-oblig-raise x w r tag v h)))
(a/theorem sl-oblig-done [x :- Nat, w :- World, k :- Nat, res :- RunResult]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-done w k res)) true))
  (intro h)
  (cases hf (router-of-worker k (:routers w))) (case' [some r]) (case' [none])
  (simp only [oblig-done hf]) (exact h)
  (simp only [oblig-done hf]) (exact (sl-oblig-raise x w r _ _ h)))
(a/theorem sl-oblig-local [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-local w y)) true))
  (intro h)
  (cases hf (router-find w y)) (case' [some r]) (case' [none])
  (simp only [oblig-local hf]) (exact h)
  (cases hl (local-worker w r))
  (simp only [oblig-local hf hl]) (exact h)
  (simp only [oblig-local hf hl]) (exact (sl-oblig-raise x w r _ _ h)))
(a/theorem sl-oblig-locals [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-locals w)) true))
  (intro h) (simp only [oblig-locals]) (exact (nat-fold-pres (i10-slice-at x) oblig-local (sl-oblig-local x) _ w h)))
(a/theorem sl-oblig-running [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-running w y)) true))
  (intro h)
  (cases hf (router-running-of y (:routers w))) (case' [some r]) (case' [none])
  (simp only [oblig-running hf]) (exact h)
  (simp only [oblig-running hf]) (exact (sl-oblig-run x w r _ _ h)))
(a/theorem sl-oblig-sweep [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (oblig-sweep w)) true))
  (intro h) (simp only [oblig-sweep]) (exact (nat-fold-pres (i10-slice-at x) oblig-running (sl-oblig-running x) _ w h)))

(a/theorem sl-debtor-side [x :- Nat, w :- World, r :- RunRow]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (debtor-side w r)) true))
  (intro h)
  (cases hc (comp-find w (:of r))) (case' [some c]) (case' [none])
  (simp only [debtor-side hc fire-task-cancelled])
  (exact (sl-oblig-worker x _ _ _ _ (sl-clear-rtasks x _ _ (sl-t10-finalize-debtor x _ _ (sl-fold-fire x _ _ _ (Eq.trans (sl-task-upd x w _ _) h))))))
  (cases he (Nat.beq (:epoch r) (:epoch c)))
  (simp only [debtor-side hc he]) (exact h)
  (simp only [debtor-side hc he invalidate-dependents fire-waits-cancelled])
  (exact (sl-fold-frame x invalidate-id (sl-invalidate-id x) _ _ (sl-fold-fire x _ _ _ h))))

(a/theorem sl-cancel-run-local [x :- Nat, w :- World, r :- RunRow, rep :- Bool]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (cancel-run-local w r rep)) true))
  (intro h)
  (have h1 (= (i10-slice-at x (cleanup-set (cancel-res (cancel-acts (run-upd w (:id r) run-cancel-row) (:id r)) r)
                                           (:id r) (cleanup-rows-of w r))) true))
  (rw [sl-cleanup-set]) (simp only [cancel-res cancel-acts])
  (exact (sl-fold-frame x res-cancel (sl-res-cancel x) _ _
           (sl-fold-frame x drop-act (sl-drop-act x) _ _ (sl-run-upd x w _ _ (keeps-run-cancel-row x) h))))
  (cases hr (Bool.and rep (comp-has (cleanup-set (cancel-res (cancel-acts (run-upd w (:id r) run-cancel-row) (:id r)) r) (:id r) (cleanup-rows-of w r)) (:of r))))
  (simp only [cancel-run-local cancel-debtor hr]) (exact (sl-debtor-side x _ r h1))
  (simp only [cancel-run-local cancel-debtor hr]) (exact h1))

(a/theorem sl-clear-task-run [x :- Nat, w :- World, r :- RunRow]
  (= (i10-slice-at x (clear-task-run w r)) (i10-slice-at x w))
  (cases ht (task-find w (:of r))) (case' [some t]) (case' [none])
  (simp only [clear-task-run ht])
  (cases hb (Nat.beq (:run t) (:id r)))
  (all_goals (simp only [clear-task-run ht hb sl-task-upd])))

(a/theorem sl-clear-comp-run [x :- Nat, w :- World, r :- RunRow]
  (= (i10-slice-at x (clear-comp-run w r)) (i10-slice-at x w))
  (cases hc (comp-find w (:of r))) (case' [some c]) (case' [none])
  (simp only [clear-comp-run hc sl-clear-task-run])
  (cases hb (Nat.beq (:run c) (:id r)))
  (all_goals (simp only [clear-comp-run hc hb sl-comp-upd])))

(a/theorem sl-retire-run [x :- Nat, w :- World, r :- RunRow]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (retire-run w r)) true))
  (intro h) (simp only [retire-run t13-retire-with-subtree])
  (exact (sl-remove-if-empty x _ _
           (Eq.trans (sl-cleanup-del x _ _)
             (sl-run-del x _ _ (sl-close-local x _ _ (Eq.trans (sl-clear-comp-run x w r) h)))))))

(a/theorem sl-close-scope-local [x :- Nat, w :- World, s :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (close-scope-local w s)) true))
  (intro h) (simp only [close-scope-local t16-close-with-subtree])
  (exact (sl-remove-if-empty x _ _ (sl-close-local x w _ h))))

(a/theorem sl-job-apply [x :- Nat, w :- World, j :- Job]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (job-apply w j)) true))
  (intro h)
  (cases j)
  (rename_i rid rep)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [job-apply hf]) (exact h)
  (cases ha (run-alive r))
  (simp only [job-apply hf ha]) (exact h)
  (simp only [job-apply hf ha]) (exact (sl-cancel-run-local x w r rep h))
  (rename_i rid)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [job-apply hf]) (exact h)
  (cases ha (retirable r))
  (simp only [job-apply hf ha]) (exact h)
  (simp only [job-apply hf ha]) (exact (sl-retire-run x w r h))
  (rename_i s)
  (cases hs (scope-has w s))
  (simp only [job-apply hs]) (exact h)
  (simp only [job-apply hs]) (exact (sl-close-scope-local x w s h)))

(a/theorem sl-cascade [x :- Nat, fuel :- (List Nat)]
  (forall [w :- World, js :- (List Job)]
    (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (cascade fuel w js))) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w js hw) (simp only [cascade]) (exact hw)
  (intros w js hw)
  (cases js)
  (simp only [cascade]) (exact hw)
  (rename_i j t)
  (simp only [cascade])
  (exact (ih (job-apply w j) (List.append Job t (job-next w j)) (sl-job-apply x w j hw))))

(a/theorem sl-run-cascade [x :- Nat, w :- World, js :- (List Job)]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (run-cascade w js)) true))
  (intro h) (simp only [run-cascade cascade-run]) (exact (sl-cascade x _ w js h)))

(a/theorem sl-t14-cancel [x :- Nat, w :- World, rid :- Nat, rep :- Bool]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t14-cancel w rid rep))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t14-cancel hf refuse]) (exact h)
  (cases ha (run-alive r))
  (simp only [t14-cancel hf ha refuse]) (exact h)
  (simp only [t14-cancel hf ha accept]) (exact (sl-run-cascade x w _ h)))

(a/theorem sl-t16-close-scope [x :- Nat, w :- World, s :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t16-close-scope w s))) true))
  (intro h)
  (cases hs (scope-has w s))
  (simp only [t16-close-scope hs refuse]) (exact h)
  (simp only [t16-close-scope hs accept]) (exact (sl-run-cascade x w _ h)))

(a/theorem sl-t13-retire [x :- Nat, w :- World, rid :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (t13-retire w rid)) true))
  (intro h) (simp only [t13-retire]) (exact (sl-run-cascade x w _ h)))

(a/theorem sl-t15 [x :- Nat, w :- World, z :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t15-resource-ack w z))) true))
  (intro h)
  (cases hg (ack-tok-ok w z))
  (simp only [t15-resource-ack hg refuse]) (exact h)
  (cases hf (resource-find w z)) (case' [some zr]) (case' [none])
  (simp only [t15-resource-ack hg hf refuse]) (exact h)
  (simp only [t15-resource-ack hg hf accept]) (exact (sl-t13-retire x _ _ (sl-ack-raw x w z _ h))))

(a/theorem sl-demote-epoch [x :- Nat, w :- World, cid :- Nat, b :- Bool]
  (= (i10-slice-at x (demote-epoch w cid b)) (i10-slice-at x w))
  (cases b) (all_goals (simp only [demote-epoch sl-comp-upd])))

(a/theorem sl-end-basis [x :- Nat, w :- World, cid :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (end-basis w cid)) true))
  (intro h)
  (cases hf (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [end-basis hf]) (exact h)
  (simp only [end-basis hf]) (exact (nat-fold-pres (i10-slice-at x) close-source (sl-close-source x) _ _ h)))

(a/theorem sl-demote-finish [x :- Nat, w :- World, cid :- Nat, vs :- (List Valid)]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (demote-finish w cid vs)) true))
  (intro h)
  (cases hf (comp-find w cid)) (case' [some c2]) (case' [none])
  (simp only [demote-finish hf]) (exact h)
  (cases hk (demote-keep w c2))
  (simp only [demote-finish hf hk sl-comp-del sl-drop-edges]) (exact h)
  (simp only [demote-finish hf hk sl-comp-upd]) (exact h))

(a/theorem sl-demote [x :- Nat, w :- World, cid :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (demote w cid)) true))
  (intro h)
  (cases hc (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [demote hc]) (exact h)
  (cases hi (:idle c))
  (simp only [demote hc hi demote-edges])
  (have h1 := (Eq.trans (sl-demote-epoch x _ cid (demote-cur w c)) (sl-run-cascade x w (cancel-jobs (demote-cancels w c)) h)))
  (have h2 := (Eq.trans (sl-drop-edges x _ (not-dep-of cid)) h1))
  (exact (sl-demote-finish x _ cid _ (sl-end-basis x _ cid h2)))
  (simp only [demote hc hi]) (exact h))


(a/theorem sl-detach [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (detach w)) true))
  (intro h) (simp only [detach])
  (have hs (forall [w2 :- World, y :- Nat] (=> (= (i10-slice-at x w2) true) (= (i10-slice-at x (detach-source w2 y)) true))))
  (intros w2 y hw) (simp only [detach-source wake-closed])
  (exact (sl-t10-finalize-debtor x _ y (sl-fold-fire x _ _ _ (Eq.trans (sl-source-upd x w2 y _) hw))))
  (have ht (forall [w2 :- World, y :- Nat] (= (i10-slice-at x (detach-task w2 y)) (i10-slice-at x w2))))
  (intros w2 y) (simp only [detach-task sl-task-upd])
  (have hc (forall [w2 :- World, y :- Nat] (= (i10-slice-at x (detach-comp w2 y)) (i10-slice-at x w2))))
  (intros w2 y) (simp only [detach-comp sl-comp-upd])
  (exact (sl-fold-frame x detach-comp hc _ _ (sl-fold-frame x detach-task ht _ _
           (nat-fold-pres (i10-slice-at x) detach-source hs _ w h)))))

(a/theorem sl-normalize-round [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (normalize-round w)) true))
  (intro h) (simp only [normalize-round normalize-round-with-live])
  (exact (sl-detach x _ (nat-fold-pres (i10-slice-at x) demote (sl-demote x) _ _ (sl-run-cascade x w _ h)))))

(a/theorem sl-normalize-loop [x :- Nat, fuel :- (List Nat)]
  (forall [w :- World] (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (normalize-loop fuel w)) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w hw) (simp only [normalize-loop]) (exact hw)
  (intros w hw)
  (cases hn (normalized w))
  (simp only [normalize-loop hn]) (exact (ih _ (sl-normalize-round x w hw)))
  (simp only [normalize-loop hn]) (exact hw))

(a/theorem sl-normalize [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (normalize w)) true))
  (intro h) (simp only [normalize]) (exact (sl-normalize-loop x _ _ (sl-detach x w h))))

(a/theorem sl-rule-r-round [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (rule-r-round w)) true))
  (intro h) (simp only [rule-r-round rule-r-filter rule-r-filter-with-live])
  (exact (sl-filter-world x _ _ (sl-normalize x w h))))

(a/theorem sl-rule-r-loop [x :- Nat, fuel :- (List Nat)]
  (forall [w :- World] (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (rule-r-loop fuel w)) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w hw) (simp only [rule-r-loop]) (exact hw)
  (intros w hw)
  (cases hn (no-orphans w))
  (simp only [rule-r-loop hn]) (exact (ih _ (sl-rule-r-round x w hw)))
  (simp only [rule-r-loop hn]) (exact hw))

(a/theorem sl-rule-r [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (rule-r w)) true))
  (intro h) (simp only [rule-r]) (exact (sl-rule-r-loop x _ _ (sl-rule-r-round x w h))))

;; ---- engine.clj Parts A-E

(a/theorem sl-insert-edge-checked [x :- Nat, w :- World, e :- EdgeRow]
  (= (i10-slice-at x (insert-edge-checked w e)) (i10-slice-at x w))
  (cases hk (edge-ok-in w e))
  (all_goals (simp only [insert-edge-checked hk sl-insert-edge-fresh])))

(a/theorem new-run-row-slice [id :- Nat, of :- Nat, ep :- Nat, sc :- Nat, ei :- Nat]
  (= (:slice (new-run-row id of ep sc ei)) false) (rfl))

(a/theorem sl-add-run-scope [x :- Nat, w :- World, of :- Nat, ep :- Nat, par :- Nat, ei :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (add-run-scope w of ep par ei)) true))
  (intro h) (simp only [add-run-scope sl-bump sl-scope-ins])
  (exact (sl-run-ins x w _ (new-run-row-slice _ _ _ _ _) h)))

(a/theorem sl-raise-loop [x :- Nat, fuel :- (List Nat)]
  (forall [d :- Nat, w :- World, todo :- (List RJ)]
    (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (raise-loop fuel d w todo))) true)))
  (induction fuel)
  (case [nil] (intros d w todo h) (cases todo) (all_goals (simp only [raise-loop])) (all_goals (exact h)))
  (case [cons u f ih]
    (intros d w todo h)
    (cases todo)
    (case [nil] (simp only [raise-loop]) (exact h))
    (case [cons j t]
      (cases hd (Nat.beq (:node j) d))
      (case [true] (simp only [raise-loop hd]) (exact h))
      (case [false]
        (cases hn (Nat.ble (:need j) (comp-rank w (:node j))))
        (case [true] (simp only [raise-loop hd hn]) (exact (ih d w t h)))
        (case [false]
          (simp only [raise-loop hd hn])
          (exact (ih d _ _ (Eq.trans (sl-comp-upd x w _ _) h))))))))

(a/theorem sl-raise-run [x :- Nat, w :- World, c :- Nat, d :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (raise-run w c d))) true))
  (intro h)
  (cases hd (comp-has w d))
  (simp only [raise-run hd]) (exact h)
  (simp only [raise-run hd]) (exact (sl-raise-loop x (raise-fuel w) d w _ h)))

(a/theorem sl-react-add [x :- Nat, w :- World, c :- Nat, v :- Valid]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (react-add w c v)) true))
  (intro h)
  (cases hk (react-ok w c v))
  (simp only [react-add hk]) (exact h)
  (simp only [react-add hk])
  (exact (sl-raise-run x _ c (:debtor v) (Eq.trans (sl-insert-edge-checked x w _) h))))

(a/theorem sl-react-edges [x :- Nat, vs :- (List Valid)]
  (forall [w :- World, c :- Nat] (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (react-edges w c vs)) true)))
  (induction vs)
  (case' [cons h t ih])
  (case' [nil])
  (intros w c hw) (simp only [react-edges]) (exact hw)
  (intros w c hw) (simp only [react-edges]) (exact (ih _ c (sl-react-add x w c h hw))))

(a/theorem sl-react-loop [x :- Nat, fuel :- (List Nat)]
  (forall [w :- World, q :- (List Nat)] (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (react-loop fuel w q)) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w q hw) (simp only [react-loop]) (exact hw)
  (intros w q hw)
  (cases q)
  (simp only [react-loop]) (exact hw)
  (rename_i y t)
  (cases hc (comp-find w y)) (case' [some c]) (case' [none])
  (simp only [react-loop hc]) (exact (ih w t hw))
  (cases hi (:idle c))
  (simp only [react-loop hc hi]) (exact (ih w t hw))
  (simp only [react-loop hc hi react-one])
  (exact (ih _ _ (sl-react-edges x (:validity c) _ (:id c) (Eq.trans (sl-comp-upd x w _ _) hw)))))

(a/theorem sl-demand-reactive [x :- Nat, w :- World, d :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (demand-reactive w d)) true))
  (intro h)
  (apply (demand-preserves (fn [z :- World] (= (i10-slice-at x z) true)) w d))
  (intros z y c hf hi ha hz)
  (simp only [react-one])
  (exact (sl-react-edges x (:validity c) _ (:id c) (Eq.trans (sl-comp-upd x z _ _) hz)))
  (intros z y c hf hi hz) (exact (Eq.trans (sl-comp-upd x z _ _) hz))
  (exact h))

(a/theorem sl-spawn-rows [x :- Nat, w :- World, owner :- Nat, ins :- (List Nat), loc :- Bool]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (spawn-rows w owner ins loc)) true))
  (intro h) (simp only [spawn-rows])
  (exact (sl-add-run-scope x _ _ _ _ _ (Eq.trans (sl-bump x _) (Eq.trans (sl-task-ins x w _) h)))))

(a/theorem sl-respawn-raw [x :- Nat, w :- World, r :- RunRow, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (respawn-raw w r y)) true))
  (intro h) (simp only [respawn-raw])
  (exact (sl-run-upd x _ _ _ (keeps-run-tick x) (Eq.trans (sl-comp-upd x w _ _) h))))

(a/theorem sl-t4-spawn [x :- Nat, w :- World, st :- Nat, body :- Nat, fresh :- Nat, ins :- (List Nat), flag :- Bool]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t4-spawn w st body fresh ins flag))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t4-spawn ht refuse]) (exact h)
  (cases hr (respawn-target w r fresh)) (case' [some t]) (case' [none])
  (cases hf (Nat.beq fresh (:next-id w)))
  (simp only [t4-spawn ht hr hf refuse]) (exact h)
  (simp only [t4-spawn ht hr hf accept])
  (exact (sl-run-upd x _ _ _ (keeps-run-tick x) (Eq.trans (sl-record-basis x _ r fresh) (sl-spawn-rows x w _ ins _ h))))
  (cases hi (nat-list-eq ins (:inputs t)))
  (simp only [t4-spawn ht hr hi refuse]) (exact h)
  (simp only [t4-spawn ht hr hi accept]) (exact (sl-respawn-raw x w r fresh h)))

(a/theorem sl-t4-spawn-top [x :- Nat, w :- World, sc :- Nat, body :- Nat, fresh :- Nat, ins :- (List Nat), flag :- Bool]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t4-spawn-top w sc body fresh ins flag))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (scope-open-at w sc)))
  (simp only [t4-spawn-top hg refuse]) (exact h)
  (simp only [t4-spawn-top hg accept]) (exact (sl-spawn-rows x w sc ins _ h)))

(a/theorem sl-t5-start [x :- Nat, w :- World, cid :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t5-start w cid fresh))) true))
  (intro h)
  (cases hc (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [t5-start hc refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (startable w c)))
  (simp only [t5-start hc hg refuse]) (exact h)
  (simp only [t5-start hc hg accept start-raw sl-comp-upd]) (exact (sl-add-run-scope x w _ _ _ _ h)))

(a/theorem sl-mark-from [x :- Nat, w :- World, c :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (mark-from w c)) true))
  (intro h) (simp only [mark-from]) (exact (sl-fold-frame x mark-edge (sl-mark-edge x) w _ h)))

(a/theorem sl-create-comp-raw [x :- Nat, w :- World, c :- Nat, owner :- Nat, ins :- (List Nat), body :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (create-comp-raw w c owner ins body)) true))
  (intro h)
  (cases hf (comp-find w c)) (case' [some row]) (case' [none])
  (simp only [create-comp-raw hf sl-bump sl-comp-ins]) (exact h)
  (cases he (nat-list-eq (:inputs row) ins))
  (simp only [create-comp-raw hf he]) (exact (sl-mark-from x _ c (Eq.trans (sl-comp-upd x w _ _) h)))
  (simp only [create-comp-raw hf he sl-comp-upd]) (exact h))

;; T27: comp-upd and mark-from only
(a/theorem sl-t27-rerun [x :- Nat, w :- World, c :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t27-rerun w c))) true))
  (intro h)
  (cases hc (comp-find w c))
  (case [none] (simp only [t27-rerun hc refuse]) (exact h))
  (case [some r]
    (cases hi (:idle r))
    (case [true] (simp only [t27-rerun hc accept t27-rerun-raw hi t27-invalidate]) (exact (Eq.trans (sl-comp-upd x w _ _) h)))
    (case [false] (simp only [t27-rerun hc accept t27-rerun-raw hi t27-restart])
      (exact (sl-mark-from x _ c (Eq.trans (sl-comp-upd x _ _ _) (Eq.trans (sl-comp-upd x w _ _) h)))))))
(a/theorem sl-t3-create [x :- Nat, w :- World, st :- Nat, c :- Nat, ins :- (List Nat), body :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t3-create w st c ins body))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t3-create ht refuse]) (exact h)
  (cases hg (create-ok w c))
  (simp only [t3-create ht hg refuse]) (exact h)
  (simp only [t3-create ht hg accept])
  (exact (sl-run-upd x _ _ _ (keeps-run-tick x) (Eq.trans (sl-comp-upd x _ _ _) (sl-create-comp-raw x w c _ ins body h)))))

(a/theorem sl-t3-create-top [x :- Nat, w :- World, sc :- Nat, c :- Nat, ins :- (List Nat), body :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t3-create-top w sc c ins body))) true))
  (intro h)
  (cases hg (Bool.and (create-ok w c) (scope-open-at w sc)))
  (simp only [t3-create-top hg refuse]) (exact h)
  (simp only [t3-create-top hg accept]) (exact (sl-create-comp-raw x w c sc ins body h)))

(a/theorem sl-consume-entry [x :- Nat, w :- World, e :- EdgeRow]
  (= (i10-slice-at x (consume-entry w e)) (i10-slice-at x w))
  (cases hf (deb-final w (:debtor e)))
  (all_goals (cases hc (body-entry w e)))
  (all_goals (simp only [consume-entry hc hf sl-edge-upd sl-remove-edge])))

(a/theorem sl-cancel-pred [x :- Nat, w :- World, c :- CompRow]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (cancel-pred w c)) true))
  (intro h) (exact (sl-run-cascade x _ _ (Eq.trans (sl-drop-edges x _ _) (sl-run-cascade x w _ h)))))

(a/theorem sl-cut-suffix [x :- Nat, w :- World, c :- Nat, has :- Bool, cut :- Nat, cid :- Nat]
  (= (i10-slice-at x (cut-suffix w c has cut cid)) (i10-slice-at x w))
  (simp only [cut-suffix sl-comp-upd sl-drop-edges]))

(a/theorem sl-new-run-of [x :- Nat, w :- World, c :- CompRow, ei :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (new-run-of w c ei)) true))
  (intro h) (simp only [new-run-of sl-comp-upd]) (exact (sl-add-run-scope x w _ _ _ _ h)))

(a/theorem sl-t11-dispatch [x :- Nat, w :- World, cid :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t11-dispatch w cid fresh))) true))
  (intro h)
  (cases hc (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [t11-dispatch hc refuse]) (exact h)
  (cases hg (dispatchable w c fresh))
  (simp only [t11-dispatch hc hg refuse]) (exact h)
  (simp only [t11-dispatch hc hg accept])
  (have h1 := (sl-cancel-pred x w c h))
  (cases hfresh (comp-find (cancel-pred w c) (:id c)))
  (case' [some current]) (case' [none])
  (simp only [dispatch-raw hfresh]) (exact h1)
  (cases he (entry-edge (cancel-pred w c) (:id current))) (case' [some e]) (case' [none])
  (simp only [dispatch-raw hfresh dispatch-selected he]) (exact (sl-new-run-of x _ current _ (Eq.trans (sl-cut-suffix x _ _ _ _ _) h1)))
  (simp only [dispatch-raw hfresh dispatch-selected he])
  (exact (sl-new-run-of x _ current _ (Eq.trans (sl-consume-entry x _ e) (Eq.trans (sl-cut-suffix x _ _ _ _ _) h1)))))

(a/theorem sl-settle-edge [x :- Nat, changed :- Bool, ver :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (settle-edge changed ver w y)) true))
  (intro h)
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [settle-edge hf]) (exact h)
  (simp only [settle-edge hf sl-unmark-edge])
  (cases hp (Nat.beq (:phase e) ph-armed))
  (simp only [hp]) (exact h)
  (cases hc (Bool.or (edge-behind ver e) (member-current w e)))
  (simp only [hp hc]) (exact h)
  (simp only [hp hc]) (exact (sl-fire-dep x w e h)))

(a/theorem sl-settle-one [x :- Nat, w :- World, d :- Nat, changed :- Bool]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (settle-one w d changed)) true))
  (intro h) (simp only [settle-one settle-host])
  (exact (sl-fold-fire x _ _ _ (nat-fold-pres (i10-slice-at x) (settle-edge changed (deb-version w d))
                                  (sl-settle-edge x changed (deb-version w d)) _ w h))))

(a/theorem sl-settle-loop [x :- Nat, fuel :- (List Nat)]
  (forall [w :- World, q :- (List Nat)] (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (settle-loop fuel w q))) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w q hw) (simp only [settle-loop]) (exact hw)
  (intros w q hw)
  (cases q)
  (simp only [settle-loop]) (exact hw)
  (rename_i d t)
  (simp only [settle-loop])
  (exact (ih _ _ (sl-settle-one x w d false hw))))

(a/theorem sl-settle [x :- Nat, w :- World, d :- Nat, changed :- Bool]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (settle w d changed)) true))
  (intro h)
  (cases hr (ready-id w d))
  (simp only [settle hr]) (exact h)
  (simp only [settle hr settle-res])
  (exact (sl-settle-loop x (settle-fuel w) _ _ (sl-settle-one x w d changed h))))

(a/theorem sl-finalize-if-final [x :- Nat, w :- World, d :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (finalize-if-final w d)) true))
  (intro h)
  (cases hf (deb-final w d))
  (simp only [finalize-if-final hf]) (exact h)
  (simp only [finalize-if-final hf]) (exact (sl-t10-finalize-debtor x w d h)))

(a/theorem sl-complete-body [x :- Nat, w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (complete-body w r res chg))) true))
  (intro h)
  (cases hc (comp-find w (:of r)))
  (case [none]
    (cases ht (task-find w (:of r)))
    (case [none] (simp only [complete-body hc ht]) (exact h))
    (case [some k]
      (simp only [complete-body hc ht complete-task])
      (exact (sl-fold-fire x _ _ _ (sl-fold-frame x res-cancel (sl-res-cancel x) _ _ (Eq.trans (sl-task-upd x w _ _) h))))))
  (case [some c]
    (cases he (Nat.beq (:epoch r) (:epoch c)))
    (case [false] (simp only [complete-body hc he]) (exact h))
    (case [true]
      (simp only [complete-body hc he complete-comp cancel-res])
      (exact (sl-settle x _ _ _ (Eq.trans (sl-drop-edges x _ (keep-completed-edge c)) (sl-fold-frame x res-cancel (sl-res-cancel x) _ _ (Eq.trans (sl-comp-upd x w _ _) h))))))))

(a/theorem sl-retire-after [x :- Nat, w :- World, rid :- Nat]
  (= (i10-slice-at x (retire-after w rid)) (i10-slice-at x w))
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [retire-after hf])
  (cases hr (retirable r))
  (all_goals (simp only [retire-after hf hr sl-cleanup-set])))

(a/theorem sl-t12-complete [x :- Nat, w :- World, st :- Nat, tag :- Nat, v :- Nat, chg :- Bool]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t12-complete w st tag v chg))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t12-complete ht refuse]) (exact h)
  (cases hn (run-normal r))
  (simp only [t12-complete ht hn refuse]) (exact h)
  (simp only [t12-complete ht hn accept])
  (apply (sl-oblig-done x _ _ _))
  (simp only [complete-raw])
  (have h1 := (sl-run-upd x w (:id r) run-complete-row (keeps-run-complete-row x) h))
  (have h2 := (sl-complete-body x _ r (RunResult.mk tag v) chg h1))
  (exact (sl-finalize-if-final x _ _ (sl-run-cascade x _ _ (Eq.trans (sl-retire-after x _ _) h2)))))


;; ---- Z#77 T28 retire-run: no run gains the slice
(a/theorem keeps-run-drop-fins [x :- Nat] (keeps-slice x run-drop-fins)
  (unfold keeps-slice) (intros r h) (simp only [slice-only run-drop-fins Bool.not_false Bool.true_or]))
(a/theorem sl-ack-if [x :- Nat, rid :- Nat, w :- World, z :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (ack-if rid w z)) true))
  (intro h)
  (cases hu (tbl-all (no-debtor z) (:edges w)))
  (case [false] (simp only [ack-if hu]) (exact h))
  (case [true] (simp only [ack-if hu]) (exact (sl-ack-raw x w z rid h))))
(a/theorem sl-retire-pre [x :- Nat, w :- World, r :- RunRow]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (retire-pre w r)) true))
  (intro h)
  (have h1 (= (i10-slice-at x (cancel-acts w (:id r))) true))
  (simp only [cancel-acts]) (exact (sl-fold-frame x drop-act (sl-drop-act x) _ _ h))
  (have h2 := (nat-fold-pres (i10-slice-at x) (ack-if (:id r)) (fn [w2 :- World, y :- Nat] (sl-ack-if x (:id r) w2 y)) (:resources r) _ h1))
  (simp only [retire-pre]) (exact (sl-run-upd x _ _ _ (keeps-run-drop-fins x) h2)))
(a/theorem sl-complete-raw [x :- Nat, w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (complete-raw w r res chg)) true))
  (intro h)
  (simp only [complete-raw])
  (have h1 := (sl-run-upd x w (:id r) run-complete-row (keeps-run-complete-row x) h))
  (have h2 := (sl-complete-body x _ r res chg h1))
  (exact (sl-finalize-if-final x _ _ (sl-run-cascade x _ _ (Eq.trans (sl-retire-after x _ _) h2)))))
(a/theorem sl-retire-one [x :- Nat, v :- Nat, w :- World, rid :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (retire-one v w rid)) true))
  (intro h)
  (cases hf (run-find w rid))
  (case [none] (simp only [retire-one hf]) (exact h))
  (case [some r]
    (have hp := (sl-retire-pre x w r h))
    (cases hf1 (run-find (retire-pre w r) rid))
    (case [none] (simp only [retire-one hf hf1]) (exact hp))
    (case [some r1]
      (cases ha (Bool.and (run-alive r1) (run-of-local (retire-pre w r) r1)))
      (case [true] (simp only [retire-one hf hf1 ha]) (exact (sl-complete-raw x _ r1 _ _ hp)))
      (case [false] (simp only [retire-one hf hf1 ha]) (exact (sl-t13-retire x _ _ hp))))))
(a/theorem sl-t28-retire-local [x :- Nat, w :- World, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t28-retire-local w v))) true))
  (intro h)
  (cases hm (tbl-any (run-of-local w) (:runs w)))
  (case [false] (simp only [t28-retire-local hm refuse]) (exact h))
  (case [true] (simp only [t28-retire-local hm accept])
    (exact (sl-oblig-locals x _ (nat-fold-pres (i10-slice-at x) (retire-one v) (sl-retire-one x v) (local-order w) w h)))))

;; ---- engine.clj Parts F, F2

(a/theorem sl-await-step [x :- Nat, r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, acc :- AwAcc, d :- Nat]
  (=> (= (i10-slice-at x (:world acc)) true) (= (i10-slice-at x (:world (await-step r a mode k acc d))) true))
  (intro h)
  (cases hd (as-dep (:world acc) r d))
  (case [false]
    (simp only [await-step hd sl-insert-edge-checked]) (exact h))
  (case [true]
    (cases hs (site-edge (:edges (:world acc)) (:of r) (:effect-index r) d))
    (case [none]
      (simp only [await-step hd hs await-new-dep sl-comp-upd])
      (exact (sl-raise-run x _ (:of r) d (Eq.trans (sl-insert-edge-checked x _ _) h))))
    (case [some e]
      (simp only [await-step hd hs sl-comp-upd sl-edge-upd]) (exact h))))

(a/theorem sl-await-wire [x :- Nat, r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, ds :- (List Nat)]
  (forall [acc :- AwAcc] (=> (= (i10-slice-at x (:world acc)) true) (= (i10-slice-at x (:world (await-wire r a mode k acc ds))) true)))
  (induction ds)
  (case' [cons d t ih])
  (case' [nil])
  (intros acc h) (simp only [await-wire]) (exact h)
  (intros acc h) (simp only [await-wire]) (exact (ih _ (sl-await-step x r a mode k acc d h))))

(a/theorem sl-fast-fill [x :- Nat, ps :- (List DE), w :- World, d :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (fast-fill ps w d)) true))
  (intro h)
  (cases hr (fast-ready w d))
  (simp only [fast-fill hr]) (exact h)
  (cases hm (still-member w (pair-edge d ps)))
  (simp only [fast-fill hr hm]) (exact h)
  (simp only [fast-fill hr hm]) (exact (sl-fire-edge x _ w _ h)))

(a/theorem sl-park-if [x :- Nat, w :- World, a :- Nat, rid :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (park-if w a rid)) true))
  (intro h)
  (cases ha (act-has w a))
  (simp only [park-if ha]) (exact h)
  (simp only [park-if ha]) (exact (sl-run-upd x w rid run-park-row (keeps-run-park-row x) h)))

(a/theorem sl-await-raw [x :- Nat, w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (await-raw w r ds mode k mine)) true))
  (intro h)
  (have h0 (= (i10-slice-at x (await-pre w r ds mode k mine)) true))
  (simp only [await-pre])
  (exact (nat-fold-pres (i10-slice-at x) demand-reactive (sl-demand-reactive x) _ _
           (Eq.trans (sl-bump x _) (Eq.trans (sl-act-ins x _ _) (sl-run-upd x w _ _ (keeps-run-tick x) h)))))
  (have h1 (= (i10-slice-at x (:world (await-acc w r ds mode k mine))) true))
  (exact (sl-await-wire x r (:next-id w) mode k (nat-distinct ds)
           (AwAcc.mk (await-pre w r ds mode k mine) (List.nil DE) true) h0))
  (simp only [await-raw await-post])
  (exact (nat-fold-pres (i10-slice-at x) finalize-if-final (sl-finalize-if-final x) _ _
           (sl-park-if x _ _ _ (nat-fold-pres (i10-slice-at x) (fast-fill (:pairs (await-acc w r ds mode k mine)))
                                  (sl-fast-fill x (:pairs (await-acc w r ds mode k mine))) _ _
                                  (Eq.trans (sl-act-upd x _ _ _) h1))))))

(a/theorem sl-t6-await [x :- Nat, w :- World, st :- Nat, ds :- (List Nat), mode :- Nat, k :- Nat, fresh :- Nat, mine :- (List Nat)]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t6-await w st ds mode k fresh mine))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t6-await ht refuse]) (exact h)
  (cases hg (Bool.and (await-ok w r ds mode fresh) (:ok (await-acc w r ds mode k mine))))
  (simp only [t6-await ht hg refuse]) (exact h)
  (simp only [t6-await ht hg accept]) (exact (sl-await-raw x w r ds mode k mine h)))

(a/theorem sl-host-await-dem [x :- Nat, w :- World, d :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (host-await-dem w d)) true))
  (intro h) (simp only [host-await-dem])
  (exact (sl-demand-reactive x _ d (Eq.trans (sl-insert-edge-checked x w _) h))))

(a/theorem sl-t22-host-await [x :- Nat, w :- World, d :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t22-host-await w d fresh))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (deb-exists w d)))
  (simp only [t22-host-await hg refuse]) (exact h)
  (simp only [t22-host-await hg accept])
  (have h1 := (sl-host-await-dem x w d h))
  (cases hr (fast-ready (host-await-dem w d) d))
  (simp only [host-await-raw hr]) (exact h1)
  (simp only [host-await-raw hr]) (exact (sl-fire-edge x _ _ _ h1)))

(a/theorem sl-t22-host-unawait [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t22-host-unawait w y))) true))
  (intro h)
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [t22-host-unawait hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:kind e) ek-wait) (Nat.beq (:creditor e) 0)))
  (simp only [t22-host-unawait hf hg refuse]) (exact h)
  (simp only [t22-host-unawait hf hg accept sl-remove-edge]) (exact h))

(a/theorem sl-t8-observe-any-kind [x :- Nat, w :- World, d :- Nat, cb :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t8-observe-any-kind w d cb fresh))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (edge-ok-in w (observe-edge w d cb))))
  (simp only [t8-observe-any-kind hg refuse]) (exact h)
  (simp only [t8-observe-any-kind hg accept])
  (have h1 := (sl-demand-reactive x _ d (Eq.trans (sl-insert-edge-fresh x w (observe-edge w d cb)) h)))
  (cases hr (observe-ready (demand-reactive (insert-edge-fresh w (observe-edge w d cb)) d) d))
  (simp only [observe-raw hr]) (exact h1)
  (simp only [observe-raw hr]) (exact (sl-fire-edge x _ _ _ h1)))

(a/theorem sl-t8-observe [x :- Nat, w :- World, d :- Nat, cb :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t8-observe w d cb fresh))) true))
  (intro h)
  (cases hs (source-kind-at w sk-stream d))
  (simp only [t8-observe hs]) (exact (sl-t8-observe-any-kind x w d cb fresh h))
  (simp only [t8-observe hs refuse]) (exact h))

(a/theorem sl-new-pub-handle [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (new-pub-handle w y))) true))
  (intro h)
  (cases hp (pub-find w y)) (case' [some p]) (case' [none])
  (simp only [new-pub-handle hp refuse]) (exact h)
  (cases hh (Nat.beq (:handles p) 0))
  (all_goals (simp only [new-pub-handle hp hh refuse accept sl-pub-upd]))
  (all_goals (exact h)))

(a/theorem sl-new-source-handle [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (new-source-handle w y))) true))
  (intro h)
  (cases hs (source-find w y)) (case' [some s]) (case' [none])
  (simp only [new-source-handle hs]) (exact (sl-new-pub-handle x w y h))
  (cases hh (Nat.beq (:handles s) 0))
  (all_goals (simp only [new-source-handle hs hh refuse accept sl-source-upd]))
  (all_goals (exact h)))

(a/theorem sl-new-task-handle [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (new-task-handle w y))) true))
  (intro h)
  (cases ht (task-find w y)) (case' [some t]) (case' [none])
  (simp only [new-task-handle ht]) (exact (sl-new-source-handle x w y h))
  (cases hh (Nat.beq (:handles t) 0))
  (all_goals (simp only [new-task-handle ht hh refuse accept sl-task-upd]))
  (all_goals (exact h)))

(a/theorem sl-t-reject [x :- Nat, w :- World, st :- Nat, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-reject w st y))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-reject ht refuse]) (exact h))
  (case [some r]
    (cases hc (comp-find w (:of r)))
    (case [none] (simp only [t-reject ht hc refuse]) (exact h))
    (case [some c]
      (cases hg (Bool.and (Bool.not (:idle c)) (reach-mem y (created-ids (:basis c)))))
      (case [false] (simp only [t-reject ht hc hg refuse]) (exact h))
      (case [true] (simp only [t-reject ht hc hg accept]) (exact (Eq.trans (sl-comp-upd x w _ _) h))))))

(a/theorem sl-t-handle-new [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-handle-new w y))) true))
  (intro h)
  (cases hc (comp-find w y)) (case' [some c]) (case' [none])
  (simp only [t-handle-new hc]) (exact (sl-new-task-handle x w y h))
  (cases hh (Nat.beq (:handles c) 0))
  (simp only [t-handle-new hc hh refuse]) (exact h)
  (cases ht (:tomb c))
  (all_goals (simp only [t-handle-new hc hh ht refuse accept sl-comp-upd]))
  (all_goals (exact h)))
(a/theorem sl-t-handle-new-own [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-handle-new-own w y))) true))
  (intro h)
  (cases hi (inherited w y))
  (simp only [t-handle-new-own hi]) (exact (sl-t-handle-new x w y h))
  (simp only [t-handle-new-own hi refuse]) (exact h))
(a/theorem sl-t-handle-drop [x :- Nat, w :- World, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-handle-drop w y))) true))
  (intro h)
  (cases hi (inherited w y))
  (simp only [t-handle-drop hi]) (exact (sl-t19 x w y h))
  (simp only [t-handle-drop hi refuse]) (exact h))

(a/theorem sl-t-deliver [x :- Nat, w :- World, s :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-deliver w s v))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t-deliver hf refuse]) (exact h)
  (cases hd (deliverable sr))
  (simp only [t-deliver hf hd refuse]) (exact h)
  (simp only [t-deliver hf hd accept deliver-raw deliver-fire])
  (exact (sl-t10-finalize-debtor x _ s (sl-fold-fire x _ _ _ (sl-fold-fire x _ _ _ (Eq.trans (sl-source-upd x w s _) h))))))

(a/theorem sl-serve-or [x :- Nat, w :- World, s :- Nat, res :- RunResult, keep :- (=> SourceRow SourceRow)]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (serve-or w s res keep)) true))
  (intro h)
  (cases hw (Nat.beq (oldest-waiter w s) 0))
  (simp only [serve-or hw]) (exact (sl-fire-edge x _ w _ h))
  (simp only [serve-or hw sl-source-upd]) (exact h))

(a/theorem sl-t-post [x :- Nat, w :- World, s :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-post w s v))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t-post hf refuse]) (exact h)
  (cases hk (open-kind sk-mailbox sr))
  (simp only [t-post hf hk refuse]) (exact h)
  (simp only [t-post hf hk accept post-raw]) (exact (sl-serve-or x _ s _ _ (Eq.trans (sl-source-upd x w s _) h))))

(a/theorem sl-t-release [x :- Nat, w :- World, s :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-release w s))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t-release hf refuse]) (exact h)
  (cases hk (releasable sr))
  (simp only [t-release hf hk refuse]) (exact h)
  (simp only [t-release hf hk accept release-raw]) (exact (sl-serve-or x _ s _ _ (Eq.trans (sl-source-upd x w s _) h))))

(a/theorem sl-t-take [x :- Nat, w :- World, st :- Nat, s :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-take w st s k fresh))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-take ht refuse]) (exact h))
  (case [some r]
    (cases hf (source-find w s))
    (case [none] (simp only [t-take ht hf refuse]) (exact h))
    (case [some sr]
      (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (takeable sr))))
      (case [false] (simp only [t-take ht hf hg refuse]) (exact h))
      (case [true]
        (cases ha (take-ready w r sr))
        (case [false]
          (simp only [t-take ht hf hg ha accept take-park])
          (exact (sl-run-upd x _ _ _ (keeps-run-tick-park x)
                   (Eq.trans (sl-insert-edge-checked x _ _) (Eq.trans (sl-bump x _) (Eq.trans (sl-act-ins x w _) h))))))
        (case [true]
          (simp only [t-take ht hf hg ha accept take-now sl-bump])
          (exact (sl-run-upd x _ _ _ (keeps-run-tick x) (Eq.trans (sl-source-upd x w s _) h))))))))

;; Z#55: arm = the resource (arm-raw), then the park on its wait edge (take-park)
(a/theorem sl-t17-arm [x :- Nat, w :- World, st :- Nat, kind :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t17-arm w st kind k fresh))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t17-arm ht refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (arm-allowed w r kind))))
  (simp only [t17-arm ht hg refuse]) (exact h)
  (have h0 := (arm-pub-frame (i10-slice-at x) (fn [w2 :- World, v :- (List PubRow)] (Eq.refl (i10-slice-at x w2))) w kind (:next-id w) h))
  (have h1 (= (i10-slice-at x (arm-raw (arm-pub w kind (:next-id w)) r kind)) true))
  (simp only [arm-raw])
  (exact (sl-run-upd x _ _ _ (keeps-run-arm x _) (Eq.trans (sl-bump x _) (Eq.trans (sl-resource-ins x _ _) h0))))
  (simp only [t17-arm ht hg accept arm-park take-park])
  (exact (sl-run-upd x _ _ _ (keeps-run-tick-park x)
           (Eq.trans (sl-insert-edge-checked x _ _) (Eq.trans (sl-bump x _) (Eq.trans (sl-act-ins x _ _) h1))))))

(a/theorem sl-t-finally-enter [x :- Nat, w :- World, st :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-finally-enter w st))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-finally-enter ht refuse]) (exact h)
  (cases hg (region-open-ok r))
  (simp only [t-finally-enter ht hg refuse]) (exact h)
  (simp only [t-finally-enter ht hg accept]) (exact (sl-run-upd x w _ _ (keeps-run-fin-push x _) h)))

(a/theorem sl-t-finally-exit [x :- Nat, w :- World, st :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-finally-exit w st))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-finally-exit ht refuse]) (exact h))
  (case [some r]
    (cases he (finally-exit-refused (:finalizers r)))
    (case [true] (simp only [t-finally-exit ht he refuse]) (exact h))
    (case [false] (simp only [t-finally-exit ht he accept]) (exact (sl-run-upd x w _ _ (keeps-run-fin-exit x) h)))))

(a/theorem sl-t-finally-leave [x :- Nat, w :- World, st :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-finally-leave w st))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-finally-leave ht refuse]) (exact h))
  (case [some r]
    (cases he (finally-leave-refused (:finalizers r)))
    (case [true] (simp only [t-finally-leave ht he refuse]) (exact h))
    (case [false] (simp only [t-finally-leave ht he accept]) (exact (sl-run-upd x w _ _ (keeps-run-fin-pop x) h)))))

(a/theorem sl-t-slice-exit [x :- Nat, w :- World, rid :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-slice-exit w rid))) true))
  (intro h)
  (cases hf (run-find w rid))
  (case [none] (simp only [t-slice-exit hf refuse]) (exact h))
  (case [some r]
    (cases hg (exit-ready r))
    (case [false] (simp only [t-slice-exit hf hg refuse]) (exact h))
    (case [true]
      (simp only [t-slice-exit hf hg accept])
      (exact (sl-t13-retire x _ _ (sl-run-upd x w _ _ (keeps-run-fin-pop-end x) h))))))

(a/theorem sl-t14-host-cancel [x :- Nat, w :- World, rid :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t14-host-cancel w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t14-host-cancel hf refuse]) (exact h)
  (cases hg (host-cancel-ok w r))
  (cases hd (host-cancel-done w r))
  (simp only [t14-host-cancel hf hg cancel-done hd refuse]) (exact h)
  (simp only [t14-host-cancel hf hg cancel-done hd accept]) (exact (sl-run-cascade x w _ h))
  (simp only [t14-host-cancel hf hg]) (exact (sl-t14-cancel x w rid false h)))

(a/theorem sl-t-open-scope [x :- Nat, w :- World, st :- Nat, s :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-open-scope w st s))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-open-scope ht refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq s (:next-id w)) (open-ok w r)))
  (all_goals (simp only [t-open-scope ht hg refuse accept sl-bump sl-scope-ins]))
  (all_goals (exact h)))

(a/theorem sl-t-close-scope [x :- Nat, w :- World, s :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-close-scope w s))) true))
  (intro h)
  (cases hg (scope-explicit-at w s))
  (simp only [t-close-scope hg close-absent-world]) (exact h)
  (simp only [t-close-scope hg]) (exact (sl-t16-close-scope x w s h)))

(a/theorem sl-t-detach [x :- Nat, w :- World, k :- Nat, s :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-detach w k s))) true))
  (intro h)
  (cases hf (task-find w k)) (case' [some t]) (case' [none])
  (simp only [t-detach hf refuse]) (exact h)
  (cases hg (detach-ok w t s))
  (simp only [t-detach hf hg refuse]) (exact h)
  (simp only [t-detach hf hg accept remove-empty-at detach-move])
  (exact (sl-remove-if-empty x _ _ (Eq.trans (sl-scope-upd x _ _ _) (Eq.trans (sl-task-upd x w _ _) h)))))

(a/theorem sl-zero-handles [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (zero-handles w)) true))
  (intro h) (simp only [zero-handles])
  (have hc (forall [w2 :- World, y :- Nat] (= (i10-slice-at x (comp-zero-handles w2 y)) (i10-slice-at x w2))))
  (intros w2 y) (simp only [comp-zero-handles sl-comp-upd])
  (have ht (forall [w2 :- World, y :- Nat] (= (i10-slice-at x (task-zero-handles w2 y)) (i10-slice-at x w2))))
  (intros w2 y) (simp only [task-zero-handles sl-task-upd])
  (have hs (forall [w2 :- World, y :- Nat] (= (i10-slice-at x (source-zero-handles w2 y)) (i10-slice-at x w2))))
  (intros w2 y) (simp only [source-zero-handles sl-source-upd])
  (have hp (forall [w2 :- World, y :- Nat] (= (i10-slice-at x (pub-zero-handles w2 y)) (i10-slice-at x w2))))
  (intros w2 y) (simp only [pub-zero-handles sl-pub-upd])
  (have hr (forall [w2 :- World, y :- Nat] (= (i10-slice-at x (router-zero-handles w2 y)) (i10-slice-at x w2))))
  (intros w2 y) (simp only [router-zero-handles sl-router-upd])
  (exact (sl-fold-frame x router-zero-handles hr _ _ (sl-fold-frame x pub-zero-handles hp _ _ (sl-fold-frame x source-zero-handles hs _ _
           (sl-fold-frame x task-zero-handles ht _ _ (sl-fold-frame x comp-zero-handles hc w _ h)))))))
(a/theorem sl-inherit-zero [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (inherit-zero w)) true))
  (intro h) (simp only [inherit-zero])
  (have hc (forall [w2 :- World, y :- Nat] (= (i10-slice-at x (comp-zero-handles w2 y)) (i10-slice-at x w2))))
  (intros w2 y) (simp only [comp-zero-handles sl-comp-upd])
  (have ht (forall [w2 :- World, y :- Nat] (= (i10-slice-at x (task-zero-handles w2 y)) (i10-slice-at x w2))))
  (intros w2 y) (simp only [task-zero-handles sl-task-upd])
  (have hs (forall [w2 :- World, y :- Nat] (= (i10-slice-at x (source-zero-handles w2 y)) (i10-slice-at x w2))))
  (intros w2 y) (simp only [source-zero-handles sl-source-upd])
  (have hr (forall [w2 :- World, y :- Nat] (= (i10-slice-at x (router-zero-handles w2 y)) (i10-slice-at x w2))))
  (intros w2 y) (simp only [router-zero-handles sl-router-upd])
  (exact (sl-fold-frame x router-zero-handles hr _ _ (sl-fold-frame x source-zero-handles hs _ _
           (sl-fold-frame x task-zero-handles ht _ _ (sl-fold-frame x comp-zero-handles hc w _ h))))))

(a/theorem sl-close-scope-keep [x :- Nat, ks :- (List Nat), w :- World, s :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (close-scope-keep ks w s)) true))
  (intro h)
  (cases hs (scope-has w s))
  (simp only [close-scope-keep hs]) (exact h)
  (simp only [close-scope-keep hs t16-close-with-subtree])
  (exact (sl-remove-if-empty x _ _ (sl-close-local x w _ h))))
(a/theorem sl-done-res-cancel [x :- Nat, w :- World, rid :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (done-res-cancel w rid)) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [done-res-cancel hf]) (exact h)
  (cases hd (run-done-normal r))
  (simp only [done-res-cancel hf hd]) (exact h)
  (simp only [done-res-cancel hf hd cancel-res]) (exact (sl-fold-frame x res-cancel (sl-res-cancel x) _ _ h)))
(a/theorem sl-t21-release-world [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t21-release-world w))) true))
  (intro h)
  (cases hr (:released w))
  (simp only [t21-release-world hr accept release-world-raw wind-close wind-start sl-set-winding])
  (exact (sl-oblig-sweep x _ (sl-run-cascade x _ _ (nat-fold-pres (i10-slice-at x) _ (sl-close-scope-keep x _) _ _
           (nat-fold-pres (i10-slice-at x) done-res-cancel (sl-done-res-cancel x) _ _ (sl-zero-handles x _
           (Eq.trans (sl-set-base x _ _) (Eq.trans (sl-set-pending-act x _ _) (Eq.trans (sl-set-pins x _ _)
             (Eq.trans (sl-drop-edges x _ _) (Eq.trans (sl-set-released x _ _) (Eq.trans (sl-set-winding x w _) h))))))))))))
  (simp only [t21-release-world hr refuse]) (exact h))

;; Item.inherit: set-pubs and set-pending-act only
(a/theorem sl-t-inherit [x :- Nat, w :- World, z :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-inherit w z))) true))
  (intro h)
  (cases hr (:released w))
  (simp only [t-inherit hr accept inherit-raw]) (exact (Eq.trans (sl-set-pending-act x _ _) (Eq.trans (sl-set-pubs x _ _) (sl-inherit-zero x w h))))
  (simp only [t-inherit hr refuse]) (exact h))
;; S4: the activation's owed obligations (the unborn mark cleared), then T18
(a/theorem sl-act-owed [x :- Nat, w :- World]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (act-owed w)) true))
  (intro h) (simp only [act-owed])
  (exact (nat-fold-pres (i10-slice-at x) oblig-running (sl-oblig-running x) _ _ (Eq.trans (sl-set-owed x _ _) (Eq.trans (sl-set-unborn x w _) h)))))
(a/theorem sl-t-resource-fire [x :- Nat, w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-resource-fire w z tag v))) true))
  (intro h)
  (cases hd (act-due w z))
  (case [false] (simp only [t-resource-fire hd]) (exact (sl-t18-resource-fire x w z tag v h)))
  (case [true]
    (cases ha (:accepted (t18-resource-fire (act-owed w) z tag v)))
    (case [false] (simp only [t-resource-fire hd ha refuse]) (exact h))
    (case [true] (simp only [t-resource-fire hd ha]) (exact (sl-t18-resource-fire x _ z tag v (sl-act-owed x w h))))))

(a/theorem sl-t1-create-nonstream [x :- Nat, w :- World, st :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t1-create-nonstream w st kind v fresh))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t1-create-nonstream ht refuse]) (exact h))
  (case [some r]
    (cases ho (readopt-source w r fresh))
    (case [none]
      (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (source-kind-ok kind)))
      (case [false] (simp only [t1-create-nonstream ht ho hg refuse]) (exact h))
      (case [true]
        (simp only [t1-create-nonstream ht ho hg accept create-source-in-run])
        (exact (sl-run-upd x _ _ _ (keeps-run-tick x)
                 (Eq.trans (sl-record-basis x _ r _) (Eq.trans (sl-bump x _) (Eq.trans (sl-source-ins x w _) h)))))))
    (case [some sx]
      (cases hk (source-compatible sx kind v))
      (case [false] (simp only [t1-create-nonstream ht ho hk refuse]) (exact h))
      (case [true] (simp only [t1-create-nonstream ht ho hk accept]) (exact (sl-respawn-raw x w r fresh h))))))

(a/theorem sl-t-create-link [x :- Nat, w :- World, st :- Nat, l :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-create-link w st l))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-create-link ht refuse]) (exact h))
  (case [some r]
    (cases ho (readopt-source w r l))
    (case [none]
      (cases hg (Nat.beq l (:next-id w)))
      (case [false] (simp only [t-create-link ht ho hg refuse]) (exact h))
      (case [true]
        (simp only [t-create-link ht ho hg accept create-link-in-run])
        (exact (sl-run-upd x _ _ _ (keeps-run-tick x)
                 (Eq.trans (sl-record-basis x _ r _) (Eq.trans (sl-bump x _) (Eq.trans (sl-source-ins x w _) h)))))))
    (case [some sx]
      (cases hk (Nat.beq (:kind sx) sk-link))
      (case [false] (simp only [t-create-link ht ho hk refuse]) (exact h))
      (case [true] (simp only [t-create-link ht ho hk accept]) (exact (sl-respawn-raw x w r l h))))))

(a/theorem sl-t-create-link-top [x :- Nat, w :- World, sc :- Nat, l :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-create-link-top w sc l))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq l (:next-id w)) (scope-open-at w sc)))
  (simp only [t-create-link-top hg refuse]) (exact h)
  (simp only [t-create-link-top hg accept sl-bump sl-source-ins]) (exact h))

(a/theorem sl-stream-rows [x :- Nat, w :- World, o :- Nat, v :- Nat]
  (= (i10-slice-at x (stream-rows w o v)) (i10-slice-at x w))
  (simp only [stream-rows sl-bump sl-source-ins]))

(a/theorem sl-t1-create-stream [x :- Nat, w :- World, st :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t1-create-stream w st v fresh))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t1-create-stream ht refuse]) (exact h))
  (case [some r]
    (cases ho (readopt-source w r fresh))
    (case [none]
      (cases hg (Nat.beq fresh (:next-id w)))
      (case [false] (simp only [t1-create-stream ht ho hg refuse]) (exact h))
      (case [true]
        (simp only [t1-create-stream ht ho hg accept create-stream-in-run])
        (exact (sl-run-upd x _ _ _ (keeps-run-tick x)
                 (Eq.trans (sl-record-basis x _ r _) (Eq.trans (sl-stream-rows x w _ _) h))))))
    (case [some sx]
      (cases hk (source-compatible sx sk-stream v))
      (case [false] (simp only [t1-create-stream ht ho hk refuse]) (exact h))
      (case [true] (simp only [t1-create-stream ht ho hk accept]) (exact (sl-respawn-raw x w r fresh h))))))

(a/theorem sl-t1-create-source [x :- Nat, w :- World, st :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t1-create-source w st kind v fresh))) true))
  (intro h)
  (cases hk (Nat.beq kind sk-stream))
  (simp only [t1-create-source hk]) (exact (sl-t1-create-nonstream x w st kind v fresh h))
  (simp only [t1-create-source hk]) (exact (sl-t1-create-stream x w st v fresh h)))

(a/theorem sl-t1-create-source-top [x :- Nat, w :- World, sc :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t1-create-source-top w sc kind v fresh))) true))
  (intro h)
  (cases hk (Nat.beq kind sk-stream))
  (simp only [t1-create-source-top hk]) (exact (sl-t1-create-nonstream-top x w sc kind v fresh h))
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (scope-open-at w sc)))
  (simp only [t1-create-source-top hk hg refuse]) (exact h)
  (simp only [t1-create-source-top hk hg accept sl-stream-rows]) (exact h))

(a/theorem sl-t-link-demand [x :- Nat, w :- World, l :- Nat, k :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-link-demand w l k))) true))
  (intro h)
  (cases hf (source-find w l)) (case' [some s]) (case' [none])
  (simp only [t-link-demand hf refuse]) (exact h)
  (cases hg (demand-ok w s l k))
  (simp only [t-link-demand hf hg refuse]) (exact h)
  (cases hk (Nat.beq k l))
  (case [true] (simp only [t-link-demand hf hg hk accept sl-source-upd]) (exact h))
  (simp only [t-link-demand hf hg hk accept link-demand-raw])
  (exact (Eq.trans (sl-source-upd x _ l _) (Eq.trans (sl-task-upd x _ _ _) (sl-spawn-rows x w _ _ _ h)))))

(a/theorem sl-t-link-realize [x :- Nat, w :- World, l :- Nat, tag :- Nat, v :- Nat, n :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-link-realize w l tag v n))) true))
  (intro h)
  (cases hf (source-find w l)) (case' [some s]) (case' [none])
  (simp only [t-link-realize hf refuse]) (exact h)
  (cases hg (link-can-realize w s tag))
  (simp only [t-link-realize hf hg refuse]) (exact h)
  (simp only [t-link-realize hf hg])
  (cases h1 (Nat.beq tag res-ok))
  (case [true]
    (cases h2 (Nat.beq n (:next-id w)))
    (case [false] (simp only [link-realize-raw h1 h2 refuse]) (exact h))
    (case [true] (simp only [link-realize-raw h1 h2 accept link-next-raw])
      (exact (sl-realize-link x _ l v false _ (Eq.trans (sl-bump x _) (Eq.trans (sl-source-ins x w _) h))))))
  (case [false]
    (cases h2 (Nat.beq n 0))
    (case [false] (simp only [link-realize-raw h1 h2 refuse]) (exact h))
    (case [true]
      (cases h3 (Nat.beq tag res-none))
      (case [true] (simp only [link-realize-raw h1 h2 h3 accept]) (exact (sl-realize-link x w l 0 false 0 h)))
      (case [false]
        (cases h4 (Nat.beq tag res-err))
        (case [false] (simp only [link-realize-raw h1 h2 h3 h4 refuse]) (exact h))
        (case [true] (simp only [link-realize-raw h1 h2 h3 h4 accept]) (exact (sl-realize-link x w l v true 0 h)))))))

(a/theorem sl-t-append [x :- Nat, w :- World, s :- Nat, v :- Nat, t :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-append w s v t))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t-append hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream sr) (Bool.and (Nat.beq t (:next-id w)) (link-pending w (:tail sr)))))
  (simp only [t-append hf hg refuse]) (exact h)
  (simp only [t-append hf hg accept append-raw])
  (exact (sl-realize-link x _ _ v false _ (Eq.trans (sl-bump x _) (Eq.trans (sl-source-ins x _ _) (Eq.trans (sl-source-upd x w s _) h))))))

(a/theorem sl-t-close [x :- Nat, w :- World, s :- Nat, tag :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-close w s tag v))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t-close hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream sr) (close-tag-ok tag)))
  (simp only [t-close hf hg refuse]) (exact h)
  (simp only [t-close hf hg accept close-raw])
  (exact (sl-close-source x _ s (sl-end-link x w _ _ v h))))


;; ---- the two scheduling choices: the slice goes to a run only when no run holds one

(a/theorem sl-enter [w :- World, y :- Nat]
  (=> (= (tbl-any run-slice (:runs w)) false) (= (i10-slice-at y (run-upd w y run-enter-row)) true))
  (intro hb)
  (have h := (slice-none y (:runs w) hb))
  (simp only [i10-slice-at run-upd set-runs])
  (have hin (forall [r :- RunRow] (=> (= (slice-only y r) true) (= (Nat.beq (run-id r) y) true) (= (slice-only y (run-enter-row r)) true))))
  (intros r hr hy) (simp only [run-id] at hy) (simp only [slice-only run-enter-row hy Bool.or_true])
  (have hout (forall [r :- RunRow] (=> (= (slice-only y r) true) (= (Nat.beq (run-id r) y) false) (= (slice-only y r) true))))
  (intros r hr hy) (exact hr)
  (exact (tbl-all-upd RunRow run-id y run-enter-row (slice-only y) (slice-only y) hin hout (:runs w) h)))

(a/theorem i10-t-schedule [w :- World, rid :- Nat]
  (=> (= (inv-i10-slice w) true) (= (inv-i10-slice (:world (t-schedule w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-schedule hf refuse]) (exact h)
  (cases hg (schedule-ok w r))
  (simp only [t-schedule hf hg refuse]) (exact h)
  (have hg2 := hg)
  (simp only [schedule-ok Bool.and_eq_true] at hg2)
  (have hb (= (tbl-any run-slice (:runs w)) false)) (exact (bnot-true _ (And.right (And.right (And.right (And.right hg2))))))
  (simp only [t-schedule hf hg accept])
  (exact (i10-slice-intro rid _ (sl-enter w rid hb))))

(a/theorem i10-t-finalize [w :- World, rid :- Nat]
  (=> (= (inv-i10-slice w) true) (= (inv-i10-slice (:world (t-finalize w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-finalize hf refuse]) (exact h)
  (cases hg (cleanup-ready w r))
  (simp only [t-finalize hf hg refuse]) (exact h)
  (have hg2 := hg)
  (simp only [cleanup-ready Bool.and_eq_true] at hg2)
  (have hb (= (tbl-any run-slice (:runs w)) false))
  (exact (bnot-true _ (And.right (And.right (And.right (And.right (And.right hg2)))))))
  (simp only [t-finalize hf hg accept])
  (exact (i10-slice-intro rid _ (sl-enter w rid hb))))

;; ---- every item, then the loser cancel, then Rule R

;; C0: the root-scope gate of the link-creating items (engine.clj `require-root-open`)
;; §4.3 routers
(a/theorem sl-router-stream-rows [x :- Nat, w :- World]
  (= (i10-slice-at x (router-stream-rows w)) (i10-slice-at x w))
  (simp only [router-stream-rows sl-source-upd sl-stream-rows]))
(a/theorem sl-terminal-link [x :- Nat, w :- World]
  (= (i10-slice-at x (terminal-link w)) (i10-slice-at x w))
  (simp only [terminal-link sl-source-upd sl-bump sl-source-ins]))
(a/theorem sl-reply-rows [x :- Nat, w :- World]
  (= (i10-slice-at x (reply-rows w)) (i10-slice-at x w))
  (simp only [reply-rows sl-bump sl-source-ins]))
(a/theorem sl-router-rows [x :- Nat, w :- World, owner :- Nat, scope :- Nat, loc :- Bool]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (router-rows w owner scope loc)) true))
  (intro h) (simp only [router-rows sl-task-upd])
  (exact (sl-spawn-rows x _ owner _ loc (Eq.trans (sl-terminal-link x _) (Eq.trans (sl-router-stream-rows x _)
           (Eq.trans (sl-router-ins x _ _) (Eq.trans (sl-bump x w) h)))))))
(a/theorem sl-t-router-create [x :- Nat, w :- World, st :- Nat, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-router-create w st y))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-router-create ht refuse]) (exact h)
  (cases hx (Nat.beq y (:next-id w)))
  (simp only [t-router-create ht hx refuse]) (exact h)
  (simp only [t-router-create ht hx accept])
  (exact (sl-run-upd x _ _ _ (keeps-run-tick x) (Eq.trans (sl-record-basis x _ r _) (sl-router-rows x w _ _ _ h)))))
(a/theorem sl-t-router-create-top [x :- Nat, w :- World, sc :- Nat, y :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-router-create-top w sc y))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq y (:next-id w)) (scope-open-at w sc)))
  (simp only [t-router-create-top hg refuse]) (exact h)
  (simp only [t-router-create-top hg accept]) (exact (sl-router-rows x w sc sc _ h)))
(a/theorem sl-t-router-sealed [x :- Nat, w :- World, y :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-router-sealed w y v))) true))
  (intro h)
  (cases hx (Nat.beq y (:next-id w)))
  (simp only [t-router-sealed hx refuse]) (exact h)
  (simp only [t-router-sealed hx accept])
  (exact (sl-end-link x _ _ true v (Eq.trans (sl-terminal-link x _) (Eq.trans (sl-router-ins x _ _) (Eq.trans (sl-bump x w) h))))))
(a/theorem sl-sub-enqueue [x :- Nat, w :- World, r :- RouterRow, d :- Nat, e :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (sub-enqueue w r d e))) true))
  (intro h)
  (cases hf (source-find w (:ctl r))) (case' [some c]) (case' [none])
  (simp only [sub-enqueue hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream c) (link-pending w (:tail c))))
  (simp only [sub-enqueue hf hg refuse]) (exact h)
  (simp only [sub-enqueue hf hg accept append-raw sl-router-upd])
  (exact (sl-realize-link x _ _ e false _ (Eq.trans (sl-bump x _) (Eq.trans (sl-source-ins x _ _) (Eq.trans (sl-source-upd x _ _ _)
           (Eq.trans (sl-reply-rows x w) h)))))))
(a/theorem sl-sub-sealed [x :- Nat, w :- World, v :- Nat, a :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (sub-sealed w v a)) true))
  (intro h) (simp only [sub-sealed sl-alias-count])
  (exact (sl-settle-reply x _ _ a (Eq.trans (sl-reply-rows x _) (sl-end-link x _ _ true v (Eq.trans (sl-terminal-link x w) h))))))
(a/theorem sl-router-sub-raw [x :- Nat, w :- World, y :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (router-sub-raw w y d dec v a))) true))
  (intro h)
  (cases hf (router-find w y)) (case' [some rx]) (case' [none])
  (simp only [router-sub-raw hf refuse]) (exact h)
  (cases h2 (Nat.beq dec 2))
  (case [true]
    (cases hd (Nat.beq d (+ (:next-id w) 1)))
    (case [false] (simp only [router-sub-raw hf h2 hd refuse]) (exact h))
    (case [true] (simp only [router-sub-raw hf h2 hd accept]) (exact (sl-sub-sealed x w v a h))))
  (case [false]
    (cases hd (Nat.beq d (:next-id w)))
    (case [false] (simp only [router-sub-raw hf h2 hd refuse]) (exact h))
    (case [true]
      (cases h0 (Nat.beq dec 0))
      (case [true]
        (cases hs (Nat.beq (:state rx) rs-running))
        (case [false] (simp only [router-sub-raw hf h2 hd h0 hs refuse]) (exact h))
        (case [true] (simp only [router-sub-raw hf h2 hd h0 hs]) (exact (sl-sub-enqueue x w rx d v h))))
      (case [false]
        (cases h1 (Nat.beq dec 1))
        (case [false] (simp only [router-sub-raw hf h2 hd h0 h1 refuse]) (exact h))
        (case [true]
          (cases hs (Nat.beq (:state rx) rs-running))
          (case [true] (simp only [router-sub-raw hf h2 hd h0 h1 hs refuse]) (exact h))
          (case [false] (simp only [router-sub-raw hf h2 hd h0 h1 hs accept sl-alias-count])
            (exact (sl-settle-reply x _ d v (Eq.trans (sl-reply-rows x w) h)))))))))
(a/theorem sl-tick-if [x :- Nat, o :- Outcome, rid :- Nat]
  (=> (= (i10-slice-at x (:world o)) true) (= (i10-slice-at x (:world (tick-if o rid))) true))
  (intro h)
  (cases ha (:accepted o))
  (simp only [tick-if ha]) (exact h)
  (simp only [tick-if ha accept]) (exact (sl-run-upd x _ rid run-tick (keeps-run-tick x) h)))
(a/theorem sl-t-router-sub [x :- Nat, w :- World, st :- Nat, y :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-router-sub w st y d dec v a))) true))
  (intro h)
  (cases h0 (Nat.beq st 0))
  (case [true] (simp only [t-router-sub h0]) (exact (sl-router-sub-raw x w y d dec v a h)))
  (case [false]
    (cases ht (tok-run w st)) (case' [some r]) (case' [none])
    (simp only [t-router-sub h0 ht refuse]) (exact h)
    (simp only [t-router-sub h0 ht]) (exact (sl-tick-if x _ (:id r) (sl-router-sub-raw x w y d dec v a h)))))
(a/theorem sl-t-router-serve [x :- Nat, w :- World, y :- Nat, d :- Nat, s :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-router-serve w y d s v))) true))
  (intro h)
  (cases hf (router-find w y)) (case' [some rx]) (case' [none])
  (simp only [t-router-serve hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.and (Nat.beq d (pending-head rx)) (Nat.blt 0 d))))
  (simp only [t-router-serve hf hg refuse]) (exact h)
  (cases hs (Nat.beq s (:next-id w)))
  (case [true] (simp only [t-router-serve hf hg hs accept])
    (exact (sl-settle-reply x _ d v (Eq.trans (sl-router-stream-rows x _) (Eq.trans (sl-router-upd x w _ _) h)))))
  (case [false]
    (cases hm (reach-mem s (:streams rx)))
    (case [false] (simp only [t-router-serve hf hg hs hm refuse]) (exact h))
    (case [true] (simp only [t-router-serve hf hg hs hm accept sl-router-upd]) (exact (sl-settle-reply x w d v h)))))
(a/theorem sl-t-router-stage [x :- Nat, w :- World, y :- Nat, tag :- Nat, v :- Nat]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-router-stage w y tag v))) true))
  (intro h)
  (cases hf (router-find w y)) (case' [some rx]) (case' [none])
  (simp only [t-router-stage hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.or (Nat.beq tag rs-ended) (Nat.beq tag rs-failed))))
  (simp only [t-router-stage hf hg refuse]) (exact h)
  (simp only [t-router-stage hf hg accept sl-router-upd]) (exact h))
(a/theorem sl-t-router-ev [x :- Nat, w :- World, y :- Nat, as :- (List Nat)]
  (=> (= (i10-slice-at x w) true) (= (i10-slice-at x (:world (t-router-ev w y as))) true))
  (intro h) (cases hr (:released w))
  (simp only [t-router-ev hr accept sl-set-ev]) (exact h)
  (simp only [t-router-ev hr refuse]) (exact h))

(a/theorem i10-gate [w :- World, b :- Bool, o :- Outcome]
  (=> (= (inv-i10-slice w) true) (= (inv-i10-slice (:world o)) true) (= (inv-i10-slice (:world (require-root-open w b o))) true))
  (intros h ho)
  (cases hg (root-open-if b w))
  (simp only [require-root-open hg refuse]) (exact h)
  (simp only [require-root-open hg]) (exact ho))
(a/theorem ra-fold [f :- (=> World Nat World), hf :- (forall [v :- World, y :- Nat] (= (ra-of (f v y)) (ra-of v))), ys :- (List Nat)]
  (forall [v :- World] (= (ra-of (nat-fold f v ys)) (ra-of v)))
  (induction ys)
  (case [nil] (intro v) (simp only [nat-fold]))
  (case [cons h t ih] (intro v) (simp only [nat-fold]) (exact (Eq.trans (ih (f v h)) (hf v h)))))
(a/theorem ra-remove-empty-at [v :- World, o :- Nat] (= (ra-of (remove-empty-at v o)) (ra-of v))
  (simp only [remove-empty-at])
  (cases he (subtree-empty v (scope-subtree v o)))
  (case [false] (simp only [remove-if-empty he]))
  (case [true] (simp only [remove-if-empty he])
    (exact (ra-fold scope-del (fn [u :- World, y :- Nat] (Eq.refl (ra-of u))) (scope-subtree v o) v))))
(a/theorem ra-t-own [w :- World, s :- Nat, m :- Nat] (= (ra-of (:world (t-own w s m))) (ra-of w))
  (cases ho (own-ok w s))
  (case [false] (simp only [t-own ho refuse]))
  (case [true] (simp only [t-own ho accept])))
(a/theorem ra-t-owned-done [w :- World, s :- Nat, c :- Nat] (= (ra-of (:world (t-owned-done w s c))) (ra-of w))
  (cases hm (tbl-any (marker-of s c) (:forks w)))
  (case [false] (simp only [t-owned-done hm refuse]))
  (case [true] (simp only [t-owned-done hm accept]) (exact (ra-remove-empty-at (fork-del w c) s))))
(a/theorem ra-t-drain [w :- World, ids :- (List Nat)] (= (ra-of (:world (t-drain w ids))) (ra-of w))
  (cases hm (tbl-any (fork-in ids) (:forks w)))
  (case [false] (simp only [t-drain hm refuse]))
  (case [true] (simp only [t-drain hm accept])
    (exact (Eq.trans (ra-fold remove-empty-at ra-remove-empty-at (owners-in ids (:forks w)) (nat-fold fork-del w ids))
                     (ra-fold fork-del (fn [u :- World, y :- Nat] (Eq.refl (ra-of u))) ids w)))))
(a/theorem ra-runs [w :- World, w2 :- World] (=> (= (ra-of w2) (ra-of w)) (= (:runs w2) (:runs w)))
  (intro e) (exact (congrArg (fn [p :- (Prod (List RunRow) (List ActRow))] (Prod.fst p)) e)))
(a/theorem ra-acts [w :- World, w2 :- World] (=> (= (ra-of w2) (ra-of w)) (= (:acts w2) (:acts w)))
  (intro e) (exact (congrArg (fn [p :- (Prod (List RunRow) (List ActRow))] (Prod.snd p)) e)))
(a/theorem i10-ra [w :- World, w2 :- World] (=> (= (ra-of w2) (ra-of w)) (= (inv-i10-slice w) true) (= (inv-i10-slice w2) true))
  (intros e h) (simp only [inv-i10-slice i10-slice-at (ra-runs w w2 e)]) (simp only [inv-i10-slice i10-slice-at] at h) (exact h))
(a/theorem i9-ra [w :- World, w2 :- World] (=> (= (ra-of w2) (ra-of w)) (= (inv-i9 w) true) (= (inv-i9 w2) true))
  (intros e h) (simp only [inv-i9 (ra-runs w w2 e) (ra-acts w w2 e)]) (simp only [inv-i9] at h) (exact h))

(a/theorem i10-transition [w :- World, it :- Item]
  (=> (= (inv-i10-slice w) true) (= (inv-i10-slice (:world (transition w it))) true))
  (intro h)
  (have hx := (i10-slice-elim w h))
  (cases it)
  (all_goals (simp only [transition]))
  (rename_i st kind v fresh) (cases hc (create-in-scope-refused w st))
  (simp only [hc]) (exact (i10-gate w _ _ h (i10-slice-intro _ _ (sl-t1-create-source _ w st kind v fresh hx))))
  (simp only [hc refuse]) (exact h)
  (rename_i sc kind v fresh) (cases hc (world-released w))
  (simp only [hc]) (exact (i10-gate w _ _ h (i10-slice-intro _ _ (sl-t1-create-source-top _ w sc kind v fresh hx))))
  (simp only [hc refuse]) (exact h)
  (exact (i10-slice-intro _ _ (sl-t2-write _ w _ _ hx)))
  (rename_i st s k fresh) (cases hc (in-cleanup w st))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t7-track _ w _ _ _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (rename_i d cb fresh) (cases hc (world-released w))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t8-observe _ w _ _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (exact (i10-slice-intro _ _ (sl-t8-unobserve _ w _ hx)))
  (exact (i10-slice-intro _ _ (sl-t9-fire _ w _ _ _ hx)))
  (exact (i10-slice-intro _ _ (sl-t15 _ w _ hx)))
  (rename_i st kind k fresh) (cases hc (arm-refused w st))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t17-arm _ w _ _ _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (exact (i10-slice-intro _ _ (sl-t-resource-fire _ w _ _ _ hx)))
  (exact (i10-slice-intro _ _ (sl-t-handle-drop _ w _ hx)))
  (rename_i x) (cases hc (world-released w))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t20-pin _ w _ hx)))
  (simp only [hc refuse]) (exact h)
  (exact (i10-slice-intro _ _ (sl-t20-unpin _ w _ hx)))
  (rename_i st c i b) (cases hc (create-refused w st))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t3-create _ w _ _ _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (cases hc (world-released w))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t3-create-top _ w _ _ _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (rename_i st b fresh ins loc) (cases hc (create-in-scope-refused w st))
  (simp only [hc]) (cases hl (spawn-local-refused w st loc))
  (simp only [hl]) (exact (i10-slice-intro _ _ (sl-t4-spawn _ w _ _ _ _ _ hx)))
  (simp only [hl refuse]) (exact h)
  (simp only [hc refuse]) (exact h)
  (cases hc (world-released w))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t4-spawn-top _ w _ _ _ _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (exact (i10-slice-intro _ _ (sl-t5-start _ w _ _ hx)))
  (rename_i st ds m k fresh mine) (cases hc (await-refused w st ds m))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t6-await _ w _ _ _ _ _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (exact (i10-slice-intro _ _ (sl-t11-dispatch _ w _ _ hx)))
  (rename_i st tag v chg) (cases hc (complete-refused w st tag))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t12-complete _ w _ _ _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (exact (i10-t-schedule w _ h))
  (rename_i d fresh) (cases hc (host-await-refused w d))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t22-host-await _ w _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (exact (i10-slice-intro _ _ (sl-t22-host-unawait _ w _ hx)))
  (cases hc (world-released w))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t-handle-new-own _ w _ hx)))
  (simp only [hc refuse]) (exact h)
  (exact (i10-slice-intro _ _ (sl-t-deliver _ w _ _ hx)))
  (exact (i10-slice-intro _ _ (sl-t-post _ w _ _ hx)))
  (rename_i st x k fresh) (cases hc (take-refused w st x))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t-take _ w _ _ _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (exact (i10-slice-intro _ _ (sl-t-release _ w _ hx)))
  (exact (i10-t-finalize w _ h))
  (exact (i10-slice-intro _ _ (sl-t14-host-cancel _ w _ hx)))
  (exact (i10-slice-intro _ _ (sl-t21-release-world _ w hx)))
  (exact (i10-slice-intro _ _ (sl-t-open-scope _ w _ _ hx)))
  (exact (i10-slice-intro _ _ (sl-t-close-scope _ w _ hx)))
  (rename_i k s) (cases hc (detach-local-refused w k s))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t-detach _ w _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (exact (i10-slice-intro _ _ (sl-t-finally-enter _ w _ hx)))
  (exact (i10-slice-intro _ _ (sl-t-finally-exit _ w _ hx)))
  (exact (i10-slice-intro _ _ (sl-t-slice-exit _ w _ hx)))
  (rename_i st l) (cases hc (create-refused w st))
  (simp only [hc]) (exact (i10-gate w _ _ h (i10-slice-intro _ _ (sl-t-create-link _ w st l hx))))
  (simp only [hc refuse]) (exact h)
  (rename_i sc l) (cases hc (world-released w))
  (simp only [hc]) (exact (i10-gate w _ _ h (i10-slice-intro _ _ (sl-t-create-link-top _ w sc l hx))))
  (simp only [hc refuse]) (exact h)
  (cases hc (world-released w))
  (simp only [hc]) (exact (i10-slice-intro _ _ (sl-t-link-demand _ w _ _ hx)))
  (simp only [hc refuse]) (exact h)
  (rename_i l tag v n) (cases hc (world-released w))
  (simp only [hc]) (exact (i10-gate w _ _ h (i10-slice-intro _ _ (sl-t-link-realize _ w l tag v n hx))))
  (simp only [hc refuse]) (exact h)
  (rename_i x v t) (cases hc (world-released w))
  (simp only [hc]) (exact (i10-gate w _ _ h (i10-slice-intro _ _ (sl-t-append _ w x v t hx))))
  (simp only [hc refuse]) (exact h)
  (exact (i10-slice-intro _ _ (sl-t-close _ w _ _ _ hx)))
  (exact (i10-slice-intro _ _ (sl-t-finally-leave _ w _ hx)))
  (rename_i s m) (exact (i10-ra w _ (ra-t-own w s m) h))
  (rename_i s c) (exact (i10-ra w _ (ra-t-owned-done w s c) h))
  (rename_i ids) (exact (i10-ra w _ (ra-t-drain w ids) h))
  (rename_i v) (exact (i10-slice-intro _ _ (sl-t28-retire-local _ w v hx)))
  (rename_i st y) (exact (i10-slice-intro _ _ (sl-t-reject _ w st y hx)))
  (rename_i c) (exact (i10-slice-intro _ _ (sl-t27-rerun _ w c hx)))
  (rename_i z) (exact (i10-slice-intro _ _ (sl-t-inherit _ w z hx)))
  (rename_i st y) (cases hc (create-in-scope-refused w st))
  (simp only [hc]) (exact (i10-gate w _ _ h (i10-slice-intro _ _ (sl-t-router-create _ w st y hx))))
  (simp only [hc refuse]) (exact h)
  (rename_i sc y) (cases hc (world-released w))
  (simp only [hc]) (exact (i10-gate w _ _ h (i10-slice-intro _ _ (sl-t-router-create-top _ w sc y hx))))
  (simp only [hc refuse]) (exact h)
  (rename_i sc y v) (cases hc (world-released w))
  (simp only [hc]) (exact (i10-gate w _ _ h (i10-slice-intro _ _ (sl-t-router-sealed _ w y v hx))))
  (simp only [hc refuse]) (exact h)
  (rename_i st y d dec v a) (cases hc (world-released w))
  (simp only [hc]) (exact (i10-gate w _ _ h (i10-slice-intro _ _ (sl-t-router-sub _ w st y d dec v a hx))))
  (simp only [hc refuse]) (exact h)
  (rename_i y d s v) (cases hc (world-released w))
  (simp only [hc]) (exact (i10-gate w _ _ h (i10-slice-intro _ _ (sl-t-router-serve _ w y d s v hx))))
  (simp only [hc refuse]) (exact h)
  (rename_i y tag v) (exact (i10-slice-intro _ _ (sl-t-router-stage _ w y tag v hx)))
  (rename_i y as) (exact (i10-slice-intro _ _ (sl-t-router-ev _ w y as hx))))

(a/theorem i10-raw [w :- World, it :- Item]
  (=> (= (inv-i10-slice w) true) (= (inv-i10-slice (:world (raw w it))) true))
  (intro h)
  (have h00 := (i10-transition w it h))
  (have h0 (= (inv-i10-slice (:world (host-guarded-transition w it))) true))
  (cases hs (host-item-refused w it))
  (simp only [host-guarded-transition hs]) (exact h00)
  (simp only [host-guarded-transition hs refuse]) (exact h)
  (cases ha (:accepted (host-guarded-transition w it)))
  (simp only [raw then-cancel-losers ha]) (exact h0)
  (simp only [raw then-cancel-losers ha accept cancel-losers])
  (exact (i10-slice-intro _ _ (sl-run-cascade _ _ _ (i10-slice-elim _ h0)))))

;; I10 (D0 half) for the step: no honest hypothesis is needed (Rule R sets no slice)
(a/theorem step-i10-slice [w :- World, it :- Item]
  (=> (= (inv-i10-slice w) true) (= (inv-i10-slice (:world (world-step w it))) true))
  (intro h)
  (have h0 := (i10-raw w it h))
  (cases ha (:accepted (raw w it)))
  (simp only [world-step then-rule-r ha]) (exact h0)
  (simp only [world-step then-rule-r ha accept])
  (exact (i10-slice-intro _ _ (sl-rule-r _ _ (i10-slice-elim _ h0)))))

(a/theorem i10-slice-empty [] (= (inv-i10-slice empty-world) true) (rfl))

;; with unique run ids (well-formed's ids-ok), inv-i10-slice is "at most one run holds the slice"
(a/theorem slice-count-zero [x :- Nat, rs :- (List RunRow)]
  (=> (= (tbl-all (slice-only x) rs) true) (= (nat-mem x (tbl-ids run-id rs)) false)
      (= (tbl-count run-slice rs) 0))
  (induction rs)
  (case' [cons h t ih])
  (case' [nil])
  (intros ha hm) (simp [tbl-count])
  (intros ha hm)
  (simp only [tbl-all Bool.and_eq_true] at ha)
  (simp only [tbl-ids nat-mem] at hm)
  (cases hx (Nat.beq (run-id h) x))
  (simp only [hx] at hm)
  (have h1 := (And.left ha))
  (have hs (= (:slice h) false))
  (cases hs2 (:slice h)) (rfl)
  (simp only [slice-only hs2 Bool.not_true Bool.false_or] at h1)
  (simp only [run-id] at hx) (rw [hx] at h1) (simp at h1)
  (simp only [tbl-count run-slice hs])
  (exact (ih (And.right ha) hm))
  (simp [hx] at hm))

(a/theorem slice-count-le [x :- Nat, rs :- (List RunRow)]
  (=> (= (tbl-all (slice-only x) rs) true) (= (nat-nodup (tbl-ids run-id rs)) true)
      (= (Nat.ble (tbl-count run-slice rs) 1) true))
  (induction rs)
  (case' [cons h t ih])
  (case' [nil])
  (intros ha hn) (simp [tbl-count])
  (intros ha hn)
  (simp only [tbl-all Bool.and_eq_true] at ha)
  (simp only [tbl-ids nat-nodup Bool.and_eq_true] at hn)
  (cases hs (:slice h))
  (simp only [tbl-count run-slice hs]) (exact (ih (And.right ha) (And.right hn)))
  (have h1 := (And.left ha))
  (simp only [slice-only hs Bool.not_true Bool.false_or] at h1)
  (have hid (= (run-id h) x)) (exact (Nat.eq_of_beq_eq_true h1))
  (have hm (= (nat-mem x (tbl-ids run-id t)) false))
  (rw [← hid]) (exact (bnot-true _ (And.left hn)))
  (have h0 := (slice-count-zero x t (And.right ha) hm))
  (simp only [tbl-count run-slice hs h0]))

(a/theorem run-ids-nodup [w :- World]
  (=> (= (ids-ok w) true) (= (nat-nodup (tbl-ids run-id (:runs w))) true))
  (intro h)
  (simp only [ids-ok ids-unique all-ids Bool.and_eq_true] at h)
  (have h1 := (nat-nodup-app-right _ _ (And.left h)))
  (have h2 := (nat-nodup-app-right _ _ h1))
  (have h3 := (nat-nodup-app-right _ _ h2))
  (exact (nat-nodup-app-left _ _ h3)))

(a/theorem i10-slice-count [w :- World]
  (=> (= (well-formed w) true) (= (inv-i10-slice w) true)
      (= (Nat.ble (tbl-count run-slice (:runs w)) 1) true))
  (intros hs h)
  (have hp := (well-formed-parts w hs))
  (exact (slice-count-le _ (:runs w) (i10-slice-elim w h) (run-ids-nodup w (And.right (And.right hp))))))

;; D0 after every step: at most one run holds the slice (Rule R's honest flag as in step-well-formed)
(a/theorem step-d0 [w :- World, it :- Item]
  (=> (= (well-formed w) true) (= (rule-r-safe (:world (raw w it))) true) (= (inv-i10-slice w) true)
      (= (Nat.ble (tbl-count run-slice (:runs (:world (world-step w it)))) 1) true))
  (intros hs hr h)
  (exact (i10-slice-count _ (step-well-formed w it hs hr) (step-i10-slice w it h))))

;; ===========================================================================
;; Part D. I9: an unwinding run has no activation (hence no savepoint edge)
;;
;; `inv-i9 w`: every run with mode unwinding has no activation in `acts`. Only T14's local
;; part makes a run unwinding (`run-cancel-row`), and it removes the run's activations in the
;; same edit (`cancel-acts`); activations are inserted only for a normal run (T6, take), whose
;; id is unique (well-formed's ids-ok). The `s9-` chain below is the `sl-` chain of Part C with
;; the predicate replaced: tables other than runs and acts are frames.
;; ===========================================================================

(a/theorem tbl-any-del [A :- Type, p :- (=> A Bool), idf :- (=> A Nat), y :- Nat, xs :- (List A)]
  (=> (= (tbl-any p (tbl-del idf y xs)) true) (= (tbl-any p xs) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hp) (simp [tbl-del tbl-any] at hp)
  (intro hp)
  (cases hy (Nat.beq (idf h) y))
  (simp only [tbl-del hy tbl-any Bool.or_eq_true] at hp)
  (simp only [tbl-any Bool.or_eq_true])
  (cases hp) (rename_i h1) (exact (Or.inl h1)) (rename_i h1) (exact (Or.inr (ih h1)))
  (simp only [tbl-del hy] at hp)
  (simp only [tbl-any Bool.or_eq_true]) (exact (Or.inr (ih hp))))

(a/theorem tbl-any-keep [A :- Type, p :- (=> A Bool), K :- (=> Nat Bool), idf :- (=> A Nat), xs :- (List A)]
  (=> (= (tbl-any p (tbl-keep K idf xs)) true) (= (tbl-any p xs) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hp) (simp [tbl-keep tbl-any] at hp)
  (intro hp)
  (cases hk (K (idf h)))
  (simp only [tbl-keep hk] at hp)
  (simp only [tbl-any Bool.or_eq_true]) (exact (Or.inr (ih hp)))
  (simp only [tbl-keep hk tbl-any Bool.or_eq_true] at hp)
  (simp only [tbl-any Bool.or_eq_true])
  (cases hp) (rename_i h1) (exact (Or.inl h1)) (rename_i h1) (exact (Or.inr (ih h1))))

(a/theorem tbl-any-upd-same [A :- Type, p :- (=> A Bool), idf :- (=> A Nat), y :- Nat, f :- (=> A A),
                             hf :- (forall [a :- A] (= (p (f a)) (p a))), xs :- (List A)]
  (= (tbl-any p (tbl-upd idf y f xs)) (tbl-any p xs))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-upd tbl-any])
  (cases hy (Nat.beq (idf h) y))
  (all_goals (simp only [tbl-upd hy tbl-any hf ih])))

;; frames: everything but runs and acts
(defmacro ^:private defs9-frames [& edits]
  `(do ~@(for [[nm params app] (partition 3 edits)]
           `(a/theorem ~(symbol (str "s9-" nm)) [~'w :- ~'World ~@params]
              (~'= (~'inv-i9 ~app) (~'inv-i9 ~'w)) (~'rfl)))))

(defmacro ^:private defs9-tables [& specs]
  `(defs9-frames ~@(macroexpand `(sl-table-edits ~@specs))))

(defs9-tables scope ScopeRow comp CompRow task TaskRow source SourceRow edge EdgeRow
  resource ResRow cleanup CleanupRow pub PubRow fork ForkRow router RouterRow)
(defs9-frames
  set-routers [v :- (List RouterRow)] (set-routers w v)
  set-winding [v :- Bool] (set-winding w v)
  set-ev [v :- (List RouterEv)] (set-ev w v)
  set-unborn [v :- Bool] (set-unborn w v)
  set-owed [v :- (List Nat)] (set-owed w v)
  set-pins [v :- (List Nat)] (set-pins w v)
  set-pubs [v :- (List PubRow)] (set-pubs w v)
  set-pending-act [v :- Nat] (set-pending-act w v)
  set-released [v :- Bool] (set-released w v)
  set-base [v :- Nat] (set-base w v)
  set-edges [v :- (List EdgeRow)] (set-edges w v)
  set-comps [v :- (List CompRow)] (set-comps w v)
  set-next-id [v :- Nat] (set-next-id w v)
  bump [] (bump w)
  insert-edge [e :- EdgeRow] (insert-edge w e)
  insert-edge-fresh [e :- EdgeRow] (insert-edge-fresh w e)
  drop-cred-edges [a :- Nat] (drop-cred-edges w a)
  drop-edges [p :- (=> EdgeRow Bool)] (drop-edges w p)
  cleanup-set [rid :- Nat, rows :- (List Nat)] (cleanup-set w rid rows)
  close-scope-id [s :- Nat] (close-scope-id w s)
  res-cancel [z :- Nat] (res-cancel w z)
  finalize-one [d :- Nat] (finalize-one w d))

;; acts: deletion keeps it; an update that keeps each row's run is a frame; an insertion needs
;; its run to be no unwinding run
(a/theorem s9-act-del [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (act-del w y)) true))
  (intro h)
  (simp only [inv-i9 act-del set-acts] at h)
  (simp only [inv-i9 act-del set-acts])
  (have hpq (forall [r :- RunRow] (=> (= (unwinding-acts-ok (:acts w) r) true)
                                      (= (unwinding-acts-ok (tbl-del act-id y (:acts w)) r) true))))
  (intros r hr)
  (simp only [unwinding-acts-ok Bool.or_eq_true] at hr)
  (simp only [unwinding-acts-ok Bool.or_eq_true])
  (cases hr) (rename_i h1) (exact (Or.inl h1))
  (rename_i h1) (apply Or.inr)
  (cases ha (tbl-any (act-of-run (:id r)) (tbl-del act-id y (:acts w))))
  (rfl)
  (have h2 := (tbl-any-del ActRow (act-of-run (:id r)) act-id y (:acts w) ha))
  (rw [h2] at h1) (simp at h1)
  (exact (tbl-all-mono RunRow _ _ hpq (:runs w) h)))

(a/theorem s9-drop-act [w :- World, a :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (drop-act w a)) true))
  (intro h) (simp only [drop-act]) (exact (s9-act-del _ a (Eq.trans (s9-drop-cred-edges w a) h))))

(a/theorem s9-ok-upd [as :- (List ActRow), y :- Nat, f :- (=> ActRow ActRow),
                     hf :- (forall [a :- ActRow] (= (:run (f a)) (:run a))), r :- RunRow]
  (= (unwinding-acts-ok (tbl-upd act-id y f as) r) (unwinding-acts-ok as r))
  (have hp (forall [a :- ActRow] (= (act-of-run (:id r) (f a)) (act-of-run (:id r) a))))
  (intro a) (simp only [act-of-run hf])
  (simp only [unwinding-acts-ok (tbl-any-upd-same ActRow (act-of-run (:id r)) act-id y f hp as)]))

(a/theorem s9-act-upd [w :- World, y :- Nat, f :- (=> ActRow ActRow), hf :- (forall [a :- ActRow] (= (:run (f a)) (:run a)))]
  (= (inv-i9 (act-upd w y f)) (inv-i9 w))
  (simp only [inv-i9 act-upd set-acts])
  (exact (tbl-all-congr RunRow _ _ (s9-ok-upd (:acts w) y f hf) (:runs w))))

(a/theorem s9-act-ins [w :- World, a :- ActRow]
  (=> (= (tbl-all (run-not-of (:run a)) (:runs w)) true) (= (inv-i9 w) true) (= (inv-i9 (act-ins w a)) true))
  (intros ha h)
  (simp only [inv-i9] at h)
  (simp only [inv-i9 act-ins set-acts tbl-ins])
  (have hpq (forall [r :- RunRow] (=> (= (unwinding-acts-ok (:acts w) r) true) (= (run-not-of (:run a) r) true)
                                      (= (unwinding-acts-ok (List.cons ActRow a (:acts w)) r) true))))
  (intros r h1 h2)
  (cases hm (Nat.beq (:mode r) mode-unwinding))
  (simp only [unwinding-acts-ok hm Bool.not_false Bool.true_or])
  (simp only [unwinding-acts-ok hm Bool.not_true Bool.false_or] at h1)
  (simp only [run-not-of hm Bool.not_true Bool.false_or] at h2)
  (simp only [unwinding-acts-ok hm Bool.not_true Bool.false_or tbl-any act-of-run])
  (have h3 (= (Nat.beq (:run a) (:id r)) false)) (rw [beq-comm]) (exact (bnot-true _ h2))
  (simp only [h3 Bool.false_or])
  (exact h1)
  (exact (tbl-all-mono2 RunRow _ _ _ hpq (:runs w) h ha)))

(a/theorem s9-run-upd [w :- World, y :- Nat, f :- (=> RunRow RunRow), hf :- (keeps9 f)]
  (=> (= (inv-i9 w) true) (= (inv-i9 (run-upd w y f)) true))
  (intro h)
  (simp only [inv-i9] at h)
  (simp only [inv-i9 run-upd set-runs])
  (have hin (forall [r :- RunRow] (=> (= (unwinding-acts-ok (:acts w) r) true) (= (Nat.beq (run-id r) y) true)
                                      (= (unwinding-acts-ok (:acts w) (f r)) true))))
  (intros r hr hy)
  (have hk := (hf r))
  (simp only [unwinding-acts-ok (And.left hk) (And.right hk)]) (exact hr)
  (have hout (forall [r :- RunRow] (=> (= (unwinding-acts-ok (:acts w) r) true) (= (Nat.beq (run-id r) y) false)
                                       (= (unwinding-acts-ok (:acts w) r) true))))
  (intros r hr hy) (exact hr)
  (exact (tbl-all-upd RunRow run-id y f _ _ hin hout (:runs w) h)))

(a/theorem s9-run-del [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (run-del w y)) true))
  (intro h)
  (simp only [inv-i9] at h)
  (simp only [inv-i9 run-del set-runs])
  (have hout (forall [r :- RunRow] (=> (= (unwinding-acts-ok (:acts w) r) true) (= (Nat.beq (run-id r) y) false)
                                       (= (unwinding-acts-ok (:acts w) r) true))))
  (intros r hr hy) (exact hr)
  (exact (tbl-all-del RunRow run-id y _ _ hout (:runs w) h)))

(a/theorem s9-run-ins [w :- World, r :- RunRow]
  (=> (= (:mode r) mode-normal) (= (inv-i9 w) true) (= (inv-i9 (run-ins w r)) true))
  (intros hr h)
  (simp only [inv-i9] at h)
  (simp only [inv-i9 run-ins set-runs tbl-ins tbl-all Bool.and_eq_true])
  (apply And.intro) (simp only [unwinding-acts-ok hr mode-normal mode-unwinding]) (simp) (exact h))

(a/theorem s9-filter-world [K :- (=> Nat Bool), w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (filter-world K w)) true))
  (intro h)
  (simp only [inv-i9] at h)
  (simp only [inv-i9 filter-world])
  (have hpq (forall [r :- RunRow] (=> (= (unwinding-acts-ok (:acts w) r) true) (= (K (run-id r)) true)
                                      (= (unwinding-acts-ok (tbl-keep K act-id (:acts w)) r) true))))
  (intros r hr hk)
  (simp only [unwinding-acts-ok Bool.or_eq_true] at hr)
  (simp only [unwinding-acts-ok Bool.or_eq_true])
  (cases hr) (rename_i h1) (exact (Or.inl h1))
  (rename_i h1) (apply Or.inr)
  (cases ha (tbl-any (act-of-run (:id r)) (tbl-keep K act-id (:acts w))))
  (rfl)
  (have h2 := (tbl-any-keep ActRow (act-of-run (:id r)) K act-id (:acts w) ha))
  (rw [h2] at h1) (simp at h1)
  (exact (tbl-all-keep RunRow K run-id _ _ hpq (:runs w) h)))

(defmacro ^:private defkeeps9 [& specs]
  `(do ~@(for [[f params] (partition 2 specs)]
           `(a/theorem ~(symbol (str "keeps9-" f)) [~@params]
              (~'keeps9 ~(if (seq params) (cons f (map first (partition 3 params))) f))
              (~'unfold ~'keeps9) (~'intro ~'r)
              (~'exact (~'And.intro (~'rfl) (~'rfl)))))))

(defkeeps9 run-tick [] run-arm [z :- Nat] run-unres [z :- Nat] run-set-act [n :- Nat] run-wake []
  run-fin-push [fz :- Finalizer] run-fin-pop [] run-fin-exit [] run-complete-row [] run-park-row [] run-tick-park []
  run-fin-pop-end [] run-enter-row [] run-drop-fins [])

(a/theorem new-run-row-mode [id :- Nat, of :- Nat, ep :- Nat, sc :- Nat, ei :- Nat]
  (= (:mode (new-run-row id of ep sc ei)) mode-normal) (rfl))

(a/theorem act-covered-drop [rid :- Nat, ids :- (List Nat), i :- Nat, a :- ActRow]
  (=> (= (act-covered rid (List.cons Nat i ids) a) true) (= (Nat.beq (act-id a) i) false)
      (= (act-covered rid ids a) true))
  (intros h hi)
  (simp only [act-covered reach-mem-cons Bool.or_eq_true] at h)
  (simp only [act-covered Bool.or_eq_true])
  (cases h) (rename_i h1) (exact (Or.inl h1))
  (rename_i h1) (cases h1) (rename_i h2)
  (simp only [act-id] at hi) (rw [hi] at h2) (simp at h2)
  (rename_i h2) (exact (Or.inr h2)))

(a/theorem covered-nil-any [rid :- Nat, xs :- (List ActRow)]
  (=> (= (tbl-all (act-covered rid (List.nil Nat)) xs) true) (= (tbl-any (act-of-run rid) xs) false))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hp) (simp [tbl-any])
  (intro hp)
  (simp only [tbl-all Bool.and_eq_true] at hp)
  (have h1 := (And.left hp))
  (simp only [act-covered reach-mem Bool.or_false] at h1)
  (simp only [tbl-any (bnot-true _ h1) Bool.false_or])
  (exact (ih (And.right hp))))

(a/theorem fold-drop-act-clears [rid :- Nat, ids :- (List Nat)]
  (forall [w :- World] (=> (= (tbl-all (act-covered rid ids) (:acts w)) true)
                           (= (tbl-any (act-of-run rid) (:acts (nat-fold drop-act w ids))) false)))
  (induction ids)
  (case' [cons i t ih])
  (case' [nil])
  (intros w h) (simp only [nat-fold]) (exact (covered-nil-any rid (:acts w) h))
  (intros w h) (simp only [nat-fold])
  (apply (ih (drop-act w i)))
  (have hout (forall [a :- ActRow] (=> (= (act-covered rid (List.cons Nat i t) a) true) (= (Nat.beq (act-id a) i) false)
                                       (= (act-covered rid t a) true))))
  (intros a h1 h2) (exact (act-covered-drop rid t i a h1 h2))
  (exact (tbl-all-del ActRow act-id i _ _ hout (:acts w) h)))

;; the scan of a run's activations covers them
(a/theorem scan-covers [rid :- Nat, xs :- (List ActRow), ys :- (List ActRow)]
  (=> (forall [a :- ActRow] (=> (List.Mem a xs) (List.Mem a ys)))
      (= (tbl-all (act-covered rid (tbl-scan act-id (act-of-run rid) ys)) xs) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hs) (simp [tbl-all])
  (intro hs)
  (simp only [tbl-all Bool.and_eq_true])
  (apply And.intro)
  (simp only [act-covered Bool.or_eq_true])
  (cases ho (act-of-run rid h))
  (exact (Or.inl (rfl)))
  (exact (Or.inr (scan-mem ActRow act-id (act-of-run rid) h ys (hs h (List.Mem.head t)) ho)))
  (exact (ih (fn [a :- ActRow, m :- (List.Mem a t)] (hs a (List.Mem.tail h m))))))

(a/theorem runs-fold-drop-act [ids :- (List Nat)]
  (forall [w :- World] (= (:runs (nat-fold drop-act w ids)) (:runs w)))
  (induction ids)
  (case' [cons i t ih])
  (case' [nil])
  (intro w) (simp only [nat-fold])
  (intro w) (simp only [nat-fold]) (rw [(ih (drop-act w i))]))

(a/theorem any-fold-drop-act [p :- (=> ActRow Bool), ids :- (List Nat)]
  (forall [w :- World] (=> (= (tbl-any p (:acts (nat-fold drop-act w ids))) true) (= (tbl-any p (:acts w)) true)))
  (induction ids)
  (case' [cons i t ih])
  (case' [nil])
  (intros w h) (simp only [nat-fold] at h) (exact h)
  (intros w h) (simp only [nat-fold] at h)
  (have h1 := (ih (drop-act w i) h))
  (simp only [drop-act act-del set-acts drop-cred-edges comp-upd set-comps set-edges] at h1)
  (exact (tbl-any-del ActRow p act-id i (:acts w) h1)))

(a/theorem s9-cancel-acts [w :- World, rid :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (cancel-acts (run-upd w rid run-cancel-row) rid)) true))
  (intro h)
  (simp only [inv-i9] at h)
  (have hcl (= (tbl-any (act-of-run rid) (:acts (cancel-acts (run-upd w rid run-cancel-row) rid))) false))
  (simp only [cancel-acts])
  (apply (fold-drop-act-clears rid _ (run-upd w rid run-cancel-row)))
  (exact (scan-covers rid _ _ (fn [a :- ActRow, m :- (List.Mem a (:acts (run-upd w rid run-cancel-row)))] m)))
  (have hru (= (:runs (cancel-acts (run-upd w rid run-cancel-row) rid)) (tbl-upd run-id rid run-cancel-row (:runs w))))
  (simp only [cancel-acts]) (rw [runs-fold-drop-act])
  (simp only [inv-i9 hru])
  (have hin (forall [r :- RunRow] (=> (= (unwinding-acts-ok (:acts w) r) true) (= (Nat.beq (run-id r) rid) true)
              (= (unwinding-acts-ok (:acts (cancel-acts (run-upd w rid run-cancel-row) rid)) (run-cancel-row r)) true))))
  (intros r hr hy)
  (have he (= (:id (run-cancel-row r)) rid)) (simp only [run-cancel-row]) (exact (Nat.eq_of_beq_eq_true hy))
  (simp only [unwinding-acts-ok he hcl Bool.not_false Bool.or_true])
  (have hout (forall [r :- RunRow] (=> (= (unwinding-acts-ok (:acts w) r) true) (= (Nat.beq (run-id r) rid) false)
               (= (unwinding-acts-ok (:acts (cancel-acts (run-upd w rid run-cancel-row) rid)) r) true))))
  (intros r hr hy)
  (simp only [unwinding-acts-ok Bool.or_eq_true] at hr)
  (simp only [unwinding-acts-ok Bool.or_eq_true])
  (cases hr) (rename_i h1) (exact (Or.inl h1))
  (rename_i h1) (apply Or.inr)
  (cases ha (tbl-any (act-of-run (:id r)) (:acts (cancel-acts (run-upd w rid run-cancel-row) rid))))
  (rfl)
  (have h2 (= (tbl-any (act-of-run (:id r)) (:acts w)) true))
  (simp only [cancel-acts] at ha)
  (exact (any-fold-drop-act (act-of-run (:id r)) _ (run-upd w rid run-cancel-row) ha))
  (rw [h2] at h1) (simp at h1)
  (exact (tbl-all-upd RunRow run-id rid run-cancel-row _ _ hin hout (:runs w) h)))

;; an activation is inserted only for the token run r (normal): with unique run ids no run with
;; r's id is unwinding
(a/theorem not-of-unique [i :- Nat, rs :- (List RunRow)]
  (=> (= (nat-mem i (tbl-ids run-id rs)) false) (= (tbl-all (run-not-of i) rs) true))
  (induction rs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hm) (simp [tbl-all])
  (intro hm)
  (simp only [tbl-ids nat-mem] at hm)
  (cases hx (Nat.beq (run-id h) i))
  (simp only [hx] at hm)
  (simp only [tbl-all Bool.and_eq_true])
  (apply And.intro)
  (simp only [run-not-of Bool.or_eq_true])
  (apply Or.inr) (simp only [run-id] at hx) (simp only [hx Bool.not_false])
  (exact (ih hm))
  (simp [hx] at hm))

(a/theorem has-of-mem [A :- Type, idf :- (=> A Nat), r :- A, xs :- (List A)]
  (=> (List.Mem r xs) (= (tbl-has idf (idf r) xs) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hm) (cases hm)
  (intro hm)
  (cases hm)
  (simp [tbl-has Nat.beq_refl])
  (rename_i hm2)
  (cases hx (Nat.beq (idf h) (idf r)))
  (all_goals (simp only [tbl-has hx]))
  (exact (ih hm2)))

(a/theorem not-of-mem [r :- RunRow, rs :- (List RunRow)]
  (=> (= (nat-nodup (tbl-ids run-id rs)) true) (List.Mem r rs) (= (Nat.beq (:mode r) mode-unwinding) false)
      (= (tbl-all (run-not-of (:id r)) rs) true))
  (induction rs)
  (case' [cons h t ih])
  (case' [nil])
  (intros hn hm hu) (cases hm)
  (intros hn hm hu)
  (simp only [tbl-ids nat-nodup Bool.and_eq_true] at hn)
  (have hnm := (bnot-true _ (And.left hn)))
  (cases hm)
  (simp only [tbl-all Bool.and_eq_true])
  (apply And.intro)
  (simp only [run-not-of hu Bool.not_false Bool.true_or])
  (simp only [run-id] at hnm)
  (exact (not-of-unique _ t hnm))
  (rename_i hm2)
  (simp only [tbl-all Bool.and_eq_true])
  (apply And.intro)
  (have hin := (has-of-mem RunRow run-id r t hm2))
  (rw [← nat-mem-ids] at hin)
  (cases hx (Nat.beq (:id h) (:id r)))
  (simp only [run-not-of hx Bool.not_false Bool.or_true])
  (have he (= (run-id h) (run-id r))) (exact (Nat.eq_of_beq_eq_true hx))
  (rw [he] at hnm) (rw [hin] at hnm) (simp at hnm)
  (exact (ih (And.right hn) hm2 hu)))

(a/theorem tok-run-mem [w :- World, st :- Nat, r :- RunRow]
  (=> (= (tok-run w st) (Option.some RunRow r)) (List.Mem r (:runs w)))
  (intro ht)
  (cases hf (tbl-find run-stamp st (:runs w))) (case' [some r2]) (case' [none])
  (simp [tok-run hf] at ht)
  (cases hv (run-valid r2))
  (simp [tok-run hf hv] at ht)
  (simp only [tok-run hf hv Option.some.injEq] at ht)
  (rw [← ht]) (exact (tbl-find-mem RunRow run-stamp st r2 (:runs w) hf)))

(a/theorem tok-not-of [w :- World, st :- Nat, r :- RunRow]
  (=> (= (well-formed w) true) (= (tok-run w st) (Option.some RunRow r)) (= (run-normal r) true)
      (= (tbl-all (run-not-of (:id r)) (:runs w)) true))
  (intros hs ht hn)
  (have hp := (well-formed-parts w hs))
  (simp only [run-normal Bool.and_eq_true] at hn)
  (have hu (= (Nat.beq (:mode r) mode-unwinding) false))
  (have hm (= (:mode r) mode-normal)) (exact (Nat.eq_of_beq_eq_true (And.right hn)))
  (rw [hm])
  (exact (not-of-mem r (:runs w) (run-ids-nodup w (And.right (And.right hp))) (tok-run-mem w st r ht) hu)))

(a/theorem not-of-tick [w :- World, i :- Nat, hn :- (= (tbl-all (run-not-of i) (:runs w)) true)]
  (= (tbl-all (run-not-of i) (:runs (run-upd w i run-tick))) true)
  (simp only [run-upd set-runs])
  (have hin (forall [r :- RunRow] (=> (= (run-not-of i r) true) (= (Nat.beq (run-id r) i) true) (= (run-not-of i (run-tick r)) true))))
  (intros r hr hy) (simp only [run-not-of run-tick] at hr) (simp only [run-not-of run-tick]) (exact hr)
  (have hout (forall [r :- RunRow] (=> (= (run-not-of i r) true) (= (Nat.beq (run-id r) i) false) (= (run-not-of i r) true))))
  (intros r hr hy) (exact hr)
  (exact (tbl-all-upd RunRow run-id i run-tick _ _ hin hout (:runs w) hn)))

(a/theorem act-fill-run [y :- Nat, v :- RunResult] (forall [a :- ActRow] (= (:run (act-fill y v a)) (:run a)))
  (intro a) (rfl))
(a/theorem act-set-members-run [ms :- (List Member)] (forall [a :- ActRow] (= (:run (act-set-members ms a)) (:run a)))
  (intro a) (rfl))
;; ---- the s9- chain (generated from the sl- chain: predicate inv-i9, no x)

(a/theorem s9-resume [w :- World, a :- ActRow]
  (=> (= (inv-i9 w) true) (= (inv-i9 (resume w a)) true))
  (intro h) (simp only [resume])
  (exact (s9-run-upd _ _ _ keeps9-run-wake (s9-drop-act w (:id a) h))))

(a/theorem s9-fill-slot [w :- World, a :- ActRow, y :- Nat, v :- RunResult]
  (=> (= (inv-i9 w) true) (= (inv-i9 (fill-slot w a y v)) true))
  (intro h)
  (cases hm (act-ready (act-fill y v a)))
  (simp only [fill-slot hm]) (rw [(s9-act-upd w (:id a) (act-fill y v) (act-fill-run y v))]) (exact h)
  (simp only [fill-slot hm]) (exact (s9-resume w a h)))

(a/theorem s9-invalidate [w :- World, e :- EdgeRow]
  (= (inv-i9 (invalidate w e)) (inv-i9 w))
  (simp only [invalidate s9-comp-upd s9-edge-upd]))

(a/theorem s9-remove-edge [w :- World, y :- Nat]
  (= (inv-i9 (remove-edge w y)) (inv-i9 w))
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [remove-edge hf])
  (cases hm (:marked e))
  (all_goals (simp only [remove-edge hf hm s9-comp-upd s9-edge-del])))

(a/theorem s9-dep-consumed [w :- World, e :- EdgeRow]
  (= (inv-i9 (dep-consumed w e)) (inv-i9 w))
  (cases hf (deb-final w (:debtor e)))
  (all_goals (simp only [dep-consumed hf s9-edge-upd s9-remove-edge])))

(a/theorem s9-fire-dep [w :- World, e :- EdgeRow]
  (=> (= (inv-i9 w) true) (= (inv-i9 (fire-dep w e)) true))
  (intro h)
  (cases ha (act-with-member (:id e) (:acts w))) (case' [some a]) (case' [none])
  (simp only [fire-dep ha s9-invalidate]) (exact h)
  (cases hc (Bool.and (run-current-of w (:run a) (:creditor e)) (deb-avail w (:debtor e))))
  (simp only [fire-dep ha hc s9-invalidate]) (exact h)
  (simp only [fire-dep ha hc deliver-dep])
  (exact (s9-fill-slot _ a _ _ (Eq.trans (s9-dep-consumed w e) h))))

(a/theorem s9-fire-wait-act [res :- RunResult, w :- World, e :- EdgeRow]
  (=> (= (inv-i9 w) true) (= (inv-i9 (fire-wait-act res w e)) true))
  (intro h)
  (cases ha (act-find w (:creditor e))) (case' [some a]) (case' [none])
  (simp only [fire-wait-act ha s9-edge-upd]) (exact h)
  (cases hc (run-current w (:run a)))
  (simp only [fire-wait-act ha hc s9-edge-upd]) (exact h)
  (simp only [fire-wait-act ha hc]) (exact (s9-fill-slot _ a _ _ (Eq.trans (s9-edge-upd w _ _) h))))

(a/theorem s9-mark-edge [w :- World, y :- Nat]
  (= (inv-i9 (mark-edge w y)) (inv-i9 w))
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [mark-edge hf])
  (cases hm (:marked e))
  (all_goals (simp only [mark-edge hf hm s9-comp-upd s9-edge-upd])))

(a/theorem s9-unmark-edge [w :- World, y :- Nat]
  (= (inv-i9 (unmark-edge w y)) (inv-i9 w))
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [unmark-edge hf])
  (cases hm (:marked e))
  (all_goals (simp only [unmark-edge hf hm s9-comp-upd s9-edge-upd])))

(a/theorem s9-fire-wait [res :- RunResult, w :- World, e :- EdgeRow]
  (=> (= (inv-i9 w) true) (= (inv-i9 (fire-wait res w e)) true))
  (intro h)
  (cases hc (Nat.beq (:creditor e) 0))
  (simp only [fire-wait hc]) (exact (s9-fire-wait-act res w e h))
  (simp only [fire-wait hc s9-remove-edge]) (exact h))

(a/theorem s9-fire-observe [w :- World, e :- EdgeRow]
  (= (inv-i9 (fire-observe w e)) (inv-i9 w))
  (cases hs (observe-new e (deb-version w (:debtor e))))
  (all_goals (simp only [fire-observe hs s9-edge-upd])))

(a/theorem s9-fire-edge [res :- RunResult, w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (fire-edge res w y)) true))
  (intro h)
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [fire-edge hf]) (exact h)
  (cases hp (Nat.beq (:phase e) ph-armed))
  (simp only [fire-edge hf hp]) (exact h)
  (cases hk1 (Nat.beq (:kind e) ek-dep))
  (cases hk2 (Nat.beq (:kind e) ek-wait))
  (cases hk3 (Nat.beq (:kind e) ek-observe))
  (simp only [fire-edge hf hp hk1 hk2 hk3 fire-savepoint-todo]) (exact h)
  (simp only [fire-edge hf hp hk1 hk2 hk3 s9-fire-observe]) (exact h)
  (simp only [fire-edge hf hp hk1 hk2]) (exact (s9-fire-wait res w e h))
  (simp only [fire-edge hf hp hk1]) (exact (s9-fire-dep w e h)))

(a/theorem s9-fold-fire [res :- RunResult, w :- World, ys :- (List Nat)]
  (=> (= (inv-i9 w) true) (= (inv-i9 (nat-fold (fire-edge res) w ys)) true))
  (exact (nat-fold-pres inv-i9 (fire-edge res) (fn [w2 :- World, y :- Nat] (s9-fire-edge res w2 y)) ys w)))

(a/theorem s9-fold-frame [f :- (=> World Nat World),
                          hf :- (forall [w :- World, y :- Nat] (= (inv-i9 (f w y)) (inv-i9 w))),
                          w :- World, ys :- (List Nat)]
  (=> (= (inv-i9 w) true) (= (inv-i9 (nat-fold f w ys)) true))
  (have hf2 (forall [w2 :- World, y :- Nat] (=> (= (inv-i9 w2) true) (= (inv-i9 (f w2 y)) true))))
  (intros w2 y hw) (rw [(hf w2 y)]) (exact hw)
  (exact (nat-fold-pres inv-i9 f hf2 ys w)))

(a/theorem s9-record-basis [w :- World, r :- RunRow, y :- Nat]
  (= (inv-i9 (record-basis w r y)) (inv-i9 w))
  (cases hc (in-comp w r))
  (all_goals (simp only [record-basis hc s9-comp-upd])))

(a/theorem s9-t1-create-nonstream-top [w :- World, sc :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t1-create-nonstream-top w sc kind v fresh))) true))
  (intro h)
  (cases hg (Bool.and (Bool.and (Nat.beq fresh (:next-id w)) (source-kind-ok kind)) (scope-open-at w sc)))
  (simp only [t1-create-nonstream-top hg refuse]) (exact h)
  (simp only [t1-create-nonstream-top hg accept s9-bump s9-source-ins]) (exact h))

(a/theorem s9-write-raw [w :- World, s :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (write-raw w s v)) true))
  (intro h) (simp only [write-raw])
  (exact (s9-fold-frame mark-edge s9-mark-edge _ _
           (s9-fold-fire _ _ _ (Eq.trans (s9-source-upd w s _) h)))))

(a/theorem s9-t2-write [w :- World, s :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t2-write w s v))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t2-write hf refuse]) (exact h)
  (cases hw (writable sr))
  (simp only [t2-write hf hw refuse]) (exact h)
  (simp only [t2-write hf hw accept]) (exact (s9-write-raw w s v h)))

(a/theorem s9-track-fin [sr :- SourceRow, y :- Nat, w :- World]
  (= (inv-i9 (track-fin sr y w)) (inv-i9 w))
  (cases ho (:open sr))
  (case [true] (simp only [track-fin ho]))
  (case [false] (simp only [track-fin ho s9-remove-edge])))

(a/theorem s9-track-raw [w :- World, r :- RunRow, s :- Nat, sr :- SourceRow, k :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (track-raw w r s sr k)) true))
  (intro h)
  (cases hs (site-edge (:edges w) (:of r) (:effect-index r) s)) (case' [some e]) (case' [none])
  (simp only [track-raw hs track-new])
  (exact (s9-run-upd _ _ _ keeps9-run-tick (Eq.trans (s9-comp-upd _ _ _) (Eq.trans (s9-track-fin _ _ _) (Eq.trans (s9-insert-edge-fresh w _) h)))))
  (simp only [track-raw hs])
  (exact (s9-run-upd _ _ _ keeps9-run-tick (Eq.trans (s9-comp-upd _ _ _) (Eq.trans (s9-track-fin _ _ _) (Eq.trans (s9-edge-upd w _ _) h))))))

(a/theorem s9-t7-track [w :- World, st :- Nat, s :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t7-track w st s k fresh))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t7-track ht refuse]) (exact h)
  (cases hs (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t7-track ht hs refuse]) (exact h)
  (cases hk (trackable sr))
  (simp only [t7-track ht hs hk refuse]) (exact h)
  (cases hc (comp-has w (:of r)))
  (cases hta (task-has w (:of r)))
  (simp only [t7-track ht hs hk hc hta refuse]) (exact h)
  (simp only [t7-track ht hs hk hc hta accept]) (exact (s9-run-upd w _ _ keeps9-run-tick h))
  (cases hg (track-deliverable w r s fresh))
  (simp only [t7-track ht hs hk hc hg refuse]) (exact h)
  (simp only [t7-track ht hs hk hc hg accept]) (exact (s9-track-raw w r s sr k h)))

(a/theorem s9-t8-unobserve [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t8-unobserve w y))) true))
  (intro h)
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [t8-unobserve hf refuse]) (exact h)
  (cases hk (Nat.beq (:kind e) ek-observe))
  (simp only [t8-unobserve hf hk refuse]) (exact h)
  (simp only [t8-unobserve hf hk accept s9-remove-edge]) (exact h))

(a/theorem s9-t9-fire [w :- World, y :- Nat, tag :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t9-fire w y tag v))) true))
  (intro h)
  (cases hg (t9-fire-ok w y))
  (simp only [t9-fire hg refuse]) (exact h)
  (simp only [t9-fire hg accept]) (exact (s9-fire-edge _ w y h)))

(a/theorem s9-ack-raw [w :- World, z :- Nat, o :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (ack-raw w z o)) true))
  (intro h) (simp only [ack-raw s9-cleanup-upd])
  (exact (s9-run-upd _ _ _ (keeps9-run-unres z) (Eq.trans (s9-resource-del w z) h))))

(a/theorem s9-t18-resource-fire [w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t18-resource-fire w z tag v))) true))
  (intro h)
  (cases hf (resource-find w z)) (case' [some zr]) (case' [none])
  (simp only [t18-resource-fire hf refuse]) (exact h)
  (cases hp (Nat.beq (:phase zr) rp-armed))
  (simp only [t18-resource-fire hf hp refuse]) (exact h)
  (simp only [t18-resource-fire hf hp accept])
  (exact (s9-fold-fire _ _ _ (Eq.trans (s9-resource-upd w z _) h))))

(a/theorem s9-drop-router-handle [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (drop-router-handle w y))) true))
  (intro h)
  (cases hp (router-find w y)) (case' [some p]) (case' [none])
  (simp only [drop-router-handle hp refuse]) (exact h)
  (cases hh (Nat.blt 0 (:handles p)))
  (all_goals (simp only [drop-router-handle hp hh refuse accept s9-router-upd]))
  (all_goals (exact h)))

(a/theorem s9-drop-pub-handle [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (drop-pub-handle w y))) true))
  (intro h)
  (cases hp (pub-find w y)) (case' [some p]) (case' [none])
  (simp only [drop-pub-handle hp]) (exact (s9-drop-router-handle w y h))
  (cases hh (Nat.blt 0 (:handles p)))
  (all_goals (simp only [drop-pub-handle hp hh refuse accept s9-pub-upd]))
  (all_goals (exact h)))

(a/theorem s9-drop-source-handle [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (drop-source-handle w y))) true))
  (intro h)
  (cases hs (source-find w y)) (case' [some s]) (case' [none])
  (simp only [drop-source-handle hs]) (exact (s9-drop-pub-handle w y h))
  (cases hh (Nat.blt 0 (:handles s)))
  (all_goals (simp only [drop-source-handle hs hh refuse accept s9-source-upd]))
  (all_goals (exact h)))

(a/theorem s9-drop-task-handle [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (drop-task-handle w y))) true))
  (intro h)
  (cases ht (task-find w y)) (case' [some t]) (case' [none])
  (simp only [drop-task-handle ht]) (exact (s9-drop-source-handle w y h))
  (cases hh (Nat.blt 0 (:handles t)))
  (all_goals (simp only [drop-task-handle ht hh refuse accept s9-task-upd]))
  (all_goals (exact h)))

(a/theorem s9-t19 [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t19-handle-drop w y))) true))
  (intro h)
  (cases hc (comp-find w y)) (case' [some c]) (case' [none])
  (simp only [t19-handle-drop hc]) (exact (s9-drop-task-handle w y h))
  (cases hh (Nat.blt 0 (:handles c)))
  (all_goals (simp only [t19-handle-drop hc hh refuse accept s9-comp-upd]))
  (all_goals (exact h)))

(a/theorem s9-t20-pin [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t20-pin w y))) true))
  (intro h)
  (cases hg (pin-target w y))
  (all_goals (simp only [t20-pin hg refuse accept s9-set-pins]))
  (all_goals (exact h)))

(a/theorem s9-t20-unpin [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t20-unpin w y))) true))
  (intro h)
  (cases hg (nat-mem y (:pins w)))
  (all_goals (simp only [t20-unpin hg refuse accept s9-set-pins]))
  (all_goals (exact h)))

;; ---- rule.clj: T10, T13, T14, T16, the cascade, Rule R

(a/theorem s9-finalize-loop [fuel :- (List Nat)]
  (forall [w :- World, ds :- (List Nat)]
    (=> (= (inv-i9 w) true) (= (inv-i9 (:world (finalize-loop fuel w ds))) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w ds hw) (simp only [finalize-loop]) (exact hw)
  (intros w ds hw)
  (cases ds)
  (simp only [finalize-loop]) (exact hw)
  (rename_i d t)
  (simp only [finalize-loop])
  (exact (ih _ _ (Eq.trans (s9-finalize-one w d) hw))))

(a/theorem s9-t10-finalize-debtor [w :- World, d :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (t10-finalize-debtor w d)) true))
  (intro h) (simp only [t10-finalize-debtor]) (exact (s9-finalize-loop _ w _ h)))

(a/theorem s9-deliver-res [w :- World, s :- Nat, v :- Nat, res :- RunResult]
  (=> (= (inv-i9 w) true) (= (inv-i9 (deliver-res w s v res)) true))
  (intro h) (simp only [deliver-res])
  (exact (s9-t10-finalize-debtor _ s (s9-fold-fire _ _ _ (s9-fold-fire _ _ _ (Eq.trans (s9-source-upd w s _) h))))))

(a/theorem s9-realize-link [w :- World, s :- Nat, v :- Nat, fl :- Bool, n :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (realize-link w s v fl n)) true))
  (intro h) (simp only [realize-link])
  (exact (s9-deliver-res _ s v _ (Eq.trans (s9-source-upd w s _) h))))

(a/theorem s9-end-link [w :- World, s :- Nat, fl :- Bool, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (end-link w s fl v)) true))
  (intro h)
  (cases hp (link-pending w s))
  (simp only [end-link hp]) (exact h)
  (simp only [end-link hp]) (exact (s9-realize-link w s _ fl 0 h)))

(a/theorem s9-end-stream [w :- World, s :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (end-stream w s)) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [end-stream hf]) (exact h)
  (cases hk (Nat.beq (:kind sr) sk-stream))
  (simp only [end-stream hf hk]) (exact h)
  (simp only [end-stream hf hk]) (exact (s9-end-link w _ false 0 h)))

(a/theorem s9-close-source-ended [w :- World, s :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (close-source-ended w s)) true))
  (intro h) (simp only [close-source-ended wake-closed])
  (exact (s9-t10-finalize-debtor _ s (s9-fold-fire _ _ _ (Eq.trans (s9-source-upd w s _) h)))))

(a/theorem s9-close-source [w :- World, s :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (close-source w s)) true))
  (intro h) (simp only [close-source]) (exact (s9-close-source-ended _ s (s9-end-stream w s h))))


(a/theorem s9-close-local [w :- World, sub :- (List Nat)]
  (=> (= (inv-i9 w) true) (= (inv-i9 (close-local w sub)) true))
  (intro h) (simp only [close-local])
  (exact (nat-fold-pres inv-i9 close-source s9-close-source _ _
           (s9-fold-frame close-scope-id s9-close-scope-id w sub h))))

(a/theorem s9-remove-if-empty [w :- World, sub :- (List Nat)]
  (=> (= (inv-i9 w) true) (= (inv-i9 (remove-if-empty w sub)) true))
  (intro h)
  (cases he (subtree-empty w sub))
  (simp only [remove-if-empty he]) (exact h)
  (simp only [remove-if-empty he]) (exact (s9-fold-frame scope-del s9-scope-del w sub h)))

(a/theorem s9-invalidate-id [w :- World, y :- Nat]
  (= (inv-i9 (invalidate-id w y)) (inv-i9 w))
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [invalidate-id hf])
  (cases hp (Nat.beq (:phase e) ph-armed))
  (all_goals (simp only [invalidate-id hf hp s9-invalidate])))

(a/theorem s9-clear-rtasks [w :- World, k :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (clear-rtasks w k)) true))
  (intro h) (simp only [clear-rtasks])
  (exact (s9-fold-frame clear-rtask (fn [w2 :- World, y :- Nat] (s9-source-upd w2 y (link-set-rtask 0))) w _ h)))

;; §4.3 the close obligation
(a/theorem s9-oblig-close [fl :- Bool, v :- Nat, w :- World, s :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-close fl v w s)) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [oblig-close hf]) (exact h)
  (cases ho (:open sr))
  (simp only [oblig-close hf ho]) (exact h)
  (simp only [oblig-close hf ho]) (exact (s9-close-source _ s (s9-end-link w _ fl v h))))
(a/theorem s9-alias-count [w :- World, t :- Nat]
  (= (inv-i9 (alias-count w t)) (inv-i9 w))
  (cases hi (Bool.or (inherited w t) (:released w)))
  (all_goals (simp only [alias-count hi s9-source-upd])))
(a/theorem s9-settle-reply [w :- World, d :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (settle-reply w d v)) true))
  (intro h)
  (cases hr (opt-test reply-open (source-find w d)))
  (simp only [settle-reply hr]) (exact h)
  (simp only [settle-reply hr]) (exact (s9-deliver-res w d v _ h)))
(a/theorem s9-oblig-reply [t :- Nat, w :- World, d :- Nat, a :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-reply t w d a)) true))
  (intro h) (simp only [oblig-reply s9-alias-count]) (exact (s9-settle-reply w d a h)))
(a/theorem s9-oblig-replies-of [t :- Nat, ds :- (List Nat)]
  (forall [w :- World, as :- (List Nat)] (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-replies-of t w ds as)) true)))
  (induction ds)
  (case [nil] (intros w as h) (simp only [oblig-replies-of]) (exact h))
  (case [cons d dt ih]
    (intros w as h)
    (cases as)
    (case [nil] (simp only [oblig-replies-of]) (exact (ih _ _ (s9-oblig-reply t w d 0 h))))
    (case [cons a at] (simp only [oblig-replies-of]) (exact (ih _ _ (s9-oblig-reply t w d a h))))))
(a/theorem s9-oblig-tails [fl :- Bool, v :- Nat, w :- World, r :- RouterRow]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-tails fl v w r)) true))
  (intro h) (simp only [oblig-tails])
  (exact (s9-end-link _ _ fl v (nat-fold-pres inv-i9 (oblig-close fl v) (s9-oblig-close fl v) _ _ (s9-oblig-close fl v w _ h)))))
(a/theorem s9-oblig-replies [w :- World, r :- RouterRow]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-replies w r)) true))
  (intro h)
  (cases hw (:winding w))
  (simp only [oblig-replies hw]) (exact (s9-oblig-replies-of (:t r) (:pending r) w _ h))
  (simp only [oblig-replies hw]) (exact h))
(a/theorem s9-oblig-run [w :- World, r :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-run w r tag v)) true))
  (intro h) (simp only [oblig-run s9-router-upd])
  (exact (s9-oblig-replies _ r (s9-oblig-tails _ v w r h))))
(a/theorem s9-oblig-raise [w :- World, r :- RouterRow, tag :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-raise w r tag v)) true))
  (intro h)
  (cases hu (:unborn w))
  (case [false] (simp only [oblig-raise hu]) (exact (s9-oblig-run w r tag v h)))
  (case [true] (simp only [oblig-raise hu s9-set-owed]) (exact h)))
(a/theorem s9-oblig-worker [w :- World, k :- Nat, tag :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-worker w k tag v)) true))
  (intro h)
  (cases hf (router-of-worker k (:routers w))) (case' [some r]) (case' [none])
  (simp only [oblig-worker hf]) (exact h)
  (simp only [oblig-worker hf]) (exact (s9-oblig-raise w r tag v h)))
(a/theorem s9-oblig-done [w :- World, k :- Nat, res :- RunResult]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-done w k res)) true))
  (intro h)
  (cases hf (router-of-worker k (:routers w))) (case' [some r]) (case' [none])
  (simp only [oblig-done hf]) (exact h)
  (simp only [oblig-done hf]) (exact (s9-oblig-raise w r _ _ h)))
(a/theorem s9-oblig-local [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-local w y)) true))
  (intro h)
  (cases hf (router-find w y)) (case' [some r]) (case' [none])
  (simp only [oblig-local hf]) (exact h)
  (cases hl (local-worker w r))
  (simp only [oblig-local hf hl]) (exact h)
  (simp only [oblig-local hf hl]) (exact (s9-oblig-raise w r _ _ h)))
(a/theorem s9-oblig-locals [w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-locals w)) true))
  (intro h) (simp only [oblig-locals]) (exact (nat-fold-pres inv-i9 oblig-local (s9-oblig-local) _ w h)))
(a/theorem s9-oblig-running [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-running w y)) true))
  (intro h)
  (cases hf (router-running-of y (:routers w))) (case' [some r]) (case' [none])
  (simp only [oblig-running hf]) (exact h)
  (simp only [oblig-running hf]) (exact (s9-oblig-run w r _ _ h)))
(a/theorem s9-oblig-sweep [w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (oblig-sweep w)) true))
  (intro h) (simp only [oblig-sweep]) (exact (nat-fold-pres inv-i9 oblig-running s9-oblig-running _ w h)))

(a/theorem s9-debtor-side [w :- World, r :- RunRow]
  (=> (= (inv-i9 w) true) (= (inv-i9 (debtor-side w r)) true))
  (intro h)
  (cases hc (comp-find w (:of r))) (case' [some c]) (case' [none])
  (simp only [debtor-side hc fire-task-cancelled])
  (exact (s9-oblig-worker _ _ _ _ (s9-clear-rtasks _ _ (s9-t10-finalize-debtor _ _ (s9-fold-fire _ _ _ (Eq.trans (s9-task-upd w _ _) h))))))
  (cases he (Nat.beq (:epoch r) (:epoch c)))
  (simp only [debtor-side hc he]) (exact h)
  (simp only [debtor-side hc he invalidate-dependents fire-waits-cancelled])
  (exact (s9-fold-frame invalidate-id s9-invalidate-id _ _ (s9-fold-fire _ _ _ h))))

(a/theorem s9-cancel-run-local [w :- World, r :- RunRow, rep :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (cancel-run-local w r rep)) true))
  (intro h)
  (have h1 (= (inv-i9 (cleanup-set (cancel-res (cancel-acts (run-upd w (:id r) run-cancel-row) (:id r)) r)
                                   (:id r) (cleanup-rows-of w r))) true))
  (rw [s9-cleanup-set]) (simp only [cancel-res])
  (exact (s9-fold-frame res-cancel s9-res-cancel _ _ (s9-cancel-acts w (:id r) h)))
  (cases hr (Bool.and rep (comp-has (cleanup-set (cancel-res (cancel-acts (run-upd w (:id r) run-cancel-row) (:id r)) r) (:id r) (cleanup-rows-of w r)) (:of r))))
  (simp only [cancel-run-local cancel-debtor hr]) (exact (s9-debtor-side _ r h1))
  (simp only [cancel-run-local cancel-debtor hr]) (exact h1))

(a/theorem s9-clear-task-run [w :- World, r :- RunRow]
  (= (inv-i9 (clear-task-run w r)) (inv-i9 w))
  (cases ht (task-find w (:of r))) (case' [some t]) (case' [none])
  (simp only [clear-task-run ht])
  (cases hb (Nat.beq (:run t) (:id r)))
  (all_goals (simp only [clear-task-run ht hb s9-task-upd])))

(a/theorem s9-clear-comp-run [w :- World, r :- RunRow]
  (= (inv-i9 (clear-comp-run w r)) (inv-i9 w))
  (cases hc (comp-find w (:of r))) (case' [some c]) (case' [none])
  (simp only [clear-comp-run hc s9-clear-task-run])
  (cases hb (Nat.beq (:run c) (:id r)))
  (all_goals (simp only [clear-comp-run hc hb s9-comp-upd])))

(a/theorem s9-retire-run [w :- World, r :- RunRow]
  (=> (= (inv-i9 w) true) (= (inv-i9 (retire-run w r)) true))
  (intro h) (simp only [retire-run t13-retire-with-subtree])
  (exact (s9-remove-if-empty _ _
           (Eq.trans (s9-cleanup-del _ _)
             (s9-run-del _ _ (s9-close-local _ _ (Eq.trans (s9-clear-comp-run w r) h)))))))

(a/theorem s9-close-scope-local [w :- World, s :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (close-scope-local w s)) true))
  (intro h) (simp only [close-scope-local t16-close-with-subtree])
  (exact (s9-remove-if-empty _ _ (s9-close-local w _ h))))

(a/theorem s9-job-apply [w :- World, j :- Job]
  (=> (= (inv-i9 w) true) (= (inv-i9 (job-apply w j)) true))
  (intro h)
  (cases j)
  (rename_i rid rep)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [job-apply hf]) (exact h)
  (cases ha (run-alive r))
  (simp only [job-apply hf ha]) (exact h)
  (simp only [job-apply hf ha]) (exact (s9-cancel-run-local w r rep h))
  (rename_i rid)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [job-apply hf]) (exact h)
  (cases ha (retirable r))
  (simp only [job-apply hf ha]) (exact h)
  (simp only [job-apply hf ha]) (exact (s9-retire-run w r h))
  (rename_i s)
  (cases hs (scope-has w s))
  (simp only [job-apply hs]) (exact h)
  (simp only [job-apply hs]) (exact (s9-close-scope-local w s h)))

(a/theorem s9-cascade [fuel :- (List Nat)]
  (forall [w :- World, js :- (List Job)]
    (=> (= (inv-i9 w) true) (= (inv-i9 (:world (cascade fuel w js))) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w js hw) (simp only [cascade]) (exact hw)
  (intros w js hw)
  (cases js)
  (simp only [cascade]) (exact hw)
  (rename_i j t)
  (simp only [cascade])
  (exact (ih (job-apply w j) (List.append Job t (job-next w j)) (s9-job-apply w j hw))))

(a/theorem s9-run-cascade [w :- World, js :- (List Job)]
  (=> (= (inv-i9 w) true) (= (inv-i9 (run-cascade w js)) true))
  (intro h) (simp only [run-cascade cascade-run]) (exact (s9-cascade _ w js h)))

(a/theorem s9-t14-cancel [w :- World, rid :- Nat, rep :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t14-cancel w rid rep))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t14-cancel hf refuse]) (exact h)
  (cases ha (run-alive r))
  (simp only [t14-cancel hf ha refuse]) (exact h)
  (simp only [t14-cancel hf ha accept]) (exact (s9-run-cascade w _ h)))

(a/theorem s9-t16-close-scope [w :- World, s :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t16-close-scope w s))) true))
  (intro h)
  (cases hs (scope-has w s))
  (simp only [t16-close-scope hs refuse]) (exact h)
  (simp only [t16-close-scope hs accept]) (exact (s9-run-cascade w _ h)))

(a/theorem s9-t13-retire [w :- World, rid :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (t13-retire w rid)) true))
  (intro h) (simp only [t13-retire]) (exact (s9-run-cascade w _ h)))

(a/theorem s9-t15 [w :- World, z :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t15-resource-ack w z))) true))
  (intro h)
  (cases hg (ack-tok-ok w z))
  (simp only [t15-resource-ack hg refuse]) (exact h)
  (cases hf (resource-find w z)) (case' [some zr]) (case' [none])
  (simp only [t15-resource-ack hg hf refuse]) (exact h)
  (simp only [t15-resource-ack hg hf accept]) (exact (s9-t13-retire _ _ (s9-ack-raw w z _ h))))

(a/theorem s9-demote-epoch [w :- World, cid :- Nat, b :- Bool]
  (= (inv-i9 (demote-epoch w cid b)) (inv-i9 w))
  (cases b) (all_goals (simp only [demote-epoch s9-comp-upd])))

(a/theorem s9-end-basis [w :- World, cid :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (end-basis w cid)) true))
  (intro h)
  (cases hf (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [end-basis hf]) (exact h)
  (simp only [end-basis hf]) (exact (nat-fold-pres inv-i9 close-source s9-close-source _ _ h)))

(a/theorem s9-demote-finish [w :- World, cid :- Nat, vs :- (List Valid)]
  (=> (= (inv-i9 w) true) (= (inv-i9 (demote-finish w cid vs)) true))
  (intro h)
  (cases hf (comp-find w cid)) (case' [some c2]) (case' [none])
  (simp only [demote-finish hf]) (exact h)
  (cases hk (demote-keep w c2))
  (simp only [demote-finish hf hk s9-comp-del s9-drop-edges]) (exact h)
  (simp only [demote-finish hf hk s9-comp-upd]) (exact h))

(a/theorem s9-demote [w :- World, cid :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (demote w cid)) true))
  (intro h)
  (cases hc (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [demote hc]) (exact h)
  (cases hi (:idle c))
  (simp only [demote hc hi demote-edges])
  (have h1 := (Eq.trans (s9-demote-epoch _ cid (demote-cur w c)) (s9-run-cascade w (cancel-jobs (demote-cancels w c)) h)))
  (have h2 := (Eq.trans (s9-drop-edges _ (not-dep-of cid)) h1))
  (exact (s9-demote-finish _ cid _ (s9-end-basis _ cid h2)))
  (simp only [demote hc hi]) (exact h))


(a/theorem s9-detach [w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (detach w)) true))
  (intro h) (simp only [detach])
  (have hs (forall [w2 :- World, y :- Nat] (=> (= (inv-i9 w2) true) (= (inv-i9 (detach-source w2 y)) true))))
  (intros w2 y hw) (simp only [detach-source wake-closed])
  (exact (s9-t10-finalize-debtor _ y (s9-fold-fire _ _ _ (Eq.trans (s9-source-upd w2 y _) hw))))
  (have ht (forall [w2 :- World, y :- Nat] (= (inv-i9 (detach-task w2 y)) (inv-i9 w2))))
  (intros w2 y) (simp only [detach-task s9-task-upd])
  (have hc (forall [w2 :- World, y :- Nat] (= (inv-i9 (detach-comp w2 y)) (inv-i9 w2))))
  (intros w2 y) (simp only [detach-comp s9-comp-upd])
  (exact (s9-fold-frame detach-comp hc _ _ (s9-fold-frame detach-task ht _ _
           (nat-fold-pres inv-i9 detach-source hs _ w h)))))

(a/theorem s9-normalize-round [w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (normalize-round w)) true))
  (intro h) (simp only [normalize-round normalize-round-with-live])
  (exact (s9-detach _ (nat-fold-pres inv-i9 demote s9-demote _ _ (s9-run-cascade w _ h)))))

(a/theorem s9-normalize-loop [fuel :- (List Nat)]
  (forall [w :- World] (=> (= (inv-i9 w) true) (= (inv-i9 (normalize-loop fuel w)) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w hw) (simp only [normalize-loop]) (exact hw)
  (intros w hw)
  (cases hn (normalized w))
  (simp only [normalize-loop hn]) (exact (ih _ (s9-normalize-round w hw)))
  (simp only [normalize-loop hn]) (exact hw))

(a/theorem s9-normalize [w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (normalize w)) true))
  (intro h) (simp only [normalize]) (exact (s9-normalize-loop _ _ (s9-detach w h))))

(a/theorem s9-rule-r-round [w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (rule-r-round w)) true))
  (intro h) (simp only [rule-r-round rule-r-filter rule-r-filter-with-live])
  (exact (s9-filter-world _ _ (s9-normalize w h))))

(a/theorem s9-rule-r-loop [fuel :- (List Nat)]
  (forall [w :- World] (=> (= (inv-i9 w) true) (= (inv-i9 (rule-r-loop fuel w)) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w hw) (simp only [rule-r-loop]) (exact hw)
  (intros w hw)
  (cases hn (no-orphans w))
  (simp only [rule-r-loop hn]) (exact (ih _ (s9-rule-r-round w hw)))
  (simp only [rule-r-loop hn]) (exact hw))

(a/theorem s9-rule-r [w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (rule-r w)) true))
  (intro h) (simp only [rule-r]) (exact (s9-rule-r-loop _ _ (s9-rule-r-round w h))))

;; ---- engine.clj Parts A-E

(a/theorem s9-insert-edge-checked [w :- World, e :- EdgeRow]
  (= (inv-i9 (insert-edge-checked w e)) (inv-i9 w))
  (cases hk (edge-ok-in w e))
  (all_goals (simp only [insert-edge-checked hk s9-insert-edge-fresh])))


(a/theorem s9-add-run-scope [w :- World, of :- Nat, ep :- Nat, par :- Nat, ei :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (add-run-scope w of ep par ei)) true))
  (intro h) (simp only [add-run-scope s9-bump s9-scope-ins])
  (exact (s9-run-ins w _ (new-run-row-mode _ _ _ _ _) h)))

(a/theorem s9-raise-loop [fuel :- (List Nat)]
  (forall [d :- Nat, w :- World, todo :- (List RJ)]
    (=> (= (inv-i9 w) true) (= (inv-i9 (:world (raise-loop fuel d w todo))) true)))
  (induction fuel)
  (case [nil] (intros d w todo h) (cases todo) (all_goals (simp only [raise-loop])) (all_goals (exact h)))
  (case [cons u f ih]
    (intros d w todo h)
    (cases todo)
    (case [nil] (simp only [raise-loop]) (exact h))
    (case [cons j t]
      (cases hd (Nat.beq (:node j) d))
      (case [true] (simp only [raise-loop hd]) (exact h))
      (case [false]
        (cases hn (Nat.ble (:need j) (comp-rank w (:node j))))
        (case [true] (simp only [raise-loop hd hn]) (exact (ih d w t h)))
        (case [false]
          (simp only [raise-loop hd hn])
          (exact (ih d _ _ (Eq.trans (s9-comp-upd w _ _) h))))))))

(a/theorem s9-raise-run [w :- World, c :- Nat, d :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (raise-run w c d))) true))
  (intro h)
  (cases hd (comp-has w d))
  (simp only [raise-run hd]) (exact h)
  (simp only [raise-run hd]) (exact (s9-raise-loop (raise-fuel w) d w _ h)))

(a/theorem s9-react-add [w :- World, c :- Nat, v :- Valid]
  (=> (= (inv-i9 w) true) (= (inv-i9 (react-add w c v)) true))
  (intro h)
  (cases hk (react-ok w c v))
  (simp only [react-add hk]) (exact h)
  (simp only [react-add hk])
  (exact (s9-raise-run _ c (:debtor v) (Eq.trans (s9-insert-edge-checked w _) h))))

(a/theorem s9-react-edges [vs :- (List Valid)]
  (forall [w :- World, c :- Nat] (=> (= (inv-i9 w) true) (= (inv-i9 (react-edges w c vs)) true)))
  (induction vs)
  (case' [cons h t ih])
  (case' [nil])
  (intros w c hw) (simp only [react-edges]) (exact hw)
  (intros w c hw) (simp only [react-edges]) (exact (ih _ c (s9-react-add w c h hw))))

(a/theorem s9-react-loop [fuel :- (List Nat)]
  (forall [w :- World, q :- (List Nat)] (=> (= (inv-i9 w) true) (= (inv-i9 (react-loop fuel w q)) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w q hw) (simp only [react-loop]) (exact hw)
  (intros w q hw)
  (cases q)
  (simp only [react-loop]) (exact hw)
  (rename_i y t)
  (cases hc (comp-find w y)) (case' [some c]) (case' [none])
  (simp only [react-loop hc]) (exact (ih w t hw))
  (cases hi (:idle c))
  (simp only [react-loop hc hi]) (exact (ih w t hw))
  (simp only [react-loop hc hi react-one])
  (exact (ih _ _ (s9-react-edges (:validity c) _ (:id c) (Eq.trans (s9-comp-upd w _ _) hw)))))

(a/theorem s9-demand-reactive [w :- World, d :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (demand-reactive w d)) true))
  (intro h)
  (apply (demand-preserves (fn [z :- World] (= (inv-i9 z) true)) w d))
  (intros z y c hf hi ha hz)
  (simp only [react-one])
  (exact (s9-react-edges (:validity c) _ (:id c) (Eq.trans (s9-comp-upd z _ _) hz)))
  (intros z y c hf hi hz) (exact (Eq.trans (s9-comp-upd z _ _) hz))
  (exact h))

(a/theorem s9-spawn-rows [w :- World, owner :- Nat, ins :- (List Nat), loc :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (spawn-rows w owner ins loc)) true))
  (intro h) (simp only [spawn-rows])
  (exact (s9-add-run-scope _ _ _ _ _ (Eq.trans (s9-bump _) (Eq.trans (s9-task-ins w _) h)))))

(a/theorem s9-respawn-raw [w :- World, r :- RunRow, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (respawn-raw w r y)) true))
  (intro h) (simp only [respawn-raw])
  (exact (s9-run-upd _ _ _ keeps9-run-tick (Eq.trans (s9-comp-upd w _ _) h))))

(a/theorem s9-t4-spawn [w :- World, st :- Nat, body :- Nat, fresh :- Nat, ins :- (List Nat), flag :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t4-spawn w st body fresh ins flag))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t4-spawn ht refuse]) (exact h)
  (cases hr (respawn-target w r fresh)) (case' [some t]) (case' [none])
  (cases hf (Nat.beq fresh (:next-id w)))
  (simp only [t4-spawn ht hr hf refuse]) (exact h)
  (simp only [t4-spawn ht hr hf accept])
  (exact (s9-run-upd _ _ _ keeps9-run-tick (Eq.trans (s9-record-basis _ r fresh) (s9-spawn-rows w _ ins _ h))))
  (cases hi (nat-list-eq ins (:inputs t)))
  (simp only [t4-spawn ht hr hi refuse]) (exact h)
  (simp only [t4-spawn ht hr hi accept]) (exact (s9-respawn-raw w r fresh h)))

(a/theorem s9-t4-spawn-top [w :- World, sc :- Nat, body :- Nat, fresh :- Nat, ins :- (List Nat), flag :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t4-spawn-top w sc body fresh ins flag))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (scope-open-at w sc)))
  (simp only [t4-spawn-top hg refuse]) (exact h)
  (simp only [t4-spawn-top hg accept]) (exact (s9-spawn-rows w sc ins _ h)))

(a/theorem s9-t5-start [w :- World, cid :- Nat, fresh :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t5-start w cid fresh))) true))
  (intro h)
  (cases hc (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [t5-start hc refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (startable w c)))
  (simp only [t5-start hc hg refuse]) (exact h)
  (simp only [t5-start hc hg accept start-raw s9-comp-upd]) (exact (s9-add-run-scope w _ _ _ _ h)))

(a/theorem s9-mark-from [w :- World, c :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (mark-from w c)) true))
  (intro h) (simp only [mark-from]) (exact (s9-fold-frame mark-edge s9-mark-edge w _ h)))

(a/theorem s9-create-comp-raw [w :- World, c :- Nat, owner :- Nat, ins :- (List Nat), body :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (create-comp-raw w c owner ins body)) true))
  (intro h)
  (cases hf (comp-find w c)) (case' [some row]) (case' [none])
  (simp only [create-comp-raw hf s9-bump s9-comp-ins]) (exact h)
  (cases he (nat-list-eq (:inputs row) ins))
  (simp only [create-comp-raw hf he]) (exact (s9-mark-from _ c (Eq.trans (s9-comp-upd w _ _) h)))
  (simp only [create-comp-raw hf he s9-comp-upd]) (exact h))

(a/theorem s9-t27-rerun [w :- World, c :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t27-rerun w c))) true))
  (intro h)
  (cases hc (comp-find w c))
  (case [none] (simp only [t27-rerun hc refuse]) (exact h))
  (case [some r]
    (cases hi (:idle r))
    (case [true] (simp only [t27-rerun hc accept t27-rerun-raw hi t27-invalidate]) (exact (Eq.trans (s9-comp-upd w _ _) h)))
    (case [false] (simp only [t27-rerun hc accept t27-rerun-raw hi t27-restart])
      (exact (s9-mark-from _ c (Eq.trans (s9-comp-upd _ _ _) (Eq.trans (s9-comp-upd w _ _) h)))))))
(a/theorem s9-t3-create [w :- World, st :- Nat, c :- Nat, ins :- (List Nat), body :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t3-create w st c ins body))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t3-create ht refuse]) (exact h)
  (cases hg (create-ok w c))
  (simp only [t3-create ht hg refuse]) (exact h)
  (simp only [t3-create ht hg accept])
  (exact (s9-run-upd _ _ _ keeps9-run-tick (Eq.trans (s9-comp-upd _ _ _) (s9-create-comp-raw w c _ ins body h)))))

(a/theorem s9-t3-create-top [w :- World, sc :- Nat, c :- Nat, ins :- (List Nat), body :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t3-create-top w sc c ins body))) true))
  (intro h)
  (cases hg (Bool.and (create-ok w c) (scope-open-at w sc)))
  (simp only [t3-create-top hg refuse]) (exact h)
  (simp only [t3-create-top hg accept]) (exact (s9-create-comp-raw w c sc ins body h)))

(a/theorem s9-consume-entry [w :- World, e :- EdgeRow]
  (= (inv-i9 (consume-entry w e)) (inv-i9 w))
  (cases hf (deb-final w (:debtor e)))
  (all_goals (cases hc (body-entry w e)))
  (all_goals (simp only [consume-entry hc hf s9-edge-upd s9-remove-edge])))

(a/theorem s9-cancel-pred [w :- World, c :- CompRow]
  (=> (= (inv-i9 w) true) (= (inv-i9 (cancel-pred w c)) true))
  (intro h) (exact (s9-run-cascade _ _ (Eq.trans (s9-drop-edges _ _) (s9-run-cascade w _ h)))))

(a/theorem s9-cut-suffix [w :- World, c :- Nat, has :- Bool, cut :- Nat, cid :- Nat]
  (= (inv-i9 (cut-suffix w c has cut cid)) (inv-i9 w))
  (simp only [cut-suffix s9-comp-upd s9-drop-edges]))

(a/theorem s9-new-run-of [w :- World, c :- CompRow, ei :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (new-run-of w c ei)) true))
  (intro h) (simp only [new-run-of s9-comp-upd]) (exact (s9-add-run-scope w _ _ _ _ h)))

(a/theorem s9-t11-dispatch [w :- World, cid :- Nat, fresh :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t11-dispatch w cid fresh))) true))
  (intro h)
  (cases hc (comp-find w cid)) (case' [some c]) (case' [none])
  (simp only [t11-dispatch hc refuse]) (exact h)
  (cases hg (dispatchable w c fresh))
  (simp only [t11-dispatch hc hg refuse]) (exact h)
  (simp only [t11-dispatch hc hg accept])
  (have h1 := (s9-cancel-pred w c h))
  (cases hfresh (comp-find (cancel-pred w c) (:id c)))
  (case' [some current]) (case' [none])
  (simp only [dispatch-raw hfresh]) (exact h1)
  (cases he (entry-edge (cancel-pred w c) (:id current))) (case' [some e]) (case' [none])
  (simp only [dispatch-raw hfresh dispatch-selected he]) (exact (s9-new-run-of _ current _ (Eq.trans (s9-cut-suffix _ _ _ _ _) h1)))
  (simp only [dispatch-raw hfresh dispatch-selected he])
  (exact (s9-new-run-of _ current _ (Eq.trans (s9-consume-entry _ e) (Eq.trans (s9-cut-suffix _ _ _ _ _) h1)))))

(a/theorem s9-settle-edge [changed :- Bool, ver :- Nat, w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (settle-edge changed ver w y)) true))
  (intro h)
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [settle-edge hf]) (exact h)
  (simp only [settle-edge hf s9-unmark-edge])
  (cases hp (Nat.beq (:phase e) ph-armed))
  (simp only [hp]) (exact h)
  (cases hc (Bool.or (edge-behind ver e) (member-current w e)))
  (simp only [hp hc]) (exact h)
  (simp only [hp hc]) (exact (s9-fire-dep w e h)))

(a/theorem s9-settle-one [w :- World, d :- Nat, changed :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (settle-one w d changed)) true))
  (intro h) (simp only [settle-one settle-host])
  (exact (s9-fold-fire _ _ _ (nat-fold-pres inv-i9 (settle-edge changed (deb-version w d))
                                  (s9-settle-edge changed (deb-version w d)) _ w h))))

(a/theorem s9-settle-loop [fuel :- (List Nat)]
  (forall [w :- World, q :- (List Nat)] (=> (= (inv-i9 w) true) (= (inv-i9 (:world (settle-loop fuel w q))) true)))
  (induction fuel)
  (case' [cons h f ih])
  (case' [nil])
  (intros w q hw) (simp only [settle-loop]) (exact hw)
  (intros w q hw)
  (cases q)
  (simp only [settle-loop]) (exact hw)
  (rename_i d t)
  (simp only [settle-loop])
  (exact (ih _ _ (s9-settle-one w d false hw))))

(a/theorem s9-settle [w :- World, d :- Nat, changed :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (settle w d changed)) true))
  (intro h)
  (cases hr (ready-id w d))
  (simp only [settle hr]) (exact h)
  (simp only [settle hr settle-res])
  (exact (s9-settle-loop (settle-fuel w) _ _ (s9-settle-one w d changed h))))

(a/theorem s9-finalize-if-final [w :- World, d :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (finalize-if-final w d)) true))
  (intro h)
  (cases hf (deb-final w d))
  (simp only [finalize-if-final hf]) (exact h)
  (simp only [finalize-if-final hf]) (exact (s9-t10-finalize-debtor w d h)))

(a/theorem s9-complete-body [w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (complete-body w r res chg))) true))
  (intro h)
  (cases hc (comp-find w (:of r)))
  (case [none]
    (cases ht (task-find w (:of r)))
    (case [none] (simp only [complete-body hc ht]) (exact h))
    (case [some k]
      (simp only [complete-body hc ht complete-task])
      (exact (s9-fold-fire _ _ _ (s9-fold-frame res-cancel s9-res-cancel _ _ (Eq.trans (s9-task-upd w _ _) h))))))
  (case [some c]
    (cases he (Nat.beq (:epoch r) (:epoch c)))
    (case [false] (simp only [complete-body hc he]) (exact h))
    (case [true]
      (simp only [complete-body hc he complete-comp cancel-res])
      (exact (s9-settle _ _ _ (Eq.trans (s9-drop-edges _ (keep-completed-edge c)) (s9-fold-frame res-cancel s9-res-cancel _ _ (Eq.trans (s9-comp-upd w _ _) h))))))))

(a/theorem s9-retire-after [w :- World, rid :- Nat]
  (= (inv-i9 (retire-after w rid)) (inv-i9 w))
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [retire-after hf])
  (cases hr (retirable r))
  (all_goals (simp only [retire-after hf hr s9-cleanup-set])))

(a/theorem s9-t12-complete [w :- World, st :- Nat, tag :- Nat, v :- Nat, chg :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t12-complete w st tag v chg))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t12-complete ht refuse]) (exact h)
  (cases hn (run-normal r))
  (simp only [t12-complete ht hn refuse]) (exact h)
  (simp only [t12-complete ht hn accept])
  (apply (s9-oblig-done _ _ _))
  (simp only [complete-raw])
  (have h1 := (s9-run-upd w (:id r) run-complete-row keeps9-run-complete-row h))
  (have h2 := (s9-complete-body _ r (RunResult.mk tag v) chg h1))
  (exact (s9-finalize-if-final _ _ (s9-run-cascade _ _ (Eq.trans (s9-retire-after _ _) h2)))))


;; ---- Z#77 T28 retire-run
(a/theorem s9-ack-if [rid :- Nat, w :- World, z :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (ack-if rid w z)) true))
  (intro h)
  (cases hu (tbl-all (no-debtor z) (:edges w)))
  (case [false] (simp only [ack-if hu]) (exact h))
  (case [true] (simp only [ack-if hu]) (exact (s9-ack-raw w z rid h))))
(a/theorem s9-retire-pre [w :- World, r :- RunRow]
  (=> (= (inv-i9 w) true) (= (inv-i9 (retire-pre w r)) true))
  (intro h)
  (have h1 (= (inv-i9 (cancel-acts w (:id r))) true))
  (simp only [cancel-acts]) (exact (nat-fold-pres inv-i9 drop-act s9-drop-act _ w h))
  (have h2 := (nat-fold-pres inv-i9 (ack-if (:id r)) (s9-ack-if (:id r)) (:resources r) _ h1))
  (simp only [retire-pre]) (exact (s9-run-upd _ _ _ keeps9-run-drop-fins h2)))
(a/theorem s9-complete-raw [w :- World, r :- RunRow, res :- RunResult, chg :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (complete-raw w r res chg)) true))
  (intro h)
  (simp only [complete-raw])
  (have h1 := (s9-run-upd w (:id r) run-complete-row keeps9-run-complete-row h))
  (have h2 := (s9-complete-body _ r res chg h1))
  (exact (s9-finalize-if-final _ _ (s9-run-cascade _ _ (Eq.trans (s9-retire-after _ _) h2)))))
(a/theorem s9-retire-one [v :- Nat, w :- World, rid :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (retire-one v w rid)) true))
  (intro h)
  (cases hf (run-find w rid))
  (case [none] (simp only [retire-one hf]) (exact h))
  (case [some r]
    (have hp := (s9-retire-pre w r h))
    (cases hf1 (run-find (retire-pre w r) rid))
    (case [none] (simp only [retire-one hf hf1]) (exact hp))
    (case [some r1]
      (cases ha (Bool.and (run-alive r1) (run-of-local (retire-pre w r) r1)))
      (case [true] (simp only [retire-one hf hf1 ha]) (exact (s9-complete-raw _ r1 _ _ hp)))
      (case [false] (simp only [retire-one hf hf1 ha]) (exact (s9-t13-retire _ _ hp))))))
(a/theorem s9-t28-retire-local [w :- World, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t28-retire-local w v))) true))
  (intro h)
  (cases hm (tbl-any (run-of-local w) (:runs w)))
  (case [false] (simp only [t28-retire-local hm refuse]) (exact h))
  (case [true] (simp only [t28-retire-local hm accept])
    (exact (s9-oblig-locals _ (nat-fold-pres inv-i9 (retire-one v) (s9-retire-one v) (local-order w) w h)))))

;; ---- engine.clj Parts F, F2

(a/theorem s9-await-step [r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, acc :- AwAcc, d :- Nat]
  (=> (= (inv-i9 (:world acc)) true) (= (inv-i9 (:world (await-step r a mode k acc d))) true))
  (intro h)
  (cases hd (as-dep (:world acc) r d))
  (case [false]
    (simp only [await-step hd s9-insert-edge-checked]) (exact h))
  (case [true]
    (cases hs (site-edge (:edges (:world acc)) (:of r) (:effect-index r) d))
    (case [none]
      (simp only [await-step hd hs await-new-dep s9-comp-upd])
      (exact (s9-raise-run _ (:of r) d (Eq.trans (s9-insert-edge-checked _ _) h))))
    (case [some e]
      (simp only [await-step hd hs s9-comp-upd s9-edge-upd]) (exact h))))

(a/theorem s9-await-wire [r :- RunRow, a :- Nat, mode :- Nat, k :- Nat, ds :- (List Nat)]
  (forall [acc :- AwAcc] (=> (= (inv-i9 (:world acc)) true) (= (inv-i9 (:world (await-wire r a mode k acc ds))) true)))
  (induction ds)
  (case' [cons d t ih])
  (case' [nil])
  (intros acc h) (simp only [await-wire]) (exact h)
  (intros acc h) (simp only [await-wire]) (exact (ih _ (s9-await-step r a mode k acc d h))))

(a/theorem s9-fast-fill [ps :- (List DE), w :- World, d :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (fast-fill ps w d)) true))
  (intro h)
  (cases hr (fast-ready w d))
  (simp only [fast-fill hr]) (exact h)
  (cases hm (still-member w (pair-edge d ps)))
  (simp only [fast-fill hr hm]) (exact h)
  (simp only [fast-fill hr hm]) (exact (s9-fire-edge _ w _ h)))

(a/theorem s9-park-if [w :- World, a :- Nat, rid :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (park-if w a rid)) true))
  (intro h)
  (cases ha (act-has w a))
  (simp only [park-if ha]) (exact h)
  (simp only [park-if ha]) (exact (s9-run-upd w rid run-park-row keeps9-run-park-row h)))

(a/theorem s9-await-raw [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
  (=> (= (tbl-all (run-not-of (:id r)) (:runs w)) true) (= (inv-i9 w) true) (= (inv-i9 (await-raw w r ds mode k mine)) true))
  (intros hn h)
  (have h0 (= (inv-i9 (await-pre w r ds mode k mine)) true))
  (simp only [await-pre])
  (have hc (= (tbl-all (run-not-of (:run (ActRow.mk (:next-id w) (:id r) mode (List.nil Member) (none-slots ds) (nat-len ds) k mine)))
                       (:runs (run-upd w (:id r) run-tick))) true))
  (exact (not-of-tick w (:id r) hn))
  (have ha := (s9-act-ins (run-upd w (:id r) run-tick)
                (ActRow.mk (:next-id w) (:id r) mode (List.nil Member) (none-slots ds) (nat-len ds) k mine)
                hc (s9-run-upd w _ _ keeps9-run-tick h)))
  (exact (nat-fold-pres inv-i9 demand-reactive s9-demand-reactive _ _ (Eq.trans (s9-bump _) ha)))
  (have h1 (= (inv-i9 (:world (await-acc w r ds mode k mine))) true))
  (exact (s9-await-wire r (:next-id w) mode k (nat-distinct ds)
           (AwAcc.mk (await-pre w r ds mode k mine) (List.nil DE) true) h0))
  (simp only [await-raw await-post])
  (exact (nat-fold-pres inv-i9 finalize-if-final s9-finalize-if-final _ _
           (s9-park-if _ _ _ (nat-fold-pres inv-i9 (fast-fill (:pairs (await-acc w r ds mode k mine)))
                                  (s9-fast-fill (:pairs (await-acc w r ds mode k mine))) _ _
                                  (Eq.trans (s9-act-upd _ _ _ (act-set-members-run _)) h1))))))

(a/theorem s9-t6-await [w :- World, st :- Nat, ds :- (List Nat), mode :- Nat, k :- Nat, fresh :- Nat, mine :- (List Nat)]
  (=> (= (well-formed w) true) (= (inv-i9 w) true) (= (inv-i9 (:world (t6-await w st ds mode k fresh mine))) true))
  (intros hs h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t6-await ht refuse]) (exact h)
  (cases hg (Bool.and (await-ok w r ds mode fresh) (:ok (await-acc w r ds mode k mine))))
  (simp only [t6-await ht hg refuse]) (exact h)
  (have hg2 := hg)
  (simp only [await-ok Bool.and_eq_true] at hg2)
  (simp only [t6-await ht hg accept])
  (exact (s9-await-raw w r ds mode k mine (tok-not-of w st r hs ht (And.left (And.right (And.left hg2)))) h)))

(a/theorem s9-host-await-dem [w :- World, d :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (host-await-dem w d)) true))
  (intro h) (simp only [host-await-dem])
  (exact (s9-demand-reactive _ d (Eq.trans (s9-insert-edge-checked w _) h))))

(a/theorem s9-t22-host-await [w :- World, d :- Nat, fresh :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t22-host-await w d fresh))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (deb-exists w d)))
  (simp only [t22-host-await hg refuse]) (exact h)
  (simp only [t22-host-await hg accept])
  (have h1 := (s9-host-await-dem w d h))
  (cases hr (fast-ready (host-await-dem w d) d))
  (simp only [host-await-raw hr]) (exact h1)
  (simp only [host-await-raw hr]) (exact (s9-fire-edge _ _ _ h1)))

(a/theorem s9-t22-host-unawait [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t22-host-unawait w y))) true))
  (intro h)
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [t22-host-unawait hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:kind e) ek-wait) (Nat.beq (:creditor e) 0)))
  (simp only [t22-host-unawait hf hg refuse]) (exact h)
  (simp only [t22-host-unawait hf hg accept s9-remove-edge]) (exact h))

(a/theorem s9-t8-observe-any-kind [w :- World, d :- Nat, cb :- Nat, fresh :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t8-observe-any-kind w d cb fresh))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (edge-ok-in w (observe-edge w d cb))))
  (simp only [t8-observe-any-kind hg refuse]) (exact h)
  (simp only [t8-observe-any-kind hg accept])
  (have h1 := (s9-demand-reactive _ d (Eq.trans (s9-insert-edge-fresh w (observe-edge w d cb)) h)))
  (cases hr (observe-ready (demand-reactive (insert-edge-fresh w (observe-edge w d cb)) d) d))
  (simp only [observe-raw hr]) (exact h1)
  (simp only [observe-raw hr]) (exact (s9-fire-edge _ _ _ h1)))


(a/theorem s9-t8-observe [w :- World, d :- Nat, cb :- Nat, fresh :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t8-observe w d cb fresh))) true))
  (intro h)
  (cases hs (source-kind-at w sk-stream d))
  (simp only [t8-observe hs]) (exact (s9-t8-observe-any-kind w d cb fresh h))
  (simp only [t8-observe hs refuse]) (exact h))
(a/theorem s9-new-pub-handle [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (new-pub-handle w y))) true))
  (intro h)
  (cases hp (pub-find w y)) (case' [some p]) (case' [none])
  (simp only [new-pub-handle hp refuse]) (exact h)
  (cases hh (Nat.beq (:handles p) 0))
  (all_goals (simp only [new-pub-handle hp hh refuse accept s9-pub-upd]))
  (all_goals (exact h)))

(a/theorem s9-new-source-handle [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (new-source-handle w y))) true))
  (intro h)
  (cases hs (source-find w y)) (case' [some s]) (case' [none])
  (simp only [new-source-handle hs]) (exact (s9-new-pub-handle w y h))
  (cases hh (Nat.beq (:handles s) 0))
  (all_goals (simp only [new-source-handle hs hh refuse accept s9-source-upd]))
  (all_goals (exact h)))

(a/theorem s9-new-task-handle [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (new-task-handle w y))) true))
  (intro h)
  (cases ht (task-find w y)) (case' [some t]) (case' [none])
  (simp only [new-task-handle ht]) (exact (s9-new-source-handle w y h))
  (cases hh (Nat.beq (:handles t) 0))
  (all_goals (simp only [new-task-handle ht hh refuse accept s9-task-upd]))
  (all_goals (exact h)))

(a/theorem s9-t-reject [w :- World, st :- Nat, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-reject w st y))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-reject ht refuse]) (exact h))
  (case [some r]
    (cases hc (comp-find w (:of r)))
    (case [none] (simp only [t-reject ht hc refuse]) (exact h))
    (case [some c]
      (cases hg (Bool.and (Bool.not (:idle c)) (reach-mem y (created-ids (:basis c)))))
      (case [false] (simp only [t-reject ht hc hg refuse]) (exact h))
      (case [true] (simp only [t-reject ht hc hg accept]) (exact (Eq.trans (s9-comp-upd w _ _) h))))))

(a/theorem s9-t-handle-new [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-handle-new w y))) true))
  (intro h)
  (cases hc (comp-find w y)) (case' [some c]) (case' [none])
  (simp only [t-handle-new hc]) (exact (s9-new-task-handle w y h))
  (cases hh (Nat.beq (:handles c) 0))
  (simp only [t-handle-new hc hh refuse]) (exact h)
  (cases ht (:tomb c))
  (all_goals (simp only [t-handle-new hc hh ht refuse accept s9-comp-upd]))
  (all_goals (exact h)))
(a/theorem s9-t-handle-new-own [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-handle-new-own w y))) true))
  (intro h)
  (cases hi (inherited w y))
  (simp only [t-handle-new-own hi]) (exact (s9-t-handle-new w y h))
  (simp only [t-handle-new-own hi refuse]) (exact h))
(a/theorem s9-t-handle-drop [w :- World, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-handle-drop w y))) true))
  (intro h)
  (cases hi (inherited w y))
  (simp only [t-handle-drop hi]) (exact (s9-t19 w y h))
  (simp only [t-handle-drop hi refuse]) (exact h))

(a/theorem s9-t-deliver [w :- World, s :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-deliver w s v))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t-deliver hf refuse]) (exact h)
  (cases hd (deliverable sr))
  (simp only [t-deliver hf hd refuse]) (exact h)
  (simp only [t-deliver hf hd accept deliver-raw deliver-fire])
  (exact (s9-t10-finalize-debtor _ s (s9-fold-fire _ _ _ (s9-fold-fire _ _ _ (Eq.trans (s9-source-upd w s _) h))))))

(a/theorem s9-serve-or [w :- World, s :- Nat, res :- RunResult, keep :- (=> SourceRow SourceRow)]
  (=> (= (inv-i9 w) true) (= (inv-i9 (serve-or w s res keep)) true))
  (intro h)
  (cases hw (Nat.beq (oldest-waiter w s) 0))
  (simp only [serve-or hw]) (exact (s9-fire-edge _ w _ h))
  (simp only [serve-or hw s9-source-upd]) (exact h))

(a/theorem s9-t-post [w :- World, s :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-post w s v))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t-post hf refuse]) (exact h)
  (cases hk (open-kind sk-mailbox sr))
  (simp only [t-post hf hk refuse]) (exact h)
  (simp only [t-post hf hk accept post-raw]) (exact (s9-serve-or _ s _ _ (Eq.trans (s9-source-upd w s _) h))))

(a/theorem s9-t-release [w :- World, s :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-release w s))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t-release hf refuse]) (exact h)
  (cases hk (releasable sr))
  (simp only [t-release hf hk refuse]) (exact h)
  (simp only [t-release hf hk accept release-raw]) (exact (s9-serve-or _ s _ _ (Eq.trans (s9-source-upd w s _) h))))

(a/theorem s9-t-take [w :- World, st :- Nat, s :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (inv-i9 w) true) (= (inv-i9 (:world (t-take w st s k fresh))) true))
  (intros hs h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-take ht refuse]) (exact h))
  (case [some r]
    (cases hf (source-find w s))
    (case [none] (simp only [t-take ht hf refuse]) (exact h))
    (case [some sr]
      (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (takeable sr))))
      (case [false] (simp only [t-take ht hf hg refuse]) (exact h))
      (case [true]
        (have hg2 := hg)
        (simp only [Bool.and_eq_true] at hg2)
        (have hn := (tok-not-of w st r hs ht (And.left (And.right hg2))))
        (cases ha (take-ready w r sr))
        (case [false]
          (simp only [t-take ht hf hg ha accept take-park])
          (have hc (= (tbl-all (run-not-of (:run (take-act w r k))) (:runs w)) true))
          (simp only [take-act]) (exact hn)
          (exact (s9-run-upd _ _ _ keeps9-run-tick-park
                   (Eq.trans (s9-insert-edge-checked _ _) (Eq.trans (s9-bump _) (s9-act-ins w (take-act w r k) hc h))))))
        (case [true]
          (simp only [t-take ht hf hg ha accept take-now s9-bump])
          (exact (s9-run-upd _ _ _ keeps9-run-tick (Eq.trans (s9-source-upd w s _) h))))))))

;; Z#55: arm = the resource (arm-raw), then the park on its wait edge (take-park, as T6)
(a/theorem s9-t17-arm [w :- World, st :- Nat, kind :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (inv-i9 w) true) (= (inv-i9 (:world (t17-arm w st kind k fresh))) true))
  (intros hs h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t17-arm ht refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (Bool.and (run-normal r) (arm-allowed w r kind))))
  (simp only [t17-arm ht hg refuse]) (exact h)
  (have hg2 := hg)
  (simp only [Bool.and_eq_true] at hg2)
  (have hn := (tok-not-of w st r hs ht (And.left (And.right hg2))))
  (have h0 := (arm-pub-frame inv-i9 (fn [w2 :- World, v :- (List PubRow)] (Eq.refl (inv-i9 w2))) w kind (:next-id w) h))
  (have h1 (= (inv-i9 (arm-raw (arm-pub w kind (:next-id w)) r kind)) true))
  (simp only [arm-raw])
  (exact (s9-run-upd _ _ _ (keeps9-run-arm _) (Eq.trans (s9-bump _) (Eq.trans (s9-resource-ins _ _) h0))))
  (have hc (= (tbl-all (run-not-of (:id r)) (:runs (arm-raw (arm-pub w kind (:next-id w)) r kind))) true))
  (exact (tbl-all-upd RunRow run-id (:id r) (run-arm (:next-id w)) (run-not-of (:id r)) (run-not-of (:id r))
           (fn [q :- RunRow, a1 :- (= (run-not-of (:id r) q) true), a2 :- (= (Nat.beq (run-id q) (:id r)) true)] a1)
           (fn [q :- RunRow, a1 :- (= (run-not-of (:id r) q) true), a2 :- (= (Nat.beq (run-id q) (:id r)) false)] a1)
           (:runs w) hn))
  (simp only [t17-arm ht hg accept arm-park take-park])
  (exact (s9-run-upd _ _ _ keeps9-run-tick-park
           (Eq.trans (s9-insert-edge-checked _ _)
             (Eq.trans (s9-bump _) (s9-act-ins _ (take-act (arm-raw (arm-pub w kind (:next-id w)) r kind) (run-arm (:next-id w) r) k) hc h1))))))

(a/theorem s9-t-finally-enter [w :- World, st :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-finally-enter w st))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-finally-enter ht refuse]) (exact h)
  (cases hg (region-open-ok r))
  (simp only [t-finally-enter ht hg refuse]) (exact h)
  (simp only [t-finally-enter ht hg accept]) (exact (s9-run-upd w _ _ (keeps9-run-fin-push _) h)))

(a/theorem s9-t-finally-exit [w :- World, st :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-finally-exit w st))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-finally-exit ht refuse]) (exact h))
  (case [some r]
    (cases he (finally-exit-refused (:finalizers r)))
    (case [true] (simp only [t-finally-exit ht he refuse]) (exact h))
    (case [false] (simp only [t-finally-exit ht he accept]) (exact (s9-run-upd w _ _ keeps9-run-fin-exit h)))))

(a/theorem s9-t-finally-leave [w :- World, st :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-finally-leave w st))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-finally-leave ht refuse]) (exact h))
  (case [some r]
    (cases he (finally-leave-refused (:finalizers r)))
    (case [true] (simp only [t-finally-leave ht he refuse]) (exact h))
    (case [false] (simp only [t-finally-leave ht he accept]) (exact (s9-run-upd w _ _ keeps9-run-fin-pop h)))))

(a/theorem s9-t-slice-exit [w :- World, rid :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-slice-exit w rid))) true))
  (intro h)
  (cases hf (run-find w rid))
  (case [none] (simp only [t-slice-exit hf refuse]) (exact h))
  (case [some r]
    (cases hg (exit-ready r))
    (case [false] (simp only [t-slice-exit hf hg refuse]) (exact h))
    (case [true]
      (simp only [t-slice-exit hf hg accept])
      (exact (s9-t13-retire _ _ (s9-run-upd w _ _ keeps9-run-fin-pop-end h))))))

(a/theorem s9-t14-host-cancel [w :- World, rid :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t14-host-cancel w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t14-host-cancel hf refuse]) (exact h)
  (cases hg (host-cancel-ok w r))
  (cases hd (host-cancel-done w r))
  (simp only [t14-host-cancel hf hg cancel-done hd refuse]) (exact h)
  (simp only [t14-host-cancel hf hg cancel-done hd accept]) (exact (s9-run-cascade w _ h))
  (simp only [t14-host-cancel hf hg]) (exact (s9-t14-cancel w rid false h)))

(a/theorem s9-t-open-scope [w :- World, st :- Nat, s :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-open-scope w st s))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-open-scope ht refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq s (:next-id w)) (open-ok w r)))
  (all_goals (simp only [t-open-scope ht hg refuse accept s9-bump s9-scope-ins]))
  (all_goals (exact h)))

(a/theorem s9-t-close-scope [w :- World, s :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-close-scope w s))) true))
  (intro h)
  (cases hg (scope-explicit-at w s))
  (simp only [t-close-scope hg close-absent-world]) (exact h)
  (simp only [t-close-scope hg]) (exact (s9-t16-close-scope w s h)))

(a/theorem s9-t-detach [w :- World, k :- Nat, s :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-detach w k s))) true))
  (intro h)
  (cases hf (task-find w k)) (case' [some t]) (case' [none])
  (simp only [t-detach hf refuse]) (exact h)
  (cases hg (detach-ok w t s))
  (simp only [t-detach hf hg refuse]) (exact h)
  (simp only [t-detach hf hg accept remove-empty-at detach-move])
  (exact (s9-remove-if-empty _ _ (Eq.trans (s9-scope-upd _ _ _) (Eq.trans (s9-task-upd w _ _) h)))))

(a/theorem s9-zero-handles [w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (zero-handles w)) true))
  (intro h) (simp only [zero-handles])
  (have hc (forall [w2 :- World, y :- Nat] (= (inv-i9 (comp-zero-handles w2 y)) (inv-i9 w2))))
  (intros w2 y) (simp only [comp-zero-handles s9-comp-upd])
  (have ht (forall [w2 :- World, y :- Nat] (= (inv-i9 (task-zero-handles w2 y)) (inv-i9 w2))))
  (intros w2 y) (simp only [task-zero-handles s9-task-upd])
  (have hs (forall [w2 :- World, y :- Nat] (= (inv-i9 (source-zero-handles w2 y)) (inv-i9 w2))))
  (intros w2 y) (simp only [source-zero-handles s9-source-upd])
  (have hp (forall [w2 :- World, y :- Nat] (= (inv-i9 (pub-zero-handles w2 y)) (inv-i9 w2))))
  (intros w2 y) (simp only [pub-zero-handles s9-pub-upd])
  (have hr (forall [w2 :- World, y :- Nat] (= (inv-i9 (router-zero-handles w2 y)) (inv-i9 w2))))
  (intros w2 y) (simp only [router-zero-handles s9-router-upd])
  (exact (s9-fold-frame router-zero-handles hr _ _ (s9-fold-frame pub-zero-handles hp _ _ (s9-fold-frame source-zero-handles hs _ _
           (s9-fold-frame task-zero-handles ht _ _ (s9-fold-frame comp-zero-handles hc w _ h)))))))
(a/theorem s9-inherit-zero [w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (inherit-zero w)) true))
  (intro h) (simp only [inherit-zero])
  (have hc (forall [w2 :- World, y :- Nat] (= (inv-i9 (comp-zero-handles w2 y)) (inv-i9 w2))))
  (intros w2 y) (simp only [comp-zero-handles s9-comp-upd])
  (have ht (forall [w2 :- World, y :- Nat] (= (inv-i9 (task-zero-handles w2 y)) (inv-i9 w2))))
  (intros w2 y) (simp only [task-zero-handles s9-task-upd])
  (have hs (forall [w2 :- World, y :- Nat] (= (inv-i9 (source-zero-handles w2 y)) (inv-i9 w2))))
  (intros w2 y) (simp only [source-zero-handles s9-source-upd])
  (have hr (forall [w2 :- World, y :- Nat] (= (inv-i9 (router-zero-handles w2 y)) (inv-i9 w2))))
  (intros w2 y) (simp only [router-zero-handles s9-router-upd])
  (exact (s9-fold-frame router-zero-handles hr _ _ (s9-fold-frame source-zero-handles hs _ _
           (s9-fold-frame task-zero-handles ht _ _ (s9-fold-frame comp-zero-handles hc w _ h))))))

(a/theorem s9-close-scope-keep [ks :- (List Nat), w :- World, s :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (close-scope-keep ks w s)) true))
  (intro h)
  (cases hs (scope-has w s))
  (simp only [close-scope-keep hs]) (exact h)
  (simp only [close-scope-keep hs t16-close-with-subtree])
  (exact (s9-remove-if-empty _ _ (s9-close-local w _ h))))
(a/theorem s9-done-res-cancel [w :- World, rid :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (done-res-cancel w rid)) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [done-res-cancel hf]) (exact h)
  (cases hd (run-done-normal r))
  (simp only [done-res-cancel hf hd]) (exact h)
  (simp only [done-res-cancel hf hd cancel-res]) (exact (s9-fold-frame res-cancel s9-res-cancel _ _ h)))
(a/theorem s9-t21-release-world [w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t21-release-world w))) true))
  (intro h)
  (cases hr (:released w))
  (simp only [t21-release-world hr accept release-world-raw wind-close wind-start s9-set-winding])
  (exact (s9-oblig-sweep _ (s9-run-cascade _ _ (nat-fold-pres inv-i9 _ (s9-close-scope-keep _) _ _
           (nat-fold-pres inv-i9 done-res-cancel s9-done-res-cancel _ _ (s9-zero-handles _
           (Eq.trans (s9-set-base _ _) (Eq.trans (s9-set-pending-act _ _) (Eq.trans (s9-set-pins _ _)
             (Eq.trans (s9-drop-edges _ _) (Eq.trans (s9-set-released _ _) (Eq.trans (s9-set-winding w _) h))))))))))))
  (simp only [t21-release-world hr refuse]) (exact h))

(a/theorem s9-t-inherit [w :- World, z :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-inherit w z))) true))
  (intro h)
  (cases hr (:released w))
  (simp only [t-inherit hr accept inherit-raw]) (exact (Eq.trans (s9-set-pending-act _ _) (Eq.trans (s9-set-pubs _ _) (s9-inherit-zero w h))))
  (simp only [t-inherit hr refuse]) (exact h))
(a/theorem s9-act-owed [w :- World]
  (=> (= (inv-i9 w) true) (= (inv-i9 (act-owed w)) true))
  (intro h) (simp only [act-owed])
  (exact (nat-fold-pres inv-i9 oblig-running s9-oblig-running _ _ (Eq.trans (s9-set-owed _ _) (Eq.trans (s9-set-unborn w _) h)))))
(a/theorem s9-t-resource-fire [w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-resource-fire w z tag v))) true))
  (intro h)
  (cases hd (act-due w z))
  (case [false] (simp only [t-resource-fire hd]) (exact (s9-t18-resource-fire w z tag v h)))
  (case [true]
    (cases ha (:accepted (t18-resource-fire (act-owed w) z tag v)))
    (case [false] (simp only [t-resource-fire hd ha refuse]) (exact h))
    (case [true] (simp only [t-resource-fire hd ha]) (exact (s9-t18-resource-fire _ z tag v (s9-act-owed w h))))))

(a/theorem s9-t1-create-nonstream [w :- World, st :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t1-create-nonstream w st kind v fresh))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t1-create-nonstream ht refuse]) (exact h))
  (case [some r]
    (cases ho (readopt-source w r fresh))
    (case [none]
      (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (source-kind-ok kind)))
      (case [false] (simp only [t1-create-nonstream ht ho hg refuse]) (exact h))
      (case [true]
        (simp only [t1-create-nonstream ht ho hg accept create-source-in-run])
        (exact (s9-run-upd _ _ _ keeps9-run-tick
                 (Eq.trans (s9-record-basis _ r _) (Eq.trans (s9-bump _) (Eq.trans (s9-source-ins w _) h)))))))
    (case [some sx]
      (cases hk (source-compatible sx kind v))
      (case [false] (simp only [t1-create-nonstream ht ho hk refuse]) (exact h))
      (case [true] (simp only [t1-create-nonstream ht ho hk accept]) (exact (s9-respawn-raw w r fresh h))))))


(a/theorem s9-t-create-link [w :- World, st :- Nat, l :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-create-link w st l))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t-create-link ht refuse]) (exact h))
  (case [some r]
    (cases ho (readopt-source w r l))
    (case [none]
      (cases hg (Nat.beq l (:next-id w)))
      (case [false] (simp only [t-create-link ht ho hg refuse]) (exact h))
      (case [true]
        (simp only [t-create-link ht ho hg accept create-link-in-run])
        (exact (s9-run-upd _ _ _ keeps9-run-tick
                 (Eq.trans (s9-record-basis _ r _) (Eq.trans (s9-bump _) (Eq.trans (s9-source-ins w _) h)))))))
    (case [some sx]
      (cases hk (Nat.beq (:kind sx) sk-link))
      (case [false] (simp only [t-create-link ht ho hk refuse]) (exact h))
      (case [true] (simp only [t-create-link ht ho hk accept]) (exact (s9-respawn-raw w r l h))))))

(a/theorem s9-t-create-link-top [w :- World, sc :- Nat, l :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-create-link-top w sc l))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq l (:next-id w)) (scope-open-at w sc)))
  (simp only [t-create-link-top hg refuse]) (exact h)
  (simp only [t-create-link-top hg accept s9-bump s9-source-ins]) (exact h))

(a/theorem s9-stream-rows [w :- World, o :- Nat, v :- Nat]
  (= (inv-i9 (stream-rows w o v)) (inv-i9 w))
  (simp only [stream-rows s9-bump s9-source-ins]))

(a/theorem s9-t1-create-stream [w :- World, st :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t1-create-stream w st v fresh))) true))
  (intro h)
  (cases ht (tok-run w st))
  (case [none] (simp only [t1-create-stream ht refuse]) (exact h))
  (case [some r]
    (cases ho (readopt-source w r fresh))
    (case [none]
      (cases hg (Nat.beq fresh (:next-id w)))
      (case [false] (simp only [t1-create-stream ht ho hg refuse]) (exact h))
      (case [true]
        (simp only [t1-create-stream ht ho hg accept create-stream-in-run])
        (exact (s9-run-upd _ _ _ keeps9-run-tick
                 (Eq.trans (s9-record-basis _ r _) (Eq.trans (s9-stream-rows w _ _) h))))))
    (case [some sx]
      (cases hk (source-compatible sx sk-stream v))
      (case [false] (simp only [t1-create-stream ht ho hk refuse]) (exact h))
      (case [true] (simp only [t1-create-stream ht ho hk accept]) (exact (s9-respawn-raw w r fresh h))))))

(a/theorem s9-t1-create-source [w :- World, st :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t1-create-source w st kind v fresh))) true))
  (intro h)
  (cases hk (Nat.beq kind sk-stream))
  (simp only [t1-create-source hk]) (exact (s9-t1-create-nonstream w st kind v fresh h))
  (simp only [t1-create-source hk]) (exact (s9-t1-create-stream w st v fresh h)))

(a/theorem s9-t1-create-source-top [w :- World, sc :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t1-create-source-top w sc kind v fresh))) true))
  (intro h)
  (cases hk (Nat.beq kind sk-stream))
  (simp only [t1-create-source-top hk]) (exact (s9-t1-create-nonstream-top w sc kind v fresh h))
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (scope-open-at w sc)))
  (simp only [t1-create-source-top hk hg refuse]) (exact h)
  (simp only [t1-create-source-top hk hg accept s9-stream-rows]) (exact h))

(a/theorem s9-t-link-demand [w :- World, l :- Nat, k :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-link-demand w l k))) true))
  (intro h)
  (cases hf (source-find w l)) (case' [some s]) (case' [none])
  (simp only [t-link-demand hf refuse]) (exact h)
  (cases hg (demand-ok w s l k))
  (simp only [t-link-demand hf hg refuse]) (exact h)
  (cases hk (Nat.beq k l))
  (case [true] (simp only [t-link-demand hf hg hk accept s9-source-upd]) (exact h))
  (simp only [t-link-demand hf hg hk accept link-demand-raw])
  (exact (Eq.trans (s9-source-upd _ l _) (Eq.trans (s9-task-upd _ _ _) (s9-spawn-rows w _ _ _ h)))))

(a/theorem s9-t-link-realize [w :- World, l :- Nat, tag :- Nat, v :- Nat, n :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-link-realize w l tag v n))) true))
  (intro h)
  (cases hf (source-find w l)) (case' [some s]) (case' [none])
  (simp only [t-link-realize hf refuse]) (exact h)
  (cases hg (link-can-realize w s tag))
  (simp only [t-link-realize hf hg refuse]) (exact h)
  (simp only [t-link-realize hf hg])
  (cases h1 (Nat.beq tag res-ok))
  (case [true]
    (cases h2 (Nat.beq n (:next-id w)))
    (case [false] (simp only [link-realize-raw h1 h2 refuse]) (exact h))
    (case [true] (simp only [link-realize-raw h1 h2 accept link-next-raw])
      (exact (s9-realize-link _ l v false _ (Eq.trans (s9-bump _) (Eq.trans (s9-source-ins w _) h))))))
  (case [false]
    (cases h2 (Nat.beq n 0))
    (case [false] (simp only [link-realize-raw h1 h2 refuse]) (exact h))
    (case [true]
      (cases h3 (Nat.beq tag res-none))
      (case [true] (simp only [link-realize-raw h1 h2 h3 accept]) (exact (s9-realize-link w l 0 false 0 h)))
      (case [false]
        (cases h4 (Nat.beq tag res-err))
        (case [false] (simp only [link-realize-raw h1 h2 h3 h4 refuse]) (exact h))
        (case [true] (simp only [link-realize-raw h1 h2 h3 h4 accept]) (exact (s9-realize-link w l v true 0 h)))))))

(a/theorem s9-t-append [w :- World, s :- Nat, v :- Nat, t :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-append w s v t))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t-append hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream sr) (Bool.and (Nat.beq t (:next-id w)) (link-pending w (:tail sr)))))
  (simp only [t-append hf hg refuse]) (exact h)
  (simp only [t-append hf hg accept append-raw])
  (exact (s9-realize-link _ _ v false _ (Eq.trans (s9-bump _) (Eq.trans (s9-source-ins _ _) (Eq.trans (s9-source-upd w s _) h))))))

(a/theorem s9-t-close [w :- World, s :- Nat, tag :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-close w s tag v))) true))
  (intro h)
  (cases hf (source-find w s)) (case' [some sr]) (case' [none])
  (simp only [t-close hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream sr) (close-tag-ok tag)))
  (simp only [t-close hf hg refuse]) (exact h)
  (simp only [t-close hf hg accept close-raw])
  (exact (s9-close-source _ s (s9-end-link w _ _ v h))))


(a/theorem s9-t-schedule [w :- World, rid :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-schedule w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-schedule hf refuse]) (exact h)
  (cases hg (schedule-ok w r))
  (simp only [t-schedule hf hg refuse]) (exact h)
  (simp only [t-schedule hf hg accept]) (exact (s9-run-upd w rid run-enter-row keeps9-run-enter-row h)))

(a/theorem s9-t-finalize [w :- World, rid :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-finalize w rid))) true))
  (intro h)
  (cases hf (run-find w rid)) (case' [some r]) (case' [none])
  (simp only [t-finalize hf refuse]) (exact h)
  (cases hg (cleanup-ready w r))
  (simp only [t-finalize hf hg refuse]) (exact h)
  (simp only [t-finalize hf hg accept]) (exact (s9-run-upd w rid run-enter-row keeps9-run-enter-row h)))

;; §4.3 routers
(a/theorem s9-router-stream-rows [w :- World]
  (= (inv-i9 (router-stream-rows w)) (inv-i9 w))
  (simp only [router-stream-rows s9-source-upd s9-stream-rows]))
(a/theorem s9-terminal-link [w :- World]
  (= (inv-i9 (terminal-link w)) (inv-i9 w))
  (simp only [terminal-link s9-source-upd s9-bump s9-source-ins]))
(a/theorem s9-reply-rows [w :- World]
  (= (inv-i9 (reply-rows w)) (inv-i9 w))
  (simp only [reply-rows s9-bump s9-source-ins]))
(a/theorem s9-router-rows [w :- World, owner :- Nat, scope :- Nat, loc :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (router-rows w owner scope loc)) true))
  (intro h) (simp only [router-rows s9-task-upd])
  (exact (s9-spawn-rows _ owner _ loc (Eq.trans (s9-terminal-link _) (Eq.trans (s9-router-stream-rows _)
           (Eq.trans (s9-router-ins _ _) (Eq.trans (s9-bump w) h)))))))
(a/theorem s9-t-router-create [w :- World, st :- Nat, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-router-create w st y))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t-router-create ht refuse]) (exact h)
  (cases hx (Nat.beq y (:next-id w)))
  (simp only [t-router-create ht hx refuse]) (exact h)
  (simp only [t-router-create ht hx accept])
  (exact (s9-run-upd _ _ _ keeps9-run-tick (Eq.trans (s9-record-basis _ r _) (s9-router-rows w _ _ _ h)))))
(a/theorem s9-t-router-create-top [w :- World, sc :- Nat, y :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-router-create-top w sc y))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq y (:next-id w)) (scope-open-at w sc)))
  (simp only [t-router-create-top hg refuse]) (exact h)
  (simp only [t-router-create-top hg accept]) (exact (s9-router-rows w sc sc _ h)))
(a/theorem s9-t-router-sealed [w :- World, y :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-router-sealed w y v))) true))
  (intro h)
  (cases hx (Nat.beq y (:next-id w)))
  (simp only [t-router-sealed hx refuse]) (exact h)
  (simp only [t-router-sealed hx accept])
  (exact (s9-end-link _ _ true v (Eq.trans (s9-terminal-link _) (Eq.trans (s9-router-ins _ _) (Eq.trans (s9-bump w) h))))))
(a/theorem s9-sub-enqueue [w :- World, r :- RouterRow, d :- Nat, e :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (sub-enqueue w r d e))) true))
  (intro h)
  (cases hf (source-find w (:ctl r))) (case' [some c]) (case' [none])
  (simp only [sub-enqueue hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream c) (link-pending w (:tail c))))
  (simp only [sub-enqueue hf hg refuse]) (exact h)
  (simp only [sub-enqueue hf hg accept append-raw s9-router-upd])
  (exact (s9-realize-link _ _ e false _ (Eq.trans (s9-bump _) (Eq.trans (s9-source-ins _ _) (Eq.trans (s9-source-upd _ _ _)
           (Eq.trans (s9-reply-rows w) h)))))))
(a/theorem s9-sub-sealed [w :- World, v :- Nat, a :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (sub-sealed w v a)) true))
  (intro h) (simp only [sub-sealed s9-alias-count])
  (exact (s9-settle-reply _ _ a (Eq.trans (s9-reply-rows _) (s9-end-link _ _ true v (Eq.trans (s9-terminal-link w) h))))))
(a/theorem s9-router-sub-raw [w :- World, y :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (router-sub-raw w y d dec v a))) true))
  (intro h)
  (cases hf (router-find w y)) (case' [some rx]) (case' [none])
  (simp only [router-sub-raw hf refuse]) (exact h)
  (cases h2 (Nat.beq dec 2))
  (case [true]
    (cases hd (Nat.beq d (+ (:next-id w) 1)))
    (case [false] (simp only [router-sub-raw hf h2 hd refuse]) (exact h))
    (case [true] (simp only [router-sub-raw hf h2 hd accept]) (exact (s9-sub-sealed w v a h))))
  (case [false]
    (cases hd (Nat.beq d (:next-id w)))
    (case [false] (simp only [router-sub-raw hf h2 hd refuse]) (exact h))
    (case [true]
      (cases h0 (Nat.beq dec 0))
      (case [true]
        (cases hs (Nat.beq (:state rx) rs-running))
        (case [false] (simp only [router-sub-raw hf h2 hd h0 hs refuse]) (exact h))
        (case [true] (simp only [router-sub-raw hf h2 hd h0 hs]) (exact (s9-sub-enqueue w rx d v h))))
      (case [false]
        (cases h1 (Nat.beq dec 1))
        (case [false] (simp only [router-sub-raw hf h2 hd h0 h1 refuse]) (exact h))
        (case [true]
          (cases hs (Nat.beq (:state rx) rs-running))
          (case [true] (simp only [router-sub-raw hf h2 hd h0 h1 hs refuse]) (exact h))
          (case [false] (simp only [router-sub-raw hf h2 hd h0 h1 hs accept s9-alias-count])
            (exact (s9-settle-reply _ d v (Eq.trans (s9-reply-rows w) h)))))))))
(a/theorem s9-tick-if [o :- Outcome, rid :- Nat]
  (=> (= (inv-i9 (:world o)) true) (= (inv-i9 (:world (tick-if o rid))) true))
  (intro h)
  (cases ha (:accepted o))
  (simp only [tick-if ha]) (exact h)
  (simp only [tick-if ha accept]) (exact (s9-run-upd _ rid run-tick keeps9-run-tick h)))
(a/theorem s9-t-router-sub [w :- World, st :- Nat, y :- Nat, d :- Nat, dec :- Nat, v :- Nat, a :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-router-sub w st y d dec v a))) true))
  (intro h)
  (cases h0 (Nat.beq st 0))
  (case [true] (simp only [t-router-sub h0]) (exact (s9-router-sub-raw w y d dec v a h)))
  (case [false]
    (cases ht (tok-run w st)) (case' [some r]) (case' [none])
    (simp only [t-router-sub h0 ht refuse]) (exact h)
    (simp only [t-router-sub h0 ht]) (exact (s9-tick-if _ (:id r) (s9-router-sub-raw w y d dec v a h)))))
(a/theorem s9-t-router-serve [w :- World, y :- Nat, d :- Nat, s :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-router-serve w y d s v))) true))
  (intro h)
  (cases hf (router-find w y)) (case' [some rx]) (case' [none])
  (simp only [t-router-serve hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.and (Nat.beq d (pending-head rx)) (Nat.blt 0 d))))
  (simp only [t-router-serve hf hg refuse]) (exact h)
  (cases hs (Nat.beq s (:next-id w)))
  (case [true] (simp only [t-router-serve hf hg hs accept])
    (exact (s9-settle-reply _ d v (Eq.trans (s9-router-stream-rows _) (Eq.trans (s9-router-upd w _ _) h)))))
  (case [false]
    (cases hm (reach-mem s (:streams rx)))
    (case [false] (simp only [t-router-serve hf hg hs hm refuse]) (exact h))
    (case [true] (simp only [t-router-serve hf hg hs hm accept s9-router-upd]) (exact (s9-settle-reply w d v h)))))
(a/theorem s9-t-router-stage [w :- World, y :- Nat, tag :- Nat, v :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-router-stage w y tag v))) true))
  (intro h)
  (cases hf (router-find w y)) (case' [some rx]) (case' [none])
  (simp only [t-router-stage hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.or (Nat.beq tag rs-ended) (Nat.beq tag rs-failed))))
  (simp only [t-router-stage hf hg refuse]) (exact h)
  (simp only [t-router-stage hf hg accept s9-router-upd]) (exact h))
(a/theorem s9-t-router-ev [w :- World, y :- Nat, as :- (List Nat)]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t-router-ev w y as))) true))
  (intro h) (cases hr (:released w))
  (simp only [t-router-ev hr accept s9-set-ev]) (exact h)
  (simp only [t-router-ev hr refuse]) (exact h))

(a/theorem s9-gate [w :- World, b :- Bool, o :- Outcome]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world o)) true) (= (inv-i9 (:world (require-root-open w b o))) true))
  (intros h ho)
  (cases hg (root-open-if b w))
  (simp only [require-root-open hg refuse]) (exact h)
  (simp only [require-root-open hg]) (exact ho))

(a/theorem i9-transition [w :- World, it :- Item]
  (=> (= (well-formed w) true) (= (inv-i9 w) true) (= (inv-i9 (:world (transition w it))) true))
  (intros hs h)
  (cases it)
  (all_goals (simp only [transition]))
  (rename_i st kind v fresh) (cases hc (create-in-scope-refused w st))
  (simp only [hc]) (exact (s9-gate w _ _ h (s9-t1-create-source w st kind v fresh h)))
  (simp only [hc refuse]) (exact h)
  (rename_i sc kind v fresh) (cases hc (world-released w))
  (simp only [hc]) (exact (s9-gate w _ _ h (s9-t1-create-source-top w sc kind v fresh h)))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t2-write w _ _ h))
  (rename_i st s k fresh) (cases hc (in-cleanup w st))
  (simp only [hc]) (exact (s9-t7-track w _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (rename_i d cb fresh) (cases hc (world-released w))
  (simp only [hc]) (exact (s9-t8-observe w _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t8-unobserve w _ h))
  (exact (s9-t9-fire w _ _ _ h))
  (exact (s9-t15 w _ h))
  (rename_i st kind k fresh) (cases hc (arm-refused w st))
  (simp only [hc]) (exact (s9-t17-arm w _ _ _ _ hs h))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t-resource-fire w _ _ _ h))
  (exact (s9-t-handle-drop w _ h))
  (rename_i x) (cases hc (world-released w))
  (simp only [hc]) (exact (s9-t20-pin w _ h))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t20-unpin w _ h))
  (rename_i st c i b) (cases hc (create-refused w st))
  (simp only [hc]) (exact (s9-t3-create w _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (cases hc (world-released w))
  (simp only [hc]) (exact (s9-t3-create-top w _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (rename_i st b fresh ins loc) (cases hc (create-in-scope-refused w st))
  (simp only [hc]) (cases hl (spawn-local-refused w st loc))
  (simp only [hl]) (exact (s9-t4-spawn w _ _ _ _ _ h))
  (simp only [hl refuse]) (exact h)
  (simp only [hc refuse]) (exact h)
  (cases hc (world-released w))
  (simp only [hc]) (exact (s9-t4-spawn-top w _ _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t5-start w _ _ h))
  (rename_i st ds m k fresh mine) (cases hc (await-refused w st ds m))
  (simp only [hc]) (exact (s9-t6-await w _ _ _ _ _ _ hs h))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t11-dispatch w _ _ h))
  (rename_i st tag v chg) (cases hc (complete-refused w st tag))
  (simp only [hc]) (exact (s9-t12-complete w _ _ _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t-schedule w _ h))
  (rename_i d fresh) (cases hc (host-await-refused w d))
  (simp only [hc]) (exact (s9-t22-host-await w _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t22-host-unawait w _ h))
  (cases hc (world-released w))
  (simp only [hc]) (exact (s9-t-handle-new-own w _ h))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t-deliver w _ _ h))
  (exact (s9-t-post w _ _ h))
  (rename_i st x k fresh) (cases hc (take-refused w st x))
  (simp only [hc]) (exact (s9-t-take w _ _ _ _ hs h))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t-release w _ h))
  (exact (s9-t-finalize w _ h))
  (exact (s9-t14-host-cancel w _ h))
  (exact (s9-t21-release-world w h))
  (exact (s9-t-open-scope w _ _ h))
  (exact (s9-t-close-scope w _ h))
  (rename_i k s) (cases hc (detach-local-refused w k s))
  (simp only [hc]) (exact (s9-t-detach w _ _ h))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t-finally-enter w _ h))
  (exact (s9-t-finally-exit w _ h))
  (exact (s9-t-slice-exit w _ h))
  (rename_i st l) (cases hc (create-refused w st))
  (simp only [hc]) (exact (s9-gate w _ _ h (s9-t-create-link w st l h)))
  (simp only [hc refuse]) (exact h)
  (rename_i sc l) (cases hc (world-released w))
  (simp only [hc]) (exact (s9-gate w _ _ h (s9-t-create-link-top w sc l h)))
  (simp only [hc refuse]) (exact h)
  (cases hc (world-released w))
  (simp only [hc]) (exact (s9-t-link-demand w _ _ h))
  (simp only [hc refuse]) (exact h)
  (rename_i l tag v n) (cases hc (world-released w))
  (simp only [hc]) (exact (s9-gate w _ _ h (s9-t-link-realize w l tag v n h)))
  (simp only [hc refuse]) (exact h)
  (rename_i x v t) (cases hc (world-released w))
  (simp only [hc]) (exact (s9-gate w _ _ h (s9-t-append w x v t h)))
  (simp only [hc refuse]) (exact h)
  (exact (s9-t-close w _ _ _ h))
  (exact (s9-t-finally-leave w _ h))
  (rename_i s m) (exact (i9-ra w _ (ra-t-own w s m) h))
  (rename_i s c) (exact (i9-ra w _ (ra-t-owned-done w s c) h))
  (rename_i ids) (exact (i9-ra w _ (ra-t-drain w ids) h))
  (rename_i v) (exact (s9-t28-retire-local w v h))
  (rename_i st y) (exact (s9-t-reject w st y h))
  (rename_i c) (exact (s9-t27-rerun w c h))
  (rename_i z) (exact (s9-t-inherit w z h))
  (rename_i st y) (cases hc (create-in-scope-refused w st))
  (simp only [hc]) (exact (s9-gate w _ _ h (s9-t-router-create w st y h)))
  (simp only [hc refuse]) (exact h)
  (rename_i sc y) (cases hc (world-released w))
  (simp only [hc]) (exact (s9-gate w _ _ h (s9-t-router-create-top w sc y h)))
  (simp only [hc refuse]) (exact h)
  (rename_i sc y v) (cases hc (world-released w))
  (simp only [hc]) (exact (s9-gate w _ _ h (s9-t-router-sealed w y v h)))
  (simp only [hc refuse]) (exact h)
  (rename_i st y d dec v a) (cases hc (world-released w))
  (simp only [hc]) (exact (s9-gate w _ _ h (s9-t-router-sub w st y d dec v a h)))
  (simp only [hc refuse]) (exact h)
  (rename_i y d s v) (cases hc (world-released w))
  (simp only [hc]) (exact (s9-gate w _ _ h (s9-t-router-serve w y d s v h)))
  (simp only [hc refuse]) (exact h)
  (rename_i y tag v) (exact (s9-t-router-stage w y tag v h))
  (rename_i y as) (exact (s9-t-router-ev w y as h)))

(a/theorem i9-raw [w :- World, it :- Item]
  (=> (= (well-formed w) true) (= (inv-i9 w) true) (= (inv-i9 (:world (raw w it))) true))
  (intros hs h)
  (have h00 := (i9-transition w it hs h))
  (have h0 (= (inv-i9 (:world (host-guarded-transition w it))) true))
  (cases hsh (host-item-refused w it))
  (simp only [host-guarded-transition hsh]) (exact h00)
  (simp only [host-guarded-transition hsh refuse]) (exact h)
  (cases ha (:accepted (host-guarded-transition w it)))
  (simp only [raw then-cancel-losers ha]) (exact h0)
  (simp only [raw then-cancel-losers ha accept cancel-losers]) (exact (s9-run-cascade _ _ h0)))

;; I9 for the step (given well-formed, for the unique run ids at T6/take)
(a/theorem step-i9 [w :- World, it :- Item]
  (=> (= (well-formed w) true) (= (inv-i9 w) true) (= (inv-i9 (:world (world-step w it))) true))
  (intros hs h)
  (have h0 := (i9-raw w it hs h))
  (cases ha (:accepted (raw w it)))
  (simp only [world-step then-rule-r ha]) (exact h0)
  (simp only [world-step then-rule-r ha accept]) (exact (s9-rule-r _ h0)))

(a/theorem i9-empty [] (= (inv-i9 empty-world) true) (rfl))

;; ===========================================================================
;; Part E. I5, wait half: no wait edge without its activation (a host wait has creditor 0).
;; It is part of I2 (`edges-ref-ok` in well-formed), so it holds after every step.
;; ===========================================================================

(a/theorem wait-cred-of-edge-ok [w :- World, e :- EdgeRow]
  (=> (= (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w) e) true) (= (wait-cred-ok w e) true))
  (intro h)
  (simp only [edge-ok Bool.and_eq_true] at h)
  (have hc := (And.left h))
  (cases hk (Nat.beq (:kind e) ek-wait))
  (simp only [wait-cred-ok hk Bool.not_false Bool.true_or])
  (cases h0 (Nat.beq (:creditor e) 0))
  (have hd (= (Nat.beq (:kind e) ek-dep) false))
  (have he (= (:kind e) ek-wait)) (exact (Nat.eq_of_beq_eq_true hk))
  (rw [he])
  (have hh (= (host-cred e) false))
  (simp only [host-cred hk h0 Bool.and_false Bool.or_false])
  (have he (= (:kind e) ek-wait)) (exact (Nat.eq_of_beq_eq_true hk))
  (rw [he])
  (simp only [cred-ok hd hh] at hc)
  (simp only [wait-cred-ok hk h0 act-has Bool.not_true Bool.false_or hc])
  (simp only [wait-cred-ok hk h0 Bool.not_true Bool.false_or Bool.true_or]))

(a/theorem i5-wait-of-well-formed [w :- World]
  (=> (= (well-formed w) true) (= (tbl-all (wait-cred-ok w) (:edges w)) true))
  (intro hs)
  (have hp := (well-formed-parts w hs))
  (have he := (And.left (And.right hp)))
  (simp only [edges-ref-ok edges-ref-ok-in] at he)
  (exact (tbl-all-mono EdgeRow _ _ (wait-cred-of-edge-ok w) (:edges w) he)))

(a/theorem step-i5-wait [w :- World, it :- Item]
  (=> (= (well-formed w) true) (= (rule-r-safe (:world (raw w it))) true)
      (= (tbl-all (wait-cred-ok (:world (world-step w it))) (:edges (:world (world-step w it)))) true))
  (intros hs hr)
  (exact (i5-wait-of-well-formed _ (step-well-formed w it hs hr))))

(a/theorem lexical-boundary-preserves-i9 [w :- World, rid :- Nat, b :- LexicalBoundary, held :- Bool, index :- Nat]
  (=> (= (inv-i9 w) true)
      (= (inv-i9 (run-upd w rid (run-boundary b held index))) true))
  (apply s9-run-upd)
  (intro r) (exact (And.intro (rfl) (rfl))))

(a/theorem t23-preserves-i9 [w :- World, stamp :- Nat, body :- FinalizerBody]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t23-enter w stamp body))) true))
  (intro h)
  (cases hr (tok-run w stamp))
  (case [none] (simp only [t23-enter hr refuse]) (exact h))
  (case [some r]
    (cases hg (Bool.not (registered-head (:finalizers r) (:region body))))
    (case [true] (simp only [t23-enter hr hg refuse]) (exact h))
    (case [false] (simp only [t23-enter hr hg accept])
      (exact (lexical-boundary-preserves-i9 w (:id r) _ true (:effect-index r) h)))))

(a/theorem dispatch-cleanup-preserves-i9 [w :- World, r :- RunRow, d :- CleanupDispatch]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (dispatch-cleanup w r d))) true))
  (intro h)
  (cases hg (Bool.or (slice-held w) (Bool.not (opt-some (:resume d)))))
  (case [true] (simp only [dispatch-cleanup hg refuse]) (exact h))
  (case [false] (simp only [dispatch-cleanup hg accept])
    (exact (lexical-boundary-preserves-i9 w (:id r) _ true (:effect-index r) h))))

(a/theorem t25-preserves-i9 [w :- World, world :- Nat, t :- CleanupToken, failed :- Bool]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t25-complete w world t failed))) true))
  (intro h)
  (cases hr (run-find w (:run t)))
  (case [none] (simp only [t25-complete hr refuse]) (exact h))
  (case [some r]
    (cases hf (:finalizers r))
    (case [nil] (simp only [t25-complete hr hf refuse]) (exact h))
    (case [cons f fs] (simp only [t25-complete hr hf])
      (exact (dispatch-cleanup-preserves-i9 w r _ h)))))

(a/theorem t24-preserves-i9 [w :- World, stamp :- Nat, world :- Nat, owned :- Bool, q :- CleanupWait]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t24-await w stamp world owned q))) true))
  (intro h)
  (cases hr (tok-run w stamp))
  (case [none] (simp only [t24-await hr refuse]) (exact h))
  (case [some r]
    (cases hf (:finalizers r))
    (case [nil] (simp only [t24-await hr hf refuse]) (exact h))
    (case [cons f fs]
      (cases hb (:boundary f))
      (case [inactive] (simp only [t24-await hr hf hb refuse]) (exact h))
      (case [waiting b old] (simp only [t24-await hr hf hb refuse]) (exact h))
      (case [executing b]
        (cases hg (wait-admissible owned world r b q))
        (case [false] (simp only [t24-await hr hf hb hg refuse]) (exact h))
        (case [true] (simp only [t24-await hr hf hb hg accept])
          (exact (lexical-boundary-preserves-i9 w (:id r) _ false _ h)))))))

(a/theorem t26-preserves-i9 [w :- World, stamp :- Nat, region :- Nat]
  (=> (= (inv-i9 w) true) (= (inv-i9 (:world (t26-exit w stamp region))) true))
  (intro h)
  (cases hr (tok-run w stamp))
  (case [none] (simp only [t26-exit hr refuse]) (exact h))
  (case [some r]
    (cases hf (:finalizers r))
    (case [nil] (simp only [t26-exit hr hf refuse]) (exact h))
    (case [cons f fs]
      (cases hb (:boundary f))
      (case [inactive] (simp only [t26-exit hr hf hb refuse]) (exact h))
      (case [waiting b old] (simp only [t26-exit hr hf hb refuse]) (exact h))
      (case [executing b]
        (cases hg (Nat.beq region (:region b)))
        (case [false] (simp only [t26-exit hr hf hb hg refuse]) (exact h))
        (case [true] (simp only [t26-exit hr hf hb hg accept])
          (exact (s9-run-upd w (:id r) run-fin-pop keeps9-run-fin-pop h)))))))

(a/theorem lexical-i9-after-rule-r [o :- Outcome]
  (=> (= (inv-i9 (:world o)) true) (= (inv-i9 (:world (then-rule-r o))) true))
  (intro h)
  (cases ha (:accepted o))
  (case [false] (simp only [then-rule-r ha]) (exact h))
  (case [true] (simp only [then-rule-r ha accept]) (exact (s9-rule-r _ h))))
