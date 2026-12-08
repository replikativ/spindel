(ns ^:ansatz/lean spindel.proof.inv.i1-owners
  "Literal I1, owner clauses for tasks, computations and sources, through `world-step`, kernel-checked
  (Init only). §6 I1: a task's or computation's owner is 0 (detached) or an existing scope or
  computation; a source's owner exists, or it is detached (owner 0) and closed.

  The existence half is Rule R's: its loop runs rounds until no row has a missing owner
  (`no-orphans`), so the step's world has none once the loop stops for that reason, not for its fuel.
  Termination (`rule-r-no-orphans`): the owner count (`own-count`, rows with a non-zero owner)
  never grows through normalization (bundle NZ, every well-formed lemma of `normalize` restated by
  the generic step tree) or the filter, and drops at each round whose input has an orphan (`detach-lt`:
  detach sets the first orphan's owner to 0; the owner view `ow` of sources, tasks and computation
  keys is kept by the fires inside detach-source); the fuel 1 + #ids exceeds the count.
  The closed half: bundle `i1-detached-closed` (a source with owner 0 is closed, and every run's scope is not 0, so
  a source created in a run gets a non-zero owner: its computation or its current scope).

  Theorems:
    rule-r-no-orphans          well-formed w, rule-r-safe w -> no-orphans (rule-r w)
    step-i1-detached-closed                   i1-detached-closed w, rule-r-safe raw -> i1-detached-closed (world-step w it)
    chain-to-i1-detached-closed = chain-to-i5-dep-final && i1-detached-closed && lit-i1-own  step-chain-to-i1-detached-closed, chain-to-i1-detached-closed-empty
    step-lit-i1-owners-total   chain-to-i1-detached-closed w -> lit-i1-own (world-step w it)
  I1's resource owners and run entities/scopes: spindel.inv.i1-runs (chain-to-i1-runs)."
  (:require [ansatz.core :as a]
            [spindel.inv.i1-owners :refer :all]
            [spindel.proof.pres.frames :as frames]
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
            [spindel.inv.rank-step :refer :all]
            [spindel.proof.inv.rank-step :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.proof.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.proof.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.proof.inv :refer :all]
            [spindel.proof.pres.tree :as tree]
            [spindel.proof.pres.part :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.proof.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.proof.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.proof.inv.base :refer :all]
            [spindel.inv.i10 :refer :all]
            [spindel.proof.inv.i10 :refer :all]
            [spindel.inv.i11 :refer :all]
            [spindel.proof.inv.i11 :refer :all]
            [spindel.inv.i1-scopes :refer :all]
            [spindel.proof.inv.i1-scopes :refer :all]
            [spindel.inv.i5 :refer :all]
            [spindel.proof.inv.i5 :refer :all]))

(a/theorem owner-count-at-most-well-formed [n :- Nat, w :- World] (=> (= (owner-count-at-most n w) true) (= (well-formed w) true))
  (intro h) (simp only [owner-count-at-most Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem owner-count-at-most-rest-of [n :- Nat, w :- World] (=> (= (owner-count-at-most n w) true) (= (owner-count-at-most-rest n w) true))
  (intro h) (simp only [owner-count-at-most Bool.and_eq_true] at h) (simp only [owner-count-at-most-rest]) (exact (And.right h)))
(a/theorem owner-count-at-most-intro [n :- Nat, w :- World] (=> (= (well-formed w) true) (= (owner-count-at-most-rest n w) true) (= (owner-count-at-most n w) true))
  (intros h1 h2) (simp only [owner-count-at-most-rest] at h2) (simp only [owner-count-at-most h1 h2 Bool.and_self]))
(a/theorem owner-count-at-most-parts [n :- Nat, w :- World]
  (=> (= (owner-count-at-most n w) true) (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (owner-count-at-most-well-formed n w h))))

(a/theorem tbl-count-upd-le [A :- Type, idf :- (=> A Nat), x :- Nat, f :- (=> A A), p :- (=> A Bool),
                             hf :- (forall [r :- A] (=> (= (p (f r)) true) (= (p r) true))), xs :- (List A)]
  (<= (tbl-count p (tbl-upd idf x f xs)) (tbl-count p xs))
  (induction xs)
  (case [nil] (simp only [tbl-upd tbl-count]) (exact (Nat.le_refl 0)))
  (case [cons h t ih]
    (cases hx (Nat.beq (idf h) x))
    (case [false] (simp only [tbl-upd hx tbl-count-cons]) (omega))
    (case [true]
      (simp only [tbl-upd hx tbl-count-cons])
      (cases hp (p (f h)))
      (case [false] (have z (= (b2n false) 0)) (rfl) (simp only [hp z]) (omega))
      (case [true] (have q := (hf h hp)) (simp only [hp q]) (omega)))))
(a/theorem tbl-count-keep-le [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), p :- (=> A Bool), xs :- (List A)]
  (<= (tbl-count p (tbl-keep K idf xs)) (tbl-count p xs))
  (induction xs)
  (case [nil] (simp only [tbl-keep tbl-count]) (exact (Nat.le_refl 0)))
  (case [cons h t ih]
    (cases hk (K (idf h)))
    (case [false] (simp only [tbl-keep hk tbl-count-cons]) (omega))
    (case [true] (simp only [tbl-keep hk tbl-count-cons]) (omega))))

;; the rest from a count bound: edits that do not raise the count
(a/theorem owner-count-at-most-rest-le [n :- Nat, w :- World, w2 :- World]
  (=> (<= (own-count w2) (own-count w)) (= (owner-count-at-most-rest n w) true) (= (owner-count-at-most-rest n w2) true))
  (intros hl h) (simp only [owner-count-at-most-rest Nat.ble_eq] at h) (simp only [owner-count-at-most-rest Nat.ble_eq]) (omega))

(a/theorem oc-source-upd [w :- World, x :- Nat, f :- (=> SourceRow SourceRow),
                          hk :- (forall [s :- SourceRow] (=> (= (nzs (f s)) true) (= (nzs s) true)))]
  (<= (own-count (source-upd w x f)) (own-count w))
  (simp only [own-count source-upd set-sources])
  (have l := (tbl-count-upd-le SourceRow source-id x f nzs hk (:sources w)))
  (omega))
(a/theorem oc-task-upd [w :- World, x :- Nat, f :- (=> TaskRow TaskRow),
                        hk :- (forall [s :- TaskRow] (=> (= (nzt (f s)) true) (= (nzt s) true)))]
  (<= (own-count (task-upd w x f)) (own-count w))
  (simp only [own-count task-upd set-tasks])
  (have l := (tbl-count-upd-le TaskRow task-id x f nzt hk (:tasks w)))
  (omega))
(a/theorem oc-comp-upd [w :- World, x :- Nat, f :- (=> CompRow CompRow),
                        hk :- (forall [s :- CompRow] (=> (= (nzc (f s)) true) (= (nzc s) true)))]
  (<= (own-count (comp-upd w x f)) (own-count w))
  (simp only [own-count comp-upd set-comps])
  (have l := (tbl-count-upd-le CompRow comp-id x f nzc hk (:comps w)))
  (omega))
(a/theorem oc-comp-del [w :- World, x :- Nat] (<= (own-count (comp-del w x)) (own-count w))
  (simp only [own-count comp-del set-comps])
  (have l := (tbl-count-del-le CompRow comp-id x nzc (:comps w)))
  (omega))
(a/theorem oc-filter [w :- World, K :- (=> Nat Bool)] (<= (own-count (filter-world K w)) (own-count w))
  (simp only [own-count filter-world])
  (have l1 := (tbl-count-keep-le SourceRow K source-id nzs (:sources w)))
  (have l2 := (tbl-count-keep-le TaskRow K task-id nzt (:tasks w)))
  (have l3 := (tbl-count-keep-le CompRow K comp-id nzc (:comps w)))
  (omega))

(a/theorem owner-count-at-most-source-upd [nzn :- Nat, w :- World, x :- Nat, f :- (=> SourceRow SourceRow),
                           hid :- (forall [s :- SourceRow] (= (source-id (f s)) (source-id s))),
                           hk :- (forall [s :- SourceRow] (= (nzs (f s)) (nzs s)))]
  (=> (= (owner-count-at-most nzn w) true) (= (owner-count-at-most nzn (source-upd w x f)) true))
  (intro h)
  (exact (owner-count-at-most-intro nzn _ (well-formed-source-upd w x f hid (owner-count-at-most-well-formed nzn w h))
           (owner-count-at-most-rest-le nzn w _ (oc-source-upd w x f (fn [s :- SourceRow, q :- (= (nzs (f s)) true)] (Eq.trans (Eq.symm (hk s)) q))) (owner-count-at-most-rest-of nzn w h)))))
(a/theorem owner-count-at-most-task-upd [nzn :- Nat, w :- World, x :- Nat, f :- (=> TaskRow TaskRow),
                         hid :- (forall [s :- TaskRow] (= (task-id (f s)) (task-id s))),
                         hk :- (forall [s :- TaskRow] (= (nzt (f s)) (nzt s)))]
  (=> (= (owner-count-at-most nzn w) true) (= (owner-count-at-most nzn (task-upd w x f)) true))
  (intro h)
  (exact (owner-count-at-most-intro nzn _ (well-formed-task-upd w x f hid (owner-count-at-most-well-formed nzn w h))
           (owner-count-at-most-rest-le nzn w _ (oc-task-upd w x f (fn [s :- TaskRow, q :- (= (nzt (f s)) true)] (Eq.trans (Eq.symm (hk s)) q))) (owner-count-at-most-rest-of nzn w h)))))
(a/theorem owner-count-at-most-comp-upd [nzn :- Nat, w :- World, x :- Nat, f :- (=> CompRow CompRow),
                         hid :- (forall [c :- CompRow] (= (comp-id (f c)) (comp-id c))),
                         hp :- (forall [c :- CompRow] (= (:pending (f c)) (:pending c))),
                         hk :- (forall [s :- CompRow] (= (nzc (f s)) (nzc s)))]
  (=> (= (owner-count-at-most nzn w) true) (= (owner-count-at-most nzn (comp-upd w x f)) true))
  (intro h)
  (exact (owner-count-at-most-intro nzn _ (well-formed-comp-upd w x f hid hp (owner-count-at-most-well-formed nzn w h))
           (owner-count-at-most-rest-le nzn w _ (oc-comp-upd w x f (fn [s :- CompRow, q :- (= (nzc (f s)) true)] (Eq.trans (Eq.symm (hk s)) q))) (owner-count-at-most-rest-of nzn w h)))))

(a/theorem nzs-detach [s :- SourceRow] (=> (= (nzs (source-detach-row s)) true) (= (nzs s) true))
  (intro h) (simp [nzs source-detach-row] at h))
(a/theorem nzt-detach [s :- TaskRow] (=> (= (nzt (task-detach-row s)) true) (= (nzt s) true))
  (intro h) (simp [nzt task-detach-row] at h))
(a/theorem nzc-detach [s :- CompRow] (=> (= (nzc (comp-detach-row s)) true) (= (nzc s) true))
  (intro h) (simp [nzc comp-detach-row] at h))
(a/theorem owner-count-at-most-source-detach [nzn :- Nat, w :- World, x :- Nat]
  (=> (= (owner-count-at-most nzn w) true) (= (owner-count-at-most nzn (source-upd w x source-detach-row)) true))
  (intro h)
  (exact (owner-count-at-most-intro nzn _ (well-formed-source-upd w x source-detach-row source-detach-row-id (owner-count-at-most-well-formed nzn w h))
           (owner-count-at-most-rest-le nzn w _ (oc-source-upd w x source-detach-row nzs-detach) (owner-count-at-most-rest-of nzn w h)))))
(a/theorem owner-count-at-most-task-detach [nzn :- Nat, w :- World, x :- Nat]
  (=> (= (owner-count-at-most nzn w) true) (= (owner-count-at-most nzn (task-upd w x task-detach-row)) true))
  (intro h)
  (exact (owner-count-at-most-intro nzn _ (well-formed-task-upd w x task-detach-row task-detach-row-id (owner-count-at-most-well-formed nzn w h))
           (owner-count-at-most-rest-le nzn w _ (oc-task-upd w x task-detach-row nzt-detach) (owner-count-at-most-rest-of nzn w h)))))
(a/theorem owner-count-at-most-comp-detach [nzn :- Nat, w :- World, x :- Nat]
  (=> (= (owner-count-at-most nzn w) true) (= (owner-count-at-most nzn (comp-upd w x comp-detach-row)) true))
  (intro h)
  (exact (owner-count-at-most-intro nzn _ (well-formed-comp-upd w x comp-detach-row comp-detach-row-id comp-detach-row-pending (owner-count-at-most-well-formed nzn w h))
           (owner-count-at-most-rest-le nzn w _ (oc-comp-upd w x comp-detach-row nzc-detach) (owner-count-at-most-rest-of nzn w h)))))

(def NZ (mk-bundle 'owner-count-at-most '[nzn :- Nat] "owner-count-at-most-"
          {'well-formed-source-upd ['(fn [s :- SourceRow] (Eq.refl (nzs s))) 4]
           'well-formed-task-upd ['(fn [t :- TaskRow] (Eq.refl (nzt t))) 4]
           'well-formed-comp-upd ['(fn [c :- CompRow] (Eq.refl (nzc c))) 5]}))
(swap! (:renames NZ) assoc 'well-formed-parts 'owner-count-at-most-parts 'well-formed-source-upd 'owner-count-at-most-source-upd 'well-formed-task-upd 'owner-count-at-most-task-upd
       'well-formed-comp-upd 'owner-count-at-most-comp-upd)
(doseq [o '[well-formed-scope-upd well-formed-pub-upd well-formed-resource-upd well-formed-cleanup-upd well-formed-cleanup-del well-formed-cleanup-ins well-formed-set-pins
            well-formed-resource-del well-formed-scope-del well-formed-act-upd well-formed-run-upd well-formed-run-del well-formed-bump well-formed-edge-upd well-formed-fork-del]]
  (prim! NZ o nil))
(prim! NZ 'well-formed-comp-del-unref '(owner-count-at-most-rest-le nzn w (comp-del w x) (oc-comp-del w x) R))

(a/theorem oc-comps-pend [w :- World, w2 :- World, x :- Nat, f :- (=> CompRow CompRow),
                           hk :- (forall [c :- CompRow] (= (nzc (f c)) (nzc c)))]
  (=> (= (:sources w2) (:sources w)) (= (:tasks w2) (:tasks w)) (= (:comps w2) (tbl-upd comp-id x f (:comps w)))
      (<= (own-count w2) (own-count w)))
  (intros h1 h2 h3)
  (simp only [own-count h1 h2 h3 (tbl-count-upd-same CompRow comp-id x f nzc hk (:comps w))])
  (exact (Nat.le_refl _)))
(a/theorem oc-remove-edge [w :- World, x :- Nat] (<= (own-count (remove-edge w x)) (own-count w))
  (cases hf (edge-find w x))
  (case [none] (simp only [remove-edge hf]) (exact (Nat.le_refl _)))
  (case [some e]
    (cases hm (:marked e))
    (case [false] (simp only [remove-edge hf hm]) (exact (Nat.le_refl _)))
    (case [true] (simp only [remove-edge hf hm])
      (exact (oc-comps-pend w (comp-upd (edge-del w x) (:creditor e) comp-dec-pending) (:creditor e) comp-dec-pending (fn [c :- CompRow] (Eq.refl (nzc c))) (rfl) (rfl) (rfl))))))
(a/theorem oc-mark-edge [w :- World, x :- Nat] (<= (own-count (mark-edge w x)) (own-count w))
  (cases hf (edge-find w x))
  (case [none] (simp only [mark-edge hf]) (exact (Nat.le_refl _)))
  (case [some e]
    (cases hm (:marked e))
    (case [true] (simp only [mark-edge hf hm]) (exact (Nat.le_refl _)))
    (case [false] (simp only [mark-edge hf hm])
      (exact (oc-comps-pend w (comp-upd (edge-upd w x (edge-set-marked true)) (:creditor e) comp-inc-pending) (:creditor e) comp-inc-pending (fn [c :- CompRow] (Eq.refl (nzc c))) (rfl) (rfl) (rfl))))))
(a/theorem oc-unmark-edge [w :- World, x :- Nat] (<= (own-count (unmark-edge w x)) (own-count w))
  (cases hf (edge-find w x))
  (case [none] (simp only [unmark-edge hf]) (exact (Nat.le_refl _)))
  (case [some e]
    (cases hm (:marked e))
    (case [false] (simp only [unmark-edge hf hm]) (exact (Nat.le_refl _)))
    (case [true] (simp only [unmark-edge hf hm])
      (exact (oc-comps-pend w (comp-upd (edge-upd w x (edge-set-marked false)) (:creditor e) comp-dec-pending) (:creditor e) comp-dec-pending (fn [c :- CompRow] (Eq.refl (nzc c))) (rfl) (rfl) (rfl))))))
(a/theorem oc-drop-cred [w :- World, a :- Nat] (<= (own-count (drop-cred-edges w a)) (own-count w))
  (exact (oc-comps-pend w (drop-cred-edges w a) a (comp-set-pending 0) (fn [c :- CompRow] (Eq.refl (nzc c))) (rfl) (rfl) (rfl))))
(a/theorem count-resync [es :- (List EdgeRow), cs :- (List CompRow)] (= (tbl-count nzc (comps-resync es cs)) (tbl-count nzc cs))
  (induction cs)
  (case [nil] (simp only [comps-resync tbl-count]))
  (case [cons h t ih] (simp only [comps-resync tbl-count-cons ih comp-resync comp-set-pending nzc])))
(a/theorem oc-drop-edges [w :- World, p :- (=> EdgeRow Bool)] (<= (own-count (drop-edges w p)) (own-count w))
  (simp only [own-count drop-edges set-comps set-edges count-resync]) (exact (Nat.le_refl _)))
(prim! NZ 'well-formed-remove-edge '(owner-count-at-most-rest-le nzn w (remove-edge w x) (oc-remove-edge w x) R))
(prim! NZ 'well-formed-mark-edge '(owner-count-at-most-rest-le nzn w (mark-edge w x) (oc-mark-edge w x) R))
(prim! NZ 'well-formed-unmark-edge '(owner-count-at-most-rest-le nzn w (unmark-edge w x) (oc-unmark-edge w x) R))
(prim! NZ 'well-formed-drop-cred-edges '(owner-count-at-most-rest-le nzn w (drop-cred-edges w a) (oc-drop-cred w a) R))
(prim! NZ 'well-formed-drop-act '(owner-count-at-most-rest-le nzn w (drop-act w a) (oc-drop-cred w a) R))
(prim! NZ 'well-formed-drop-edges '(owner-count-at-most-rest-le nzn w (drop-edges w p) (oc-drop-edges w p) R))

(a/theorem nzt-cancel-result [t :- TaskRow] (= (nzt (task-cancel-result t)) (nzt t))
  (cases h (Nat.beq (:tag (:result t)) res-none)) (all_goals (simp only [task-cancel-result h nzt])))
(a/theorem owner-count-at-most-task-cancel [nzn :- Nat, w :- World, x :- Nat]
  (=> (= (owner-count-at-most nzn w) true) (= (owner-count-at-most nzn (task-upd w x task-cancel-result)) true))
  (intro h) (exact (owner-count-at-most-task-upd nzn w x task-cancel-result task-cancel-result-id nzt-cancel-result h)))
;; owner-count-at-most on the generic tree: a detached or cancelled row keeps its owner (the four row lemmas above)
(tree/part! NZ
  :sites '{[well-formed-source-upd source-detach-row] (owner-count-at-most-source-detach nzn w x h0)
           [well-formed-task-upd task-detach-row]     (owner-count-at-most-task-detach nzn w x h0)
           [well-formed-comp-upd comp-detach-row]     (owner-count-at-most-comp-detach nzn w x h0)
           [well-formed-task-upd task-cancel-result]  (owner-count-at-most-task-cancel nzn w x h0)})

(tree/restate! NZ '[well-formed-normalize])

(a/theorem bool-absurd [b :- Bool, c :- Bool] (=> (= b false) (= b true) (= c true))
  (intros h1 h2) (rw [h1] at h2) (cases h2))

(a/theorem tbl-count-upd-lt [A :- Type, idf :- (=> A Nat), x :- Nat, f :- (=> A A), p :- (=> A Bool),
                             hf :- (forall [r :- A] (= (p (f r)) false)), xs :- (List A)]
  (=> (= (tbl-any (id-nz idf p (List.cons Nat x (List.nil Nat))) xs) true) (< (tbl-count p (tbl-upd idf x f xs)) (tbl-count p xs)))
  (induction xs)
  (case [nil] (intro h) (simp [tbl-any] at h))
  (case [cons h t ih]
    (intro ha)
    (have le := (tbl-count-upd-le A idf x f p (fn [r :- A, q :- (= (p (f r)) true)] (bool-absurd (p (f r)) (p r) (hf r) q)) t))
    (cases hx (Nat.beq (idf h) x))
    (case [false]
      (simp only [tbl-any id-nz reach-mem hx Bool.false_and Bool.false_or] at ha)
      (have l2 := (ih ha))
      (simp only [tbl-upd hx tbl-count-cons]) (omega))
    (case [true]
      (simp only [tbl-upd hx tbl-count-cons (hf h)])
      (cases hp (p h))
      (case [true] (have z (= (b2n true) 1)) (rfl) (have z0 (= (b2n false) 0)) (rfl) (simp only [z z0]) (omega))
      (case [false]
        (simp only [tbl-any id-nz reach-mem hx hp Bool.and_false Bool.false_or] at ha)
        (have l2 := (ih ha))
        (have z0 (= (b2n false) 0)) (rfl) (simp only [z0]) (omega)))))

;; a witness in L's ids moves to the tail when the head x is not its id
(a/theorem any-cons-split [A :- Type, idf :- (=> A Nat), q :- (=> A Bool), x :- Nat, t :- (List Nat), xs :- (List A)]
  (=> (= (tbl-any (id-nz idf q (List.cons Nat x t)) xs) true)
      (Or (= (tbl-any (id-nz idf q (List.cons Nat x (List.nil Nat))) xs) true) (= (tbl-any (id-nz idf q t) xs) true)))
  (induction xs)
  (case [nil] (intro h) (simp [tbl-any] at h))
  (case [cons hd tl ih]
    (intro h)
    (simp only [tbl-any Bool.or_eq_true] at h)
    (cases h)
    (case [inr b]
      (have r := (ih b))
      (cases r)
      (case [inl r1] (exact (Or.inl (Eq.trans (congrArg (fn [z :- Bool] (Bool.or (id-nz idf q (List.cons Nat x (List.nil Nat)) hd) z)) r1) (Bool.or_true _)))))
      (case [inr r2] (exact (Or.inr (Eq.trans (congrArg (fn [z :- Bool] (Bool.or (id-nz idf q t hd) z)) r2) (Bool.or_true _))))))
    (case [inl a]
      (simp only [id-nz reach-mem Bool.and_eq_true] at a)
      (cases hb (Nat.beq (idf hd) x))
      (case [true] (apply Or.inl) (simp only [tbl-any id-nz reach-mem hb (And.right a) Bool.and_self Bool.true_or]))
      (case [false]
        (simp only [hb] at a)
        (apply Or.inr) (simp only [tbl-any id-nz (And.left a) (And.right a) Bool.and_self Bool.true_or])))))

;; rows with an id other than x are unchanged by an edit at x
(a/theorem any-upd-other [A :- Type, idf :- (=> A Nat), q :- (=> A Bool), x :- Nat, f :- (=> A A), t :- (List Nat), xs :- (List A)]
  (=> (= (tbl-any (id-nz idf q (List.cons Nat x (List.nil Nat))) xs) false) (= (tbl-any (id-nz idf q t) xs) true)
      (= (tbl-any (id-nz idf q t) (tbl-upd idf x f xs)) true))
  (induction xs)
  (case [nil] (intros h1 h2) (simp [tbl-any] at h2))
  (case [cons hd tl ih]
    (intros h1 h2)
    (simp only [tbl-any Bool.or_eq_false_iff] at h1)
    (cases hx (Nat.beq (idf hd) x))
    (case [false]
      (simp only [tbl-upd hx tbl-any])
      (simp only [tbl-any Bool.or_eq_true] at h2)
      (cases h2)
      (case [inl a] (simp only [a Bool.true_or]))
      (case [inr b] (simp only [(ih (And.right h1) b) Bool.or_true])))
    (case [true]
      (simp only [tbl-upd hx tbl-any])
      (have n1 (= (id-nz idf q t hd) false))
      (have a0 := (And.left h1))
      (simp only [id-nz reach-mem hx Bool.true_and] at a0)
      (simp only [id-nz a0 Bool.and_false])
      (simp only [tbl-any n1 Bool.false_or] at h2)
      (simp only [(ih (And.right h1) h2) Bool.or_true]))))

(a/theorem ck1s-upd [x :- Nat, f :- (=> CompRow CompRow), hk :- (forall [c :- CompRow] (= (ck1 (f c)) (ck1 c))), cs :- (List CompRow)]
  (= (ck1s (tbl-upd comp-id x f cs)) (ck1s cs))
  (induction cs)
  (case [nil] (simp only [tbl-upd ck1s]))
  (case [cons h t ih]
    (cases hx (Nat.beq (comp-id h) x))
    (case [false] (simp only [tbl-upd hx ck1s ih]))
    (case [true] (simp only [tbl-upd hx ck1s ih (hk h)]))))
(a/theorem ck1s-resync [es :- (List EdgeRow), cs :- (List CompRow)] (= (ck1s (comps-resync es cs)) (ck1s cs))
  (induction cs)
  (case [nil] (simp only [comps-resync ck1s]))
  (case [cons h t ih] (simp only [comps-resync ck1s ih ck1 comp-resync comp-set-pending nzc])))

(a/theorem ow-comp-upd [w :- World, x :- Nat, f :- (=> CompRow CompRow), hk :- (forall [c :- CompRow] (= (ck1 (f c)) (ck1 c)))]
  (= (ow (comp-upd w x f)) (ow w))
  (simp only [ow comp-upd set-comps (ck1s-upd x f hk (:comps w))]))
(a/theorem ow-remove-edge [w :- World, y :- Nat] (= (ow (remove-edge w y)) (ow w))
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [remove-edge hf])
  (cases hm (:marked e))
  (simp only [remove-edge hf hm])
  (simp only [remove-edge hf hm]) (exact (ow-comp-upd (edge-del w y) (:creditor e) comp-dec-pending (fn [c :- CompRow] (Eq.refl (ck1 c))))))
(a/theorem ow-fill-slot [w :- World, a :- ActRow, y :- Nat, v :- RunResult] (= (ow (fill-slot w a y v)) (ow w))
  (cases hm (act-ready (act-fill y v a)))
  (all_goals (simp only [fill-slot hm resume]))
  (exact (ow-comp-upd (set-edges w (tbl-filter (cred-ne (:id a)) (:edges w))) (:id a) (comp-set-pending 0) (fn [c :- CompRow] (Eq.refl (ck1 c))))))
(a/theorem ow-fire-dep [w :- World, e :- EdgeRow] (= (ow (fire-dep w e)) (ow w))
  (have ei (= (ow (invalidate w e)) (ow w)))
  (simp only [invalidate]) (exact (ow-comp-upd (edge-upd w (:id e) (edge-set-phase ph-fired)) (:creditor e) comp-inc-epoch (fn [c :- CompRow] (Eq.refl (ck1 c)))))
  (cases ha (act-with-member (:id e) (:acts w))) (case' [some a]) (case' [none])
  (simp only [fire-dep ha]) (exact ei)
  (cases hc (Bool.and (run-current-of w (:run a) (:creditor e)) (deb-avail w (:debtor e))))
  (simp only [fire-dep ha hc]) (exact ei)
  (simp only [fire-dep ha hc deliver-dep])
  (have e1 (= (ow (dep-consumed w e)) (ow w)))
  (cases hf (deb-final w (:debtor e)))
  (simp only [dep-consumed hf])
  (simp only [dep-consumed hf]) (exact (ow-remove-edge w (:id e)))
  (exact (Eq.trans (ow-fill-slot _ a _ _) e1)))
(a/theorem ow-fire-wait [res :- RunResult, w :- World, e :- EdgeRow] (= (ow (fire-wait res w e)) (ow w))
  (cases hc (Nat.beq (:creditor e) 0))
  (case [true] (simp only [fire-wait hc]) (exact (ow-remove-edge w (:id e))))
  (case [false]
    (simp only [fire-wait hc])
    (cases ha (act-find w (:creditor e))) (case' [some a]) (case' [none])
    (simp only [fire-wait-act ha])
    (cases hr (run-current w (:run a)))
    (simp only [fire-wait-act ha hr])
    (simp only [fire-wait-act ha hr]) (exact (ow-fill-slot _ a _ _))))
(a/theorem ow-fire-edge [res :- RunResult, w :- World, y :- Nat] (= (ow (fire-edge res w y)) (ow w))
  (cases hf (edge-find w y)) (case' [some e]) (case' [none])
  (simp only [fire-edge hf])
  (cases hp (Nat.beq (:phase e) ph-armed))
  (simp only [fire-edge hf hp])
  (cases hk1 (Nat.beq (:kind e) ek-dep))
  (cases hk2 (Nat.beq (:kind e) ek-wait))
  (cases hk3 (Nat.beq (:kind e) ek-observe))
  (simp only [fire-edge hf hp hk1 hk2 hk3 fire-savepoint-todo])
  (cases ho (observe-new e (deb-version w (:debtor e))))
  (simp only [fire-edge hf hp hk1 hk2 hk3 fire-observe ho])
  (simp only [fire-edge hf hp hk1 hk2 hk3 fire-observe ho])
  (simp only [fire-edge hf hp hk1 hk2]) (exact (ow-fire-wait res w e))
  (simp only [fire-edge hf hp hk1]) (exact (ow-fire-dep w e)))
(a/theorem ow-fold [f :- (=> World Nat World), hf :- (forall [w :- World, x :- Nat] (= (ow (f w x)) (ow w))), xs :- (List Nat)]
  (forall [w :- World] (= (ow (nat-fold f w xs)) (ow w)))
  (induction xs)
  (case [nil] (intro w) (simp only [nat-fold]))
  (case [cons h t ih] (intro w) (simp only [nat-fold]) (exact (Eq.trans (ih (f w h)) (hf w h)))))
(a/theorem ow-finalize-loop [fuel :- (List Nat)]
  (forall [w :- World, ds :- (List Nat)] (= (ow (:world (finalize-loop fuel w ds))) (ow w)))
  (induction fuel)
  (case [nil] (intros w ds) (simp only [finalize-loop]))
  (case [cons h f ih]
    (intros w ds)
    (cases ds)
    (simp only [finalize-loop])
    (rename_i d t)
    (simp only [finalize-loop])
    (have e1 (= (ow (finalize-one w d)) (ow w)))
    (simp only [ow finalize-one drop-edges set-comps set-edges ck1s-resync])
    (exact (Eq.trans (ih (finalize-one w d) _) e1))))
(a/theorem ow-detach-source [w :- World, x :- Nat]
  (= (ow (detach-source w x)) (OW.mk (tbl-upd source-id x source-detach-row (:sources w)) (:tasks w) (ck1s (:comps w))))
  (simp only [detach-source t10-finalize-debtor wake-closed])
  (exact (Eq.trans (ow-finalize-loop _ _ _) (ow-fold (fire-edge _) (ow-fire-edge _) _ (source-upd w x source-detach-row)))))

;; ---- the count through a fold is bounded by the start (the NZ copies)
(a/theorem oc-le-of [f :- (=> World Nat World),
                     hf :- (forall [nzn :- Nat, w :- World, x :- Nat] (=> (= (owner-count-at-most nzn w) true) (= (owner-count-at-most nzn (f w x)) true))),
                     xs :- (List Nat), w :- World]
  (=> (= (well-formed w) true) (<= (own-count (nat-fold f w xs)) (own-count w)))
  (intro hs)
  (have b (= (owner-count-at-most (own-count w) w) true)) (simp only [owner-count-at-most hs Nat.ble_eq Nat.le_refl Bool.and_self]) (simp)
  (have b2 := (owner-count-at-most-nat-fold (own-count w) f (hf (own-count w)) xs w b))
  (simp only [owner-count-at-most Bool.and_eq_true Nat.ble_eq] at b2)
  (exact (And.right b2)))
(a/theorem oc-le-one [f :- (=> World Nat World),
                      hf :- (forall [nzn :- Nat, w :- World, x :- Nat] (=> (= (owner-count-at-most nzn w) true) (= (owner-count-at-most nzn (f w x)) true))),
                      x :- Nat, w :- World]
  (=> (= (well-formed w) true) (<= (own-count (f w x)) (own-count w)))
  (intro hs) (exact (oc-le-of f hf (List.cons Nat x (List.nil Nat)) w hs)))

(a/theorem any-nil-false [A :- Type, idf :- (=> A Nat), q :- (=> A Bool), xs :- (List A)]
  (= (tbl-any (id-nz idf q (List.nil Nat)) xs) false)
  (induction xs)
  (case [nil] (simp only [tbl-any]))
  (case [cons h t ih] (simp only [tbl-any id-nz reach-mem Bool.false_and Bool.false_or ih])))

(a/theorem count-ck1 [cs :- (List CompRow)] (= (tbl-count nzc cs) (tbl-count (fn [k :- CK1] (:nz k)) (ck1s cs)))
  (induction cs) (case [nil] (simp only [tbl-count ck1s])) (case [cons h t ih] (simp only [tbl-count ck1s ih ck1])))
(a/theorem oc-ow [w :- World, w2 :- World] (=> (= (ow w2) (ow w)) (= (own-count w2) (own-count w)))
  (intro e)
  (have e1 (= (:sources w2) (:sources w))) (exact (congrArg (fn [q :- OW] (:srcs q)) e))
  (have e2 (= (:tasks w2) (:tasks w))) (exact (congrArg (fn [q :- OW] (:tsks q)) e))
  (have e3 (= (ck1s (:comps w2)) (ck1s (:comps w)))) (exact (congrArg (fn [q :- OW] (:cks q)) e))
  (simp only [own-count e1 e2 (count-ck1 (:comps w2)) (count-ck1 (:comps w)) e3]))

(a/theorem oc-source-step [W :- World, x :- Nat]
  (=> (= (tbl-any (id-nz source-id nzs (List.cons Nat x (List.nil Nat))) (:sources W)) true)
      (< (own-count (detach-source W x)) (own-count W)))
  (intro h)
  (have e := (oc-ow (source-upd W x source-detach-row) (detach-source W x) (ow-detach-source W x)))
  (rw [e])
  (simp only [own-count source-upd set-sources])
  (have l := (tbl-count-upd-lt SourceRow source-id x source-detach-row nzs (fn [s :- SourceRow] (Eq.refl false)) (:sources W) h))
  (omega))
(a/theorem oc-task-step [W :- World, x :- Nat]
  (=> (= (tbl-any (id-nz task-id nzt (List.cons Nat x (List.nil Nat))) (:tasks W)) true)
      (< (own-count (detach-task W x)) (own-count W)))
  (intro h)
  (simp only [own-count detach-task task-upd set-tasks])
  (have l := (tbl-count-upd-lt TaskRow task-id x task-detach-row nzt (fn [s :- TaskRow] (Eq.refl false)) (:tasks W) h))
  (omega))
(a/theorem oc-comp-step [W :- World, x :- Nat]
  (=> (= (tbl-any (id-nz comp-id nzc (List.cons Nat x (List.nil Nat))) (:comps W)) true)
      (< (own-count (detach-comp W x)) (own-count W)))
  (intro h)
  (simp only [own-count detach-comp comp-upd set-comps])
  (have l := (tbl-count-upd-lt CompRow comp-id x comp-detach-row nzc (fn [s :- CompRow] (Eq.refl false)) (:comps W) h))
  (omega))

(a/theorem oc-fold-lt [A :- Type, f :- (=> World Nat World), tab :- (=> World (List A)), idf :- (=> A Nat), q :- (=> A Bool), g :- (=> A A),
                       hf :- (forall [nzn :- Nat, w :- World, x :- Nat] (=> (= (owner-count-at-most nzn w) true) (= (owner-count-at-most nzn (f w x)) true))),
                       hs :- (forall [w :- World, x :- Nat] (=> (= (well-formed w) true) (= (well-formed (f w x)) true))),
                       ht :- (forall [w :- World, x :- Nat] (= (tab (f w x)) (tbl-upd idf x g (tab w)))),
                       hstep :- (forall [w :- World, x :- Nat] (=> (= (tbl-any (id-nz idf q (List.cons Nat x (List.nil Nat))) (tab w)) true)
                                                                    (< (own-count (f w x)) (own-count w)))),
                       L :- (List Nat)]
  (forall [W :- World] (=> (= (well-formed W) true) (= (tbl-any (id-nz idf q L) (tab W)) true)
                           (< (own-count (nat-fold f W L)) (own-count W))))
  (induction L)
  (case [nil] (intros W h0 h) (rw [any-nil-false] at h) (cases h))
  (case [cons x t ih]
    (intros W h0 h)
    (simp only [nat-fold])
    (have mono := (oc-le-of f hf t (f W x) (hs W x h0)))
    (have one := (oc-le-one f hf x W h0))
    (cases hx (tbl-any (id-nz idf q (List.cons Nat x (List.nil Nat))) (tab W)))
    (case [true] (have l := (hstep W x hx)) (omega))
    (case [false]
      (have sp := (any-cons-split A idf q x t (tab W) h))
      (have ht2 (= (tbl-any (id-nz idf q t) (tab W)) true))
      (cases sp) (case [inl a] (rw [hx] at a) (cases a)) (case [inr b] (exact b))
      (have h2 (= (tbl-any (id-nz idf q t) (tab (f W x))) true))
      (rw [ht]) (exact (any-upd-other A idf q x g t (tab W) hx ht2))
      (have l := (ih (f W x) (hs W x h0) h2))
      (omega))))

(a/theorem tasks-source-fold [L :- (List Nat)]
  (forall [W :- World] (And (= (:tasks (nat-fold detach-source W L)) (:tasks W)) (= (ck1s (:comps (nat-fold detach-source W L))) (ck1s (:comps W)))))
  (induction L)
  (case [nil] (intro W) (exact (And.intro (rfl) (rfl))))
  (case [cons x t ih]
    (intro W) (simp only [nat-fold])
    (have od := (ow-detach-source W x))
    (have a1 (= (:tasks (detach-source W x)) (:tasks W))) (exact (congrArg (fn [q :- OW] (:tsks q)) od))
    (have a2 (= (ck1s (:comps (detach-source W x))) (ck1s (:comps W)))) (exact (congrArg (fn [q :- OW] (:cks q)) od))
    (have r := (ih (detach-source W x)))
    (exact (And.intro (Eq.trans (And.left r) a1) (Eq.trans (And.right r) a2)))))
(a/theorem comps-task-fold [L :- (List Nat)]
  (forall [W :- World] (= (:comps (nat-fold detach-task W L)) (:comps W)))
  (induction L)
  (case [nil] (intro W) (simp only [nat-fold]))
  (case [cons x t ih] (intro W) (simp only [nat-fold]) (exact (Eq.trans (ih (detach-task W x)) (rfl)))))
(a/theorem any-ck1 [L :- (List Nat), cs :- (List CompRow)]
  (= (tbl-any (id-nz comp-id nzc L) cs) (tbl-any (fn [k :- CK1] (Bool.and (reach-mem (:id k) L) (:nz k))) (ck1s cs)))
  (induction cs) (case [nil] (simp only [tbl-any ck1s])) (case [cons h t ih] (simp only [tbl-any ck1s ih id-nz ck1 comp-id])))

(a/theorem any-mono-mem [A :- Type, p :- (=> A Bool), q :- (=> A Bool), xs :- (List A)]
  (=> (forall [r :- A] (=> (List.Mem r xs) (= (p r) true) (= (q r) true))) (= (tbl-any p xs) true) (= (tbl-any q xs) true))
  (induction xs)
  (case [nil] (intros hm h) (simp [tbl-any] at h))
  (case [cons hd t ih]
    (intros hm h)
    (simp only [tbl-any Bool.or_eq_true] at h)
    (cases h)
    (case [inl a] (simp only [tbl-any (hm hd (List.Mem.head t) a) Bool.true_or]))
    (case [inr b]
      (have r := (ih (fn [r :- A, m :- (List.Mem r t), pr :- (= (p r) true)] (hm r (List.Mem.tail hd m) pr)) b))
      (simp only [tbl-any r Bool.or_true]))))

(a/theorem orphan-nz-s [w :- World, r :- SourceRow] (=> (= (source-orphan w r) true) (= (nzs r) true))
  (intro h) (simp only [source-orphan owner-gone Bool.and_eq_true] at h) (simp only [nzs]) (exact (And.left h)))
(a/theorem orphan-nz-t [w :- World, r :- TaskRow] (=> (= (task-orphan w r) true) (= (nzt r) true))
  (intro h) (simp only [task-orphan owner-gone Bool.and_eq_true] at h) (simp only [nzt]) (exact (And.left h)))
(a/theorem orphan-nz-c [w :- World, r :- CompRow] (=> (= (comp-orphan w r) true) (= (nzc r) true))
  (intro h) (simp only [comp-orphan owner-gone Bool.and_eq_true] at h) (simp only [nzc]) (exact (And.left h)))

(a/theorem idnz-of [A :- Type, idf :- (=> A Nat), p :- (=> A Bool), q :- (=> A Bool), hq :- (forall [r :- A] (=> (= (p r) true) (= (q r) true))),
                    xs :- (List A)]
  (=> (= (tbl-any p xs) true) (= (tbl-any (id-nz idf q (tbl-scan idf p xs)) xs) true))
  (intro h)
  (apply (any-mono-mem A p _ xs _ h))
  (intros r m pr)
  (simp only [id-nz (scan-mem A idf p r xs m pr) (hq r pr) Bool.and_self]))

(a/theorem detach-lt [w :- World]
  (=> (= (well-formed w) true) (= (no-orphans w) false) (< (own-count (detach w)) (own-count w)))
  (intros hs hn)
  (have hs1 := (well-formed-nat-fold detach-source well-formed-detach-source (tbl-scan source-id (source-orphan w) (:sources w)) w hs))
  (have hs2 := (well-formed-nat-fold detach-task well-formed-detach-task (tbl-scan task-id (task-orphan w) (:tasks w)) _ hs1))
  (have le1 := (oc-le-of detach-source owner-count-at-most-detach-source (tbl-scan source-id (source-orphan w) (:sources w)) w hs))
  (have le2 := (oc-le-of detach-task owner-count-at-most-detach-task (tbl-scan task-id (task-orphan w) (:tasks w)) _ hs1))
  (have le3 := (oc-le-of detach-comp owner-count-at-most-detach-comp (tbl-scan comp-id (comp-orphan w) (:comps w)) _ hs2))
  (have tf := (tasks-source-fold (tbl-scan source-id (source-orphan w) (:sources w)) w))
  (have cf := (comps-task-fold (tbl-scan task-id (task-orphan w) (:tasks w)) (nat-fold detach-source w (tbl-scan source-id (source-orphan w) (:sources w)))))
  (simp only [detach])
  (cases a1 (tbl-any (source-orphan w) (:sources w)))
  (case [true]
    (have l := (oc-fold-lt SourceRow detach-source (fn [q :- World] (:sources q)) source-id nzs source-detach-row owner-count-at-most-detach-source well-formed-detach-source
                 (fn [q :- World, x :- Nat] (congrArg (fn [o :- OW] (:srcs o)) (ow-detach-source q x)))
                 oc-source-step (tbl-scan source-id (source-orphan w) (:sources w)) w hs
                 (idnz-of SourceRow source-id (source-orphan w) nzs (orphan-nz-s w) (:sources w) a1)))
    (omega))
  (case [false]
    (cases a2 (tbl-any (task-orphan w) (:tasks w)))
    (case [true]
      (have wt (= (tbl-any (id-nz task-id nzt (tbl-scan task-id (task-orphan w) (:tasks w)))
                           (:tasks (nat-fold detach-source w (tbl-scan source-id (source-orphan w) (:sources w))))) true))
      (rw [(And.left tf)]) (exact (idnz-of TaskRow task-id (task-orphan w) nzt (orphan-nz-t w) (:tasks w) a2))
      (have l := (oc-fold-lt TaskRow detach-task (fn [q :- World] (:tasks q)) task-id nzt task-detach-row owner-count-at-most-detach-task well-formed-detach-task
                   (fn [q :- World, x :- Nat] (Eq.refl (tbl-upd task-id x task-detach-row (:tasks q))))
                   oc-task-step (tbl-scan task-id (task-orphan w) (:tasks w)) _ hs1 wt))
      (omega))
    (case [false]
      (have a3 (= (tbl-any (comp-orphan w) (:comps w)) true))
      (simp only [no-orphans a1 a2 Bool.not_false Bool.true_and] at hn) (exact (bnot-false _ hn))
      (have w0 := (idnz-of CompRow comp-id (comp-orphan w) nzc (orphan-nz-c w) (:comps w) a3))
      (have ck (= (ck1s (:comps (nat-fold detach-task (nat-fold detach-source w (tbl-scan source-id (source-orphan w) (:sources w))) (tbl-scan task-id (task-orphan w) (:tasks w)))))
                  (ck1s (:comps w))))
      (rw [cf]) (exact (And.right tf))
      (have wc (= (tbl-any (id-nz comp-id nzc (tbl-scan comp-id (comp-orphan w) (:comps w)))
                           (:comps (nat-fold detach-task (nat-fold detach-source w (tbl-scan source-id (source-orphan w) (:sources w))) (tbl-scan task-id (task-orphan w) (:tasks w))))) true))
      (rw [any-ck1 ck]) (rw [any-ck1] at w0) (exact w0)
      (have l := (oc-fold-lt CompRow detach-comp (fn [q :- World] (:comps q)) comp-id nzc comp-detach-row owner-count-at-most-detach-comp well-formed-detach-comp
                   (fn [q :- World, x :- Nat] (Eq.refl (tbl-upd comp-id x comp-detach-row (:comps q))))
                   oc-comp-step (tbl-scan comp-id (comp-orphan w) (:comps w)) _ hs2 wc))
      (omega))))

;; ---- Rule R ends with no orphan (the loop terminates within its fuel)
(a/theorem oc-normalize [w :- World] (=> (= (well-formed w) true) (<= (own-count (normalize w)) (own-count w)))
  (intro hs)
  (have b (= (owner-count-at-most (own-count w) w) true)) (simp only [owner-count-at-most hs Nat.ble_eq Nat.le_refl Bool.and_self]) (simp)
  (have b2 := (owner-count-at-most-normalize (own-count w) w b))
  (simp only [owner-count-at-most Bool.and_eq_true Nat.ble_eq] at b2) (exact (And.right b2)))
(a/theorem oc-normalize-lt [w :- World]
  (=> (= (well-formed w) true) (= (no-orphans w) false) (< (own-count (normalize w)) (own-count w)))
  (intros hs hn)
  (have l := (detach-lt w hs hn))
  (have hs1 := (well-formed-detach w hs))
  (have b (= (owner-count-at-most (own-count (detach w)) (detach w)) true)) (simp only [owner-count-at-most hs1 Nat.ble_eq Nat.le_refl Bool.and_self]) (simp)
  (have b2 := (owner-count-at-most-normalize-loop (own-count (detach w)) (normalize-fuel (detach w)) (detach w) b))
  (simp only [owner-count-at-most Bool.and_eq_true Nat.ble_eq] at b2)
  (simp only [normalize])
  (have l2 := (And.right b2))
  (omega))
(a/theorem oc-round-le [w :- World] (=> (= (well-formed w) true) (<= (own-count (rule-r-round w)) (own-count w)))
  (intro hs)
  (have l := (oc-normalize w hs))
  (simp only [rule-r-round rule-r-filter-eq])
  (have l2 := (oc-filter (normalize w) (keep-fn (normalize w))))
  (omega))
(a/theorem oc-round-lt [w :- World] (=> (= (well-formed w) true) (= (no-orphans w) false) (< (own-count (rule-r-round w)) (own-count w)))
  (intros hs hn)
  (have l := (oc-normalize-lt w hs hn))
  (simp only [rule-r-round rule-r-filter-eq])
  (have l2 := (oc-filter (normalize w) (keep-fn (normalize w))))
  (omega))

(a/theorem count-ids-le [A :- Type, idf :- (=> A Nat), p :- (=> A Bool), xs :- (List A)]
  (<= (tbl-count p xs) (nat-len (tbl-ids idf xs)))
  (induction xs)
  (case [nil] (simp only [tbl-count tbl-ids nat-len]) (exact (Nat.le_refl 0)))
  (case [cons h t ih] (simp only [tbl-count-cons tbl-ids nat-len]) (cases hp (p h)) (all_goals (simp only [hp b2n])) (all_goals (omega))))
(a/theorem nat-len-app [xs :- (List Nat), ys :- (List Nat)] (= (nat-len (nat-app xs ys)) (+ (nat-len xs) (nat-len ys)))
  (induction xs)
  (case [nil] (simp only [nat-app nat-len]) (omega))
  (case [cons h t ih] (simp only [nat-app nat-len ih]) (omega)))
(a/theorem oc-ids [w :- World] (<= (own-count w) (nat-len (all-ids w)))
  (simp only [own-count all-ids nat-len-app])
  (have l1 := (count-ids-le SourceRow source-id nzs (:sources w)))
  (have l2 := (count-ids-le TaskRow task-id nzt (:tasks w)))
  (have l3 := (count-ids-le CompRow comp-id nzc (:comps w)))
  (omega))


(a/theorem rule-r-loop-t [x :- Nat, f :- (List Nat), w1 :- World]
  (=> (= (no-orphans w1) true) (= (rule-r-loop (List.cons Nat x f) w1) w1))
  (intro h) (simp only [rule-r-loop h]))
(a/theorem rule-r-loop-f [x :- Nat, f :- (List Nat), w1 :- World]
  (=> (= (no-orphans w1) false) (= (rule-r-loop (List.cons Nat x f) w1) (rule-r-loop f (rule-r-round w1))))
  (intro h) (simp only [rule-r-loop h]))
(a/theorem rounds-safe-loop-f [x :- Nat, f :- (List Nat), w0 :- World]
  (=> (= (rounds-safe-loop (List.cons Nat x f) w0) true) (= (no-orphans (rule-r-round w0)) false)
      (And (= (filter-safe (normalize w0)) true) (= (rounds-safe-loop f (rule-r-round w0)) true)))
  (intros h hn) (simp only [rounds-safe-loop hn Bool.and_eq_true] at h) (exact h))
(a/theorem rounds-safe-loop-head [x :- Nat, f :- (List Nat), w0 :- World]
  (=> (= (rounds-safe-loop (List.cons Nat x f) w0) true) (= (filter-safe (normalize w0)) true))
  (intro h) (simp only [rounds-safe-loop Bool.and_eq_true] at h) (exact (And.left h)))


(a/theorem rule-r-loop-no-orphans [f :- (List Nat)]
  (forall [x :- Nat, w1 :- World]
    (=> (= (well-formed w1) true) (< (own-count w1) (+ (nat-len f) 1))
        (=> (= (no-orphans w1) false) (= (rounds-safe-loop f w1) true))
        (= (no-orphans (rule-r-loop (List.cons Nat x f) w1)) true)))
  (induction f)
  (case [nil]
    (intros x w1 hs hl hr)
    (cases ho (no-orphans w1))
    (case [true] (rw [(rule-r-loop-t x (List.nil Nat) w1 ho)]) (exact ho))
    (case [false]
      (have hr1 := (hr ho))
      (have hs2 := (well-formed-rule-r-round w1 hs hr1))
      (have l := (oc-round-lt w1 hs ho))
      (have l0 (< (own-count w1) 1)) (exact hl)
      (omega)))
  (case [cons y g ih]
    (intros x w1 hs hl hr)
    (cases ho (no-orphans w1))
    (case [true] (rw [(rule-r-loop-t x (List.cons Nat y g) w1 ho)]) (exact ho))
    (case [false]
      (rw [(rule-r-loop-f x (List.cons Nat y g) w1 ho)])
      (have hr1 := (hr ho))
      (have hs2 := (well-formed-rule-r-round w1 hs (rounds-safe-loop-head y g w1 hr1)))
      (have l := (oc-round-lt w1 hs ho))
      (have l0 (< (own-count w1) (+ (+ (nat-len g) 1) 1))) (exact hl)
      (have l2 (< (own-count (rule-r-round w1)) (+ (nat-len g) 1))) (omega)
      (exact (ih y (rule-r-round w1) hs2 l2
               (fn [h2 :- (= (no-orphans (rule-r-round w1)) false)] (And.right (rounds-safe-loop-f y g w1 hr1 h2))))))))

(a/theorem rule-r-eq5 [w :- World] (= (rule-r w) (rule-r-loop (List.cons Nat 0 (all-ids w)) (rule-r-round w))) (rfl))
(a/theorem rule-r-no-orphans [w :- World] (=> (= (well-formed w) true) (= (rule-r-safe w) true) (= (no-orphans (rule-r w)) true))
  (intros hs hr)
  (have hr2 (= (rounds-safe-loop (List.cons Nat 0 (all-ids w)) w) true)) (exact hr)
  (have hs1 := (well-formed-rule-r-round w hs (rounds-safe-loop-head 0 (all-ids w) w hr2)))
  (have l1 := (oc-round-le w hs))
  (have l2 := (oc-ids w))
  (have l3 (< (own-count (rule-r-round w)) (+ (nat-len (all-ids w)) 1))) (omega)
  (rw [rule-r-eq5])
  (exact (rule-r-loop-no-orphans (all-ids w) 0 (rule-r-round w) hs1 l3
           (fn [h2 :- (= (no-orphans (rule-r-round w)) false)] (And.right (rounds-safe-loop-f 0 (all-ids w) w hr2 h2))))))

;; ===========================================================================
;; Part C. Sources with owner 0 are closed (bundle i1-detached-closed) and the owner clauses
;; ===========================================================================

;; ===========================================================================
;; A source with owner 0 is closed (it was detached); run scopes are not 0
;; ===========================================================================

(a/theorem id-pos [w :- World, y :- Nat] (=> (= (well-formed w) true) (= (nat-mem y (all-ids w)) true) (= (Nat.beq y 0) false))
  (intros h m)
  (have r := (all-nat-mem (id-in-range (:next-id w)) y (all-ids w) (ids-below-of w h) m))
  (simp only [id-in-range Bool.and_eq_true Nat.blt_eq] at r)
  (cases hb (Nat.beq y 0)) (case [false] (rfl)) (case [true] (have e (= y 0)) (exact (Nat.eq_of_beq_eq_true hb)) (have l := (And.left r)) (omega)))
(a/theorem scope-pos [w :- World, y :- Nat] (=> (= (well-formed w) true) (= (scope-has w y) true) (= (Nat.beq y 0) false))
  (intros h hh)
  (have hm (= (nat-mem y (tbl-ids scope-id (:scopes w))) true)) (rw [nat-mem-ids]) (exact hh)
  (exact (id-pos w y h (mem-app-l _ _ _ hm))))
(a/theorem comp-pos [w :- World, y :- Nat] (=> (= (well-formed w) true) (= (comp-has w y) true) (= (Nat.beq y 0) false))
  (intros h hh)
  (have hm (= (nat-mem y (tbl-ids comp-id (:comps w))) true)) (rw [nat-mem-ids]) (exact hh)
  (exact (id-pos w y h (mem-app-r _ _ _ (mem-app-l _ _ _ hm)))))
(a/theorem i1-detached-closed-well-formed [w :- World] (=> (= (i1-detached-closed w) true) (= (well-formed w) true))
  (intro h) (simp only [i1-detached-closed Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem i1-detached-closed-rest-of [w :- World] (=> (= (i1-detached-closed w) true) (= (i1-detached-closed-rest w) true))
  (intro h) (simp only [i1-detached-closed Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem i1-detached-closed-intro [w :- World] (=> (= (well-formed w) true) (= (i1-detached-closed-rest w) true) (= (i1-detached-closed w) true))
  (intros h1 h2) (simp only [i1-detached-closed h1 h2 Bool.and_self]))
(a/theorem i1-detached-closed-parts [w :- World]
  (=> (= (i1-detached-closed w) true) (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (i1-detached-closed-well-formed w h))))

(a/theorem i1-detached-closed-mk [w :- World, w2 :- World]
  (=> (= (well-formed w2) true) (= (tbl-all (src0-ok w2) (:sources w2)) true) (= (tbl-all rscope-nz (:runs w2)) true) (= (routers-ok w2) true)
      (= (i1-detached-closed w2) true))
  (intros h1 h2 h3 h4) (simp only [i1-detached-closed i1-detached-closed-rest h1 h2 h3 h4 Bool.and_self]))
(a/theorem i1-detached-closed-source [w :- World] (=> (= (i1-detached-closed w) true) (= (tbl-all (src0-ok w) (:sources w)) true))
  (intro h) (have r := (i1-detached-closed-rest-of w h)) (simp only [i1-detached-closed-rest Bool.and_eq_true] at r) (exact (And.left r)))
(a/theorem i1-detached-closed-runs [w :- World] (=> (= (i1-detached-closed w) true) (= (tbl-all rscope-nz (:runs w)) true))
  (intro h) (have r := (i1-detached-closed-rest-of w h)) (simp only [i1-detached-closed-rest Bool.and_eq_true] at r) (exact (And.left (And.right r))))
(a/theorem i1-detached-closed-routers [w :- World] (=> (= (i1-detached-closed w) true) (= (routers-ok w) true))
  (intro h) (have r := (i1-detached-closed-rest-of w h)) (simp only [i1-detached-closed-rest Bool.and_eq_true] at r) (exact (And.right (And.right r))))

;; ---- a source row's clause, with the holder slot z: src0-ok w s is (nzo s (router-holds w (:id s))), and the
;; close obligation's src-shut S s is (nzo s (not (reach-mem (:id s) S))); a row edit keeping the owner and open
;; flag keeps it for every z
(a/defn nzo [s :- SourceRow, z :- Bool] Bool (Bool.or (nzs s) (Bool.or (Bool.not (:open s)) z)))
(a/theorem src0-of-nzo [w :- World, s :- SourceRow, t :- SourceRow, e :- (= (source-id t) (source-id s))]
  (=> (= (nzo t (router-holds w (:id s))) true) (= (src0-ok w t) true))
  (intro h) (have e2 (= (:id t) (:id s))) (exact e) (simp only [src0-ok]) (rw [e2]) (exact h))
(a/theorem nzo-close [s :- SourceRow, z :- Bool] (=> (= (nzo s z) true) (= (nzo (source-close-row s) z) true))
  (intro h) (simp only [nzo source-close-row Bool.not_false Bool.true_or Bool.or_true]))
(a/theorem nzo-detach [s :- SourceRow, z :- Bool] (=> (= (nzo s z) true) (= (nzo (source-detach-row s) z) true))
  (intro h) (simp only [nzo source-detach-row Bool.not_false Bool.true_or Bool.or_true]))
(a/theorem nzo-consume [s :- SourceRow, z :- Bool] (=> (= (nzo s z) true) (= (nzo (source-consume s) z) true))
  (intro h) (cases ha (source-available s)) (simp only [source-consume ha]) (exact h)
  (cases hm (Nat.beq (:kind s) sk-mailbox)) (all_goals (simp only [nzo nzs source-consume ha hm] at h)) (all_goals (simp only [nzo nzs source-consume ha hm])) (all_goals (exact h)))

(a/theorem i1-detached-closed-source-upd [w :- World, x :- Nat, f :- (=> SourceRow SourceRow),
                           hid :- (forall [s :- SourceRow] (= (source-id (f s)) (source-id s))),
                           hk :- (forall [s :- SourceRow, z :- Bool] (=> (= (nzo s z) true) (= (nzo (f s) z) true)))]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (source-upd w x f)) true))
  (intro h)
  (exact (i1-detached-closed-mk w _ (well-formed-source-upd w x f hid (i1-detached-closed-well-formed w h))
           (tbl-all-upd SourceRow source-id x f (src0-ok w) (src0-ok w)
             (fn [s :- SourceRow, h1 :- (= (src0-ok w s) true), hx :- (= (Nat.beq (source-id s) x) true)]
               (src0-of-nzo w s (f s) (hid s) (hk s (router-holds w (:id s)) h1)))
             (fn [s :- SourceRow, h1 :- (= (src0-ok w s) true), hx :- (= (Nat.beq (source-id s) x) false)] h1) (:sources w) (i1-detached-closed-source w h))
           (i1-detached-closed-runs w h) (i1-detached-closed-routers w h))))

(a/theorem i1-detached-closed-run-upd [w :- World, x :- Nat, f :- (=> RunRow RunRow),
                        hid :- (forall [r :- RunRow] (= (run-id (f r)) (run-id r))),
                        hk :- (forall [r :- RunRow] (= (:scope (f r)) (:scope r)))]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (run-upd w x f)) true))
  (intro h)
  (exact (i1-detached-closed-mk w _ (well-formed-run-upd w x f hid (i1-detached-closed-well-formed w h)) (i1-detached-closed-source w h)
           (tbl-all-upd RunRow run-id x f rscope-nz rscope-nz
             (fn [r :- RunRow, h1 :- (= (rscope-nz r) true), hx :- (= (Nat.beq (run-id r) x) true)]
               (Eq.trans (congrArg (fn [z :- Nat] (Bool.not (Nat.beq z 0))) (hk r)) h1))
             (fn [r :- RunRow, h1 :- (= (rscope-nz r) true), hx :- (= (Nat.beq (run-id r) x) false)] h1) (:runs w) (i1-detached-closed-runs w h))
           (i1-detached-closed-routers w h))))

(a/theorem i1-detached-closed-source-close [w :- World, x :- Nat] (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (source-upd w x source-close-row)) true))
  (intro h) (exact (i1-detached-closed-source-upd w x source-close-row source-close-row-id nzo-close h)))
(a/theorem i1-detached-closed-source-detach [w :- World, x :- Nat] (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (source-upd w x source-detach-row)) true))
  (intro h) (exact (i1-detached-closed-source-upd w x source-detach-row source-detach-row-id nzo-detach h)))

;; ---- the router ids: below the allocator, distinct; a grown allocator keeps them
(a/theorem router-below-mono [n :- Nat, m :- Nat, y :- RouterRow] (=> (<= n m) (= (router-below n y) true) (= (router-below m y) true))
  (intros le h) (simp only [router-below Nat.blt_eq] at h) (simp only [router-below Nat.blt_eq]) (omega))
(a/theorem routers-ok-grow [w :- World, w2 :- World]
  (=> (= (:routers w2) (:routers w)) (<= (:next-id w) (:next-id w2)) (= (routers-ok w) true) (= (routers-ok w2) true))
  (intros e le h)
  (simp only [routers-ok Bool.and_eq_true] at h)
  (simp only [routers-ok e (And.right h) Bool.and_true])
  (exact (tbl-all-mono RouterRow (router-below (:next-id w)) (router-below (:next-id w2))
           (fn [y :- RouterRow, q :- (= (router-below (:next-id w) y) true)] (router-below-mono _ _ y le q)) (:routers w) (And.left h))))
(a/theorem holds-same [w :- World, w2 :- World, z :- Nat]
  (=> (= (:routers w2) (:routers w)) (= (router-holds w z) true) (= (router-holds w2 z) true))
  (intros e h) (simp only [router-holds e]) (simp only [router-holds] at h) (exact h))
(a/theorem src0-holds [w :- World, w2 :- World, s :- SourceRow, hh :- (forall [z :- Nat] (=> (= (router-holds w z) true) (= (router-holds w2 z) true)))]
  (=> (= (src0-ok w s) true) (= (src0-ok w2 s) true))
  (intro h) (simp only [src0-ok Bool.or_eq_true] at h) (simp only [src0-ok Bool.or_eq_true])
  (cases h) (case [inl a] (exact (Or.inl a)))
  (case [inr b] (cases b) (case [inl a] (exact (Or.inr (Or.inl a)))) (case [inr c] (exact (Or.inr (Or.inr (hh _ c)))))))
(a/theorem i1-detached-closed-rest-grow [w :- World, w2 :- World]
  (=> (= (:sources w2) (:sources w)) (= (:runs w2) (:runs w)) (= (:routers w2) (:routers w)) (<= (:next-id w) (:next-id w2))
      (= (i1-detached-closed-rest w) true) (= (i1-detached-closed-rest w2) true))
  (intros e1 e2 e3 le h)
  (simp only [i1-detached-closed-rest Bool.and_eq_true] at h)
  (have r3 := (routers-ok-grow w w2 e3 le (And.right (And.right h))))
  (have s1 (= (tbl-all (src0-ok w2) (:sources w)) true))
  (exact (tbl-all-mono SourceRow (src0-ok w) (src0-ok w2)
           (fn [s :- SourceRow, q :- (= (src0-ok w s) true)] (src0-holds w w2 s (fn [z :- Nat, c :- (= (router-holds w z) true)] (holds-same w w2 z e3 c)) q))
           (:sources w) (And.left h)))
  (simp only [i1-detached-closed-rest e1 e2 s1 r3 (And.left (And.right h)) Bool.and_self]))

(a/theorem i1-detached-closed-add-run-scope [w :- World, of :- Nat, epoch :- Nat, parent :- Nat, ei :- Nat]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (add-run-scope w of epoch parent ei)) true))
  (intro h)
  (have r1 (= (tbl-all rscope-nz (:runs (add-run-scope w of epoch parent ei))) true))
  (simp only [add-run-scope bump set-next-id scope-ins set-scopes run-ins set-runs tbl-ins tbl-all (i1-detached-closed-runs w h) Bool.and_true])
  (simp only [rscope-nz new-run-row])
  (have z (= (Nat.beq (+ (:next-id w) 1) 0) false)) (cases q (Nat.beq (+ (:next-id w) 1) 0)) (case [false] (rfl)) (case [true] (have e := (Nat.eq_of_beq_eq_true q)) (omega))
  (simp only [z Bool.not_false])
  (have le (<= (:next-id w) (:next-id (add-run-scope w of epoch parent ei))))
  (simp only [add-run-scope bump set-next-id scope-ins set-scopes run-ins set-runs]) (omega)
  (have r2 := (routers-ok-grow w (add-run-scope w of epoch parent ei) (rfl) le (i1-detached-closed-routers w h)))
  (exact (i1-detached-closed-mk w _ (well-formed-add-run-scope w of epoch parent ei (i1-detached-closed-well-formed w h)) (i1-detached-closed-source w h) r1 r2)))

(a/theorem i1-detached-closed-source-ins [w :- World, r :- SourceRow]
  (=> (= (source-id r) (:next-id w)) (= (src0-ok w r) true) (= (i1-detached-closed w) true) (= (i1-detached-closed (bump (source-ins w r))) true))
  (intros hi hz h)
  (exact (i1-detached-closed-mk w _ (well-formed-source-ins-fresh w r hi (i1-detached-closed-well-formed w h))
           (Eq.trans (congrArg (fn [b :- Bool] (Bool.and b (tbl-all (src0-ok w) (:sources w)))) hz) (Eq.trans (Bool.true_and _) (i1-detached-closed-source w h)))
           (i1-detached-closed-runs w h)
           (routers-ok-grow w (bump (source-ins w r)) (rfl) (Nat.le_succ (:next-id w)) (i1-detached-closed-routers w h)))))

;; a new source's owner is a computation or a run scope (both exist, hence not 0)
(a/theorem src0-new [w :- World, id :- Nat, o :- Nat, k :- Nat, v :- Nat] (=> (= (Nat.beq o 0) false) (= (src0-ok w (new-source id o k v)) true))
  (intro h) (simp only [src0-ok nzs new-source h Bool.not_false Bool.true_or]))

(a/theorem nat-max-ge [xs :- (List Nat)] (forall [m :- Nat, m0 :- Nat] (=> (<= m0 m) (<= m0 (nat-max m xs))))
  (induction xs)
  (case [nil] (intros m m0 h) (simp only [nat-max]) (exact h))
  (case [cons h t ih]
    (intros m m0 hm) (simp only [nat-max])
    (cases hb (Nat.blt m h))
    (case [false] (simp only [hb]) (exact (ih m m0 hm)))
    (case [true] (simp only [hb]) (simp only [Nat.blt_eq] at hb) (have l (<= m0 h)) (omega) (exact (ih h m0 l)))))
(a/theorem nat-max-nz [xs :- (List Nat), m :- Nat] (=> (= (Nat.beq m 0) false) (= (Nat.beq (nat-max m xs) 0) false))
  (intro h)
  (have p (<= 1 m)) (have z := (Nat.ne_of_beq_eq_false h)) (omega)
  (have l := (nat-max-ge xs m 1 p))
  (cases q (Nat.beq (nat-max m xs) 0)) (case [false] (rfl)) (case [true] (have e := (Nat.eq_of_beq_eq_true q)) (omega)))
(a/theorem cur-scope-nz [w :- World, r :- RunRow] (=> (= (rscope-nz r) true) (= (Nat.beq (cur-scope w r) 0) false))
  (intro h)
  (simp only [rscope-nz] at h)
  (simp only [cur-scope])
  (exact (nat-max-nz _ (:scope r) (bnot-true _ h))))

;; ---- router table edits: a row edit that keeps the id and what a row holds; an insertion with a fresh id
(a/theorem ids-upd-same [A :- Type, idf :- (=> A Nat), x :- Nat, f :- (=> A A), hid :- (forall [r :- A] (= (idf (f r)) (idf r))), xs :- (List A)]
  (= (tbl-ids idf (tbl-upd idf x f xs)) (tbl-ids idf xs))
  (induction xs)
  (case [nil] (simp only [tbl-upd tbl-ids]))
  (case [cons hd t ih] (cases hx (Nat.beq (idf hd) x)) (all_goals (simp only [tbl-upd hx tbl-ids ih (hid hd)]))))
(a/theorem routers-ok-upd [w :- World, x :- Nat, f :- (=> RouterRow RouterRow), hid :- (forall [y :- RouterRow] (= (router-id (f y)) (router-id y)))]
  (=> (= (routers-ok w) true) (= (routers-ok (router-upd w x f)) true))
  (intro h)
  (simp only [routers-ok Bool.and_eq_true] at h)
  (have b (= (tbl-all (router-below (:next-id w)) (tbl-upd router-id x f (:routers w))) true))
  (exact (tbl-all-upd RouterRow router-id x f (router-below (:next-id w)) (router-below (:next-id w))
           (fn [y :- RouterRow, q :- (= (router-below (:next-id w) y) true), hx :- (= (Nat.beq (router-id y) x) true)]
             (Eq.trans (congrArg (fn [z :- Nat] (Nat.blt z (:next-id w))) (hid y)) q))
           (fn [y :- RouterRow, q :- (= (router-below (:next-id w) y) true), hx :- (= (Nat.beq (router-id y) x) false)] q) (:routers w) (And.left h)))
  (simp only [routers-ok router-upd set-routers (ids-upd-same RouterRow router-id x f hid (:routers w)) (And.right h) b Bool.and_self]))
(a/theorem routers-ok-ins [w :- World, r :- RouterRow]
  (=> (= (router-below (:next-id w) r) true) (= (nat-mem (router-id r) (tbl-ids router-id (:routers w))) false) (= (routers-ok w) true)
      (= (routers-ok (router-ins w r)) true))
  (intros hb hm h)
  (simp only [routers-ok Bool.and_eq_true] at h)
  (simp only [routers-ok router-ins set-routers tbl-ins tbl-all tbl-ids nat-nodup hb hm (And.left h) (And.right h) Bool.not_false Bool.and_self]))
(a/theorem holds-upd [w :- World, x :- Nat, f :- (=> RouterRow RouterRow), z :- Nat,
                      hk :- (forall [y :- RouterRow] (=> (= (router-holds-row z y) true) (= (router-holds-row z (f y)) true)))]
  (=> (= (router-holds w z) true) (= (router-holds (router-upd w x f) z) true))
  (intro h) (exact (any-upd-mono RouterRow router-id x f (router-holds-row z) hk (:routers w) h)))
(a/theorem holds-ins [w :- World, r :- RouterRow, z :- Nat] (=> (= (router-holds w z) true) (= (router-holds (router-ins w r) z) true))
  (intro h) (simp only [router-holds] at h) (simp only [router-holds router-ins set-routers tbl-ins tbl-any h Bool.or_true]))

(a/theorem i1-detached-closed-router-upd [w :- World, x :- Nat, f :- (=> RouterRow RouterRow),
     hk :- (forall [y :- RouterRow] (And (= (router-id (f y)) (router-id y))
                                         (forall [z :- Nat] (=> (= (router-holds-row z y) true) (= (router-holds-row z (f y)) true)))))]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (router-upd w x f)) true))
  (intro h)
  (exact (i1-detached-closed-mk w _ (well-formed-router-upd w x f (i1-detached-closed-well-formed w h))
           (tbl-all-mono SourceRow (src0-ok w) (src0-ok (router-upd w x f))
             (fn [s :- SourceRow, q :- (= (src0-ok w s) true)]
               (src0-holds w _ s (fn [z :- Nat, c :- (= (router-holds w z) true)] (holds-upd w x f z (fn [y :- RouterRow] (And.right (hk y) z)) c)) q))
             (:sources w) (i1-detached-closed-source w h))
           (i1-detached-closed-runs w h)
           (routers-ok-upd w x f (fn [y :- RouterRow] (And.left (hk y))) (i1-detached-closed-routers w h)))))
(a/theorem i1-detached-closed-router-ins [w :- World, r :- RouterRow]
  (=> (= (router-below (:next-id w) r) true) (= (nat-mem (router-id r) (tbl-ids router-id (:routers w))) false)
      (= (i1-detached-closed w) true) (= (i1-detached-closed (router-ins w r)) true))
  (intros hb hm h)
  (exact (i1-detached-closed-mk w _ (well-formed-router-ins w r (i1-detached-closed-well-formed w h))
           (tbl-all-mono SourceRow (src0-ok w) (src0-ok (router-ins w r))
             (fn [s :- SourceRow, q :- (= (src0-ok w s) true)] (src0-holds w _ s (fn [z :- Nat, c :- (= (router-holds w z) true)] (holds-ins w r z c)) q))
             (:sources w) (i1-detached-closed-source w h))
           (i1-detached-closed-runs w h) (routers-ok-ins w r hb hm (i1-detached-closed-routers w h)))))
(a/theorem below-not-mem [n :- Nat, rs :- (List RouterRow)]
  (=> (= (tbl-all (router-below n) rs) true) (= (nat-mem n (tbl-ids router-id rs)) false))
  (induction rs)
  (case [nil] (intro h) (simp only [tbl-ids nat-mem]))
  (case [cons hd t ih]
    (intro h) (simp only [tbl-all Bool.and_eq_true] at h)
    (have b := (And.left h)) (simp only [router-below Nat.blt_eq] at b)
    (have ne (= (Nat.beq (router-id hd) n) false)) (apply beq-false-of-ne) (simp only [router-id]) (omega)
    (simp only [tbl-ids nat-mem ne]) (exact (ih (And.right h)))))

;; ---- the close obligation's tracking (bundle OB, over the sources and the routers): the sources in S are
;; closed or owned, and a running router with x's id holds only x's streams
(a/defn src-shut [S :- (List Nat), s :- SourceRow] Bool (nzo s (Bool.not (reach-mem (:id s) S))))
(a/defn held-ids [x :- RouterRow] (List Nat) (List.cons Nat (:ctl x) (:streams x)))
(a/defn held-by [x :- RouterRow, y :- RouterRow] Bool
  (Bool.and (reach-mem (:ctl y) (held-ids x)) (tbl-all (fn [z :- Nat] (reach-mem z (held-ids x))) (:streams y))))
(a/defn same-held [x :- RouterRow, y :- RouterRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id y) (:id x))) (Bool.or (Bool.not (Nat.beq (:state y) rs-running)) (held-by x y))))
(a/defn oblig-shut-rest [ohs :- (List Nat), ohx :- RouterRow, w :- World] Bool
  (Bool.and (tbl-all (src-shut ohs) (:sources w)) (tbl-all (same-held ohx) (:routers w))))
(a/defn oblig-shut [ohs :- (List Nat), ohx :- RouterRow, w :- World] Bool (Bool.and (well-formed w) (oblig-shut-rest ohs ohx w)))

(a/theorem oblig-shut-well-formed [ohs :- (List Nat), ohx :- RouterRow, w :- World] (=> (= (oblig-shut ohs ohx w) true) (= (well-formed w) true))
  (intro h) (simp only [oblig-shut Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem oblig-shut-rest-of [ohs :- (List Nat), ohx :- RouterRow, w :- World] (=> (= (oblig-shut ohs ohx w) true) (= (oblig-shut-rest ohs ohx w) true))
  (intro h) (simp only [oblig-shut Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem oblig-shut-intro [ohs :- (List Nat), ohx :- RouterRow, w :- World]
  (=> (= (well-formed w) true) (= (oblig-shut-rest ohs ohx w) true) (= (oblig-shut ohs ohx w) true))
  (intros h1 h2) (simp only [oblig-shut h1 h2 Bool.and_self]))
(a/theorem oblig-shut-parts [ohs :- (List Nat), ohx :- RouterRow, w :- World]
  (=> (= (oblig-shut ohs ohx w) true) (And (= (pending-exact w) true) (And (= (edges-ref-ok w) true) (= (ids-ok w) true))))
  (intro h) (exact (well-formed-parts w (oblig-shut-well-formed ohs ohx w h))))
(a/theorem oblig-shut-mk [ohs :- (List Nat), ohx :- RouterRow, w2 :- World]
  (=> (= (well-formed w2) true) (= (tbl-all (src-shut ohs) (:sources w2)) true) (= (tbl-all (same-held ohx) (:routers w2)) true) (= (oblig-shut ohs ohx w2) true))
  (intros h1 h2 h3) (simp only [oblig-shut oblig-shut-rest h1 h2 h3 Bool.and_self]))
(a/theorem oblig-shut-source [ohs :- (List Nat), ohx :- RouterRow, w :- World] (=> (= (oblig-shut ohs ohx w) true) (= (tbl-all (src-shut ohs) (:sources w)) true))
  (intro h) (have r := (oblig-shut-rest-of ohs ohx w h)) (simp only [oblig-shut-rest Bool.and_eq_true] at r) (exact (And.left r)))
(a/theorem oblig-shut-routers [ohs :- (List Nat), ohx :- RouterRow, w :- World] (=> (= (oblig-shut ohs ohx w) true) (= (tbl-all (same-held ohx) (:routers w)) true))
  (intro h) (have r := (oblig-shut-rest-of ohs ohx w h)) (simp only [oblig-shut-rest Bool.and_eq_true] at r) (exact (And.right r)))
(a/theorem src-shut-of-nzo [S :- (List Nat), s :- SourceRow, t :- SourceRow, e :- (= (source-id t) (source-id s))]
  (=> (= (nzo t (Bool.not (reach-mem (:id s) S))) true) (= (src-shut S t) true))
  (intro h) (have e2 (= (:id t) (:id s))) (exact e) (simp only [src-shut]) (rw [e2]) (exact h))
(a/theorem oblig-shut-source-upd [ohs :- (List Nat), ohx :- RouterRow, w :- World, x :- Nat, f :- (=> SourceRow SourceRow),
                           hid :- (forall [s :- SourceRow] (= (source-id (f s)) (source-id s))),
                           hk :- (forall [s :- SourceRow, z :- Bool] (=> (= (nzo s z) true) (= (nzo (f s) z) true)))]
  (=> (= (oblig-shut ohs ohx w) true) (= (oblig-shut ohs ohx (source-upd w x f)) true))
  (intro h)
  (exact (oblig-shut-mk ohs ohx _ (well-formed-source-upd w x f hid (oblig-shut-well-formed ohs ohx w h))
           (tbl-all-upd SourceRow source-id x f (src-shut ohs) (src-shut ohs)
             (fn [s :- SourceRow, h1 :- (= (src-shut ohs s) true), hx :- (= (Nat.beq (source-id s) x) true)]
               (src-shut-of-nzo ohs s (f s) (hid s) (hk s _ h1)))
             (fn [s :- SourceRow, h1 :- (= (src-shut ohs s) true), hx :- (= (Nat.beq (source-id s) x) false)] h1) (:sources w) (oblig-shut-source ohs ohx w h))
           (oblig-shut-routers ohs ohx w h))))
(a/theorem oblig-shut-source-ins [ohs :- (List Nat), ohx :- RouterRow, w :- World, r :- SourceRow]
  (=> (= (source-id r) (:next-id w)) (= (src-shut ohs r) true) (= (oblig-shut ohs ohx w) true) (= (oblig-shut ohs ohx (bump (source-ins w r))) true))
  (intros hi hz h)
  (exact (oblig-shut-mk ohs ohx _ (well-formed-source-ins-fresh w r hi (oblig-shut-well-formed ohs ohx w h))
           (Eq.trans (congrArg (fn [b :- Bool] (Bool.and b (tbl-all (src-shut ohs) (:sources w)))) hz) (Eq.trans (Bool.true_and _) (oblig-shut-source ohs ohx w h)))
           (oblig-shut-routers ohs ohx w h))))
(a/theorem oblig-shut-source-close [ohs :- (List Nat), ohx :- RouterRow, w :- World, x :- Nat]
  (=> (= (oblig-shut ohs ohx w) true) (= (oblig-shut ohs ohx (source-upd w x source-close-row)) true))
  (intro h) (exact (oblig-shut-source-upd ohs ohx w x source-close-row source-close-row-id nzo-close h)))
(a/theorem oblig-shut-source-detach [ohs :- (List Nat), ohx :- RouterRow, w :- World, x :- Nat]
  (=> (= (oblig-shut ohs ohx w) true) (= (oblig-shut ohs ohx (source-upd w x source-detach-row)) true))
  (intro h) (exact (oblig-shut-source-upd ohs ohx w x source-detach-row source-detach-row-id nzo-detach h)))
(a/theorem oblig-shut-source-consume [ohs :- (List Nat), ohx :- RouterRow, w :- World, x :- Nat]
  (=> (= (oblig-shut ohs ohx w) true) (= (oblig-shut ohs ohx (source-upd w x source-consume)) true))
  (intro h) (exact (oblig-shut-source-upd ohs ohx w x source-consume source-consume-id nzo-consume h)))

(def GSO (mk-bundle 'i1-detached-closed [] "i1-detached-closed-"
           {'well-formed-source-upd ['(fn [s :- SourceRow, z :- Bool, q :- (= (nzo s z) true)] q) 4]
            'well-formed-run-upd ['(fn [r :- RunRow] (Eq.refl (:scope r))) 4]
            'well-formed-serve-or ['(fn [s :- SourceRow, z :- Bool, q :- (= (nzo s z) true)] q) 5]
            ;; C0: the other fresh rows (links owned by the root scope) are owned
            'well-formed-source-ins-fresh ['(Eq.refl true) 3]
            ;; §4.3: a router row edit keeps the id and what the row holds (serve and the obligation by hand)
            'well-formed-router-upd ['(fn [y :- RouterRow] (And.intro (Eq.refl (router-id y)) (fn [z :- Nat, q :- (= (router-holds-row z y) true)] q))) 3]}))
(swap! (:renames GSO) assoc 'well-formed-parts 'i1-detached-closed-parts 'well-formed-source-upd 'i1-detached-closed-source-upd 'well-formed-run-upd 'i1-detached-closed-run-upd
       'well-formed-source-ins-fresh 'i1-detached-closed-source-ins
       'well-formed-add-run-scope 'i1-detached-closed-add-run-scope
       'well-formed-router-upd 'i1-detached-closed-router-upd 'well-formed-router-ins 'i1-detached-closed-router-ins)
(a/theorem i1-detached-closed-rest-run-del [w :- World, x :- Nat] (=> (= (i1-detached-closed-rest w) true) (= (i1-detached-closed-rest (run-del w x)) true))
  (intro h) (simp only [i1-detached-closed-rest Bool.and_eq_true] at h)
  (have a1 (= (tbl-all (src0-ok (run-del w x)) (:sources (run-del w x))) true)) (exact (And.left h))
  (have a2 (= (tbl-all rscope-nz (:runs (run-del w x))) true)) (exact (all-sub-del RunRow rscope-nz run-id x (:runs w) (And.left (And.right h))))
  (have a3 (= (routers-ok (run-del w x)) true)) (exact (And.right (And.right h)))
  (simp only [i1-detached-closed-rest a1 a2 a3 Bool.and_self]))
(prim! GSO 'well-formed-run-del '(i1-detached-closed-rest-run-del w x R))
(a/theorem i1-detached-closed-rest-insert-edge-checked [w :- World, e :- EdgeRow]
  (=> (= (i1-detached-closed-rest w) true) (= (i1-detached-closed-rest (insert-edge-checked w e)) true))
  (intro h)
  (cases hk (edge-ok-in w e))
  (simp only [insert-edge-checked hk]) (exact h)
  (simp only [insert-edge-checked hk]) (exact (i1-detached-closed-rest-grow w (insert-edge-fresh w e) (rfl) (rfl) (rfl) (Nat.le_succ (:next-id w)) h)))
;; the allocator grows: the router ids stay below it
(doseq [[o t] '[[well-formed-fork-ins-fresh fork-ins] [well-formed-resource-ins-fresh resource-ins] [well-formed-scope-ins-fresh scope-ins]
                [well-formed-act-ins-fresh act-ins] [well-formed-task-ins-fresh task-ins] [well-formed-comp-ins-fresh comp-ins]]]
  (prim! GSO o (list 'i1-detached-closed-rest-grow 'w (list 'bump (list t 'w 'r)) '(rfl) '(rfl) '(rfl) '(Nat.le_succ (:next-id w)) 'R)))
(prim! GSO 'well-formed-bump '(i1-detached-closed-rest-grow w (bump w) (rfl) (rfl) (rfl) (Nat.le_succ (:next-id w)) R))
(prim! GSO 'well-formed-insert-edge-fresh '(i1-detached-closed-rest-grow w (insert-edge-fresh w e) (rfl) (rfl) (rfl) (Nat.le_succ (:next-id w)) R))
(prim! GSO 'well-formed-insert-edge-checked '(i1-detached-closed-rest-insert-edge-checked w e R))
(defpart GSO :reads '[next-id routers runs sources])
(frames/frame-theorem! 'i1-detached-closed-rest-mark-edge 'i1-detached-closed-rest 'well-formed-mark-edge)
(frames/frame-theorem! 'i1-detached-closed-rest-unmark-edge 'i1-detached-closed-rest 'well-formed-unmark-edge)
(frames/frame-theorem! 'i1-detached-closed-rest-remove-edge 'i1-detached-closed-rest 'well-formed-remove-edge)

(a/theorem i1-detached-closed-source-consume [w :- World, x :- Nat] (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (source-upd w x source-consume)) true))
  (intro h) (exact (i1-detached-closed-source-upd w x source-consume source-consume-id nzo-consume h)))
;; i1-detached-closed on the generic tree: its table. Its own proofs follow: a new source, stream or link is owned
;; (by a scope that exists, or by the run's computation or scope); §4.3 a router's streams are held by its row,
;; whose obligation shuts them before the row drops them.
(tree/part! GSO
  :over '{well-formed-serve-or          i1-detached-closed-serve-or
          well-formed-t1-create-nonstream-top            i1-detached-closed-t1-create-nonstream-top
          well-formed-create-source-in-run i1-detached-closed-create-source-in-run
          well-formed-stream-rows       i1-detached-closed-stream-rows
          well-formed-create-stream-in-run i1-detached-closed-create-stream-in-run
          well-formed-t1-create-source-top       i1-detached-closed-t1-create-source-top
          well-formed-t-create-link-top i1-detached-closed-t-create-link-top
          well-formed-oblig-run         i1-detached-closed-oblig-run
          well-formed-router-rows       i1-detached-closed-router-rows
          well-formed-t-router-sealed   i1-detached-closed-t-router-sealed
          well-formed-t-router-serve    i1-detached-closed-t-router-serve
          well-formed-zero-handles      i1-detached-closed-zero-handles
          well-formed-inherit-zero      i1-detached-closed-inherit-zero
          well-formed-sub-enqueue       i1-detached-closed-sub-enqueue
          well-formed-t-router-stage    i1-detached-closed-t-router-stage
          well-formed-drop-router-handle i1-detached-closed-drop-router-handle}
  ;; ---- sites: a closed, detached or consumed source row keeps its owner
  :sites '{[well-formed-source-upd source-close-row]  (i1-detached-closed-source-close w x h0)
           [well-formed-source-upd source-detach-row] (i1-detached-closed-source-detach w x h0)
           [well-formed-source-upd source-consume]    (i1-detached-closed-source-consume w x h0)}
  ;; ---- facts from the path: the creating run is the world's (the token's run); a stream's owner exists; the
  ;; obligation's router is a row of the world
  :ctx '{well-formed-create-source-in-run [(List.Mem r (:runs w))]
         well-formed-create-stream-in-run [(List.Mem r (:runs w))]
         well-formed-stream-rows       [(= (Nat.beq owner 0) false)]
         well-formed-oblig-run         [(List.Mem x (:routers w))]}
  :pass '{well-formed-t1-create-nonstream   {well-formed-create-source-in-run [(tok-run-mem w st r ht)]}
          well-formed-t1-create-stream {well-formed-create-stream-in-run [(tok-run-mem w st r ht)]}
          well-formed-oblig-worker     {well-formed-oblig-raise [(router-of-worker-mem k (:routers w) x hf)]}
          well-formed-oblig-done       {well-formed-oblig-raise [(router-of-worker-mem k (:routers w) x hf)]}
          well-formed-oblig-local      {well-formed-oblig-raise [(tbl-find-mem RouterRow router-id x rx (:routers w) hf)]}
          well-formed-oblig-running    {well-formed-oblig-run [(router-running-of-mem x (:routers w) rx hf)]}})
(tree/restate! GSO '[well-formed-fire-edge])
(a/theorem i1-detached-closed-serve-or [w :- World, x :- Nat, res :- RunResult, keep :- (=> SourceRow SourceRow),
                         hk :- (forall [s :- SourceRow] (= (source-id (keep s)) (source-id s))),
                         hg :- (forall [s :- SourceRow, z :- Bool] (=> (= (nzo s z) true) (= (nzo (keep s) z) true)))]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (serve-or w x res keep)) true))
  (intro h)
  (cases hz (Nat.beq (oldest-waiter w x) 0))
  (simp only [serve-or hz]) (exact (i1-detached-closed-fire-edge res w _ h))
  (simp only [serve-or hz]) (exact (i1-detached-closed-source-upd w x keep hk hg h)))
(a/theorem i1-detached-closed-t1-create-nonstream-top [w :- World, scope :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (:world (t1-create-nonstream-top w scope kind v fresh))) true))
  (intro h)
  (cases hg (Bool.and (Bool.and (Nat.beq fresh (:next-id w)) (source-kind-ok kind)) (scope-open-at w scope)))
  (simp only [t1-create-nonstream-top hg refuse]) (exact h)
  (have hso (= (scope-open-at w scope) true)) (simp only [Bool.and_eq_true] at hg) (exact (And.right hg))
  (simp only [t1-create-nonstream-top hg accept])
  (exact (i1-detached-closed-source-ins w (new-source (:next-id w) scope kind v) (rfl)
           (src0-new w (:next-id w) scope kind v (scope-pos w scope (i1-detached-closed-well-formed w h) (open-at-has w scope hso))) h)))
(tree/restate! GSO '[well-formed-record-basis well-formed-run-upd])
(a/theorem i1-detached-closed-create-source-in-run [w :- World, r :- RunRow, kind :- Nat, v :- Nat]
  (=> (List.Mem r (:runs w)) (= (i1-detached-closed w) true) (= (i1-detached-closed (create-source-in-run w r kind v)) true))
  (intros hm h)
  (have nz (= (Nat.beq (source-owner-in-run w r) 0) false))
  (cases hc (in-comp w r))
  (case [true] (simp only [source-owner-in-run hc]) (exact (comp-pos w (:of r) (i1-detached-closed-well-formed w h) hc)))
  (case [false] (simp only [source-owner-in-run hc]) (exact (cur-scope-nz w r (tbl-all-mem RunRow rscope-nz r (:runs w) (i1-detached-closed-runs w h) hm))))
  (simp only [create-source-in-run])
  (exact (i1-detached-closed-run-upd _ (:id r) run-tick run-tick-run-id (fn [q :- RunRow] (Eq.refl (:scope q)))
           (i1-detached-closed-record-basis _ r (:next-id w)
             (i1-detached-closed-source-ins w (new-source (:next-id w) (source-owner-in-run w r) kind v) (rfl) (src0-new w (:next-id w) _ kind v nz) h)))))

;; C0: a stream (owned like a source) and its first tail link (the root scope's); a top-level link
(a/theorem src0-stream [w :- World, id :- Nat, o :- Nat, v :- Nat] (=> (= (Nat.beq o 0) false) (= (src0-ok w (new-stream id o v)) true))
  (intro h) (simp only [src0-ok nzs new-stream h Bool.not_false Bool.true_or]))
(a/theorem src0-link [w :- World, id :- Nat, o :- Nat, t :- Nat] (=> (= (Nat.beq o 0) false) (= (src0-ok w (new-link id o t)) true))
  (intro h) (simp only [src0-ok nzs new-link h Bool.not_false Bool.true_or]))
(a/theorem i1-detached-closed-stream-rows [w :- World, owner :- Nat, v :- Nat]
  (=> (= (Nat.beq owner 0) false) (= (i1-detached-closed w) true) (= (i1-detached-closed (stream-rows w owner v)) true))
  (intros nz h)
  (simp only [stream-rows])
  (exact (i1-detached-closed-source-ins (bump (source-ins w (new-stream (:next-id w) owner v))) (new-link (+ (:next-id w) 1) root-scope-id (:next-id w))
           (rfl) (Eq.refl true) (i1-detached-closed-source-ins w (new-stream (:next-id w) owner v) (rfl) (src0-stream w (:next-id w) owner v nz) h))))
(tree/restate! GSO '[well-formed-record-basis well-formed-run-upd])
(a/theorem i1-detached-closed-create-stream-in-run [w :- World, r :- RunRow, v :- Nat]
  (=> (List.Mem r (:runs w)) (= (i1-detached-closed w) true) (= (i1-detached-closed (create-stream-in-run w r v)) true))
  (intros hm h)
  (have nz (= (Nat.beq (source-owner-in-run w r) 0) false))
  (cases hc (in-comp w r))
  (case [true] (simp only [source-owner-in-run hc]) (exact (comp-pos w (:of r) (i1-detached-closed-well-formed w h) hc)))
  (case [false] (simp only [source-owner-in-run hc]) (exact (cur-scope-nz w r (tbl-all-mem RunRow rscope-nz r (:runs w) (i1-detached-closed-runs w h) hm))))
  (simp only [create-stream-in-run])
  (exact (i1-detached-closed-run-upd _ (:id r) run-tick run-tick-run-id (fn [q :- RunRow] (Eq.refl (:scope q)))
           (i1-detached-closed-record-basis _ r (:next-id w) (i1-detached-closed-stream-rows w (source-owner-in-run w r) v nz h)))))
(a/theorem i1-detached-closed-t1-create-source-top [w :- World, scope :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (:world (t1-create-source-top w scope kind v fresh))) true))
  (intro h)
  (cases hk (Nat.beq kind sk-stream))
  (simp only [t1-create-source-top hk]) (exact (i1-detached-closed-t1-create-nonstream-top w scope kind v fresh h))
  (cases hg (Bool.and (Nat.beq fresh (:next-id w)) (scope-open-at w scope)))
  (simp only [t1-create-source-top hk hg refuse]) (exact h)
  (have hso (= (scope-open-at w scope) true)) (simp only [Bool.and_eq_true] at hg) (exact (And.right hg))
  (simp only [t1-create-source-top hk hg accept])
  (exact (i1-detached-closed-stream-rows w scope v (scope-pos w scope (i1-detached-closed-well-formed w h) (open-at-has w scope hso)) h)))
(a/theorem i1-detached-closed-t-create-link-top [w :- World, scope :- Nat, l :- Nat]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (:world (t-create-link-top w scope l))) true))
  (intro h)
  (cases hg (Bool.and (Nat.beq l (:next-id w)) (scope-open-at w scope)))
  (simp only [t-create-link-top hg refuse]) (exact h)
  (have hso (= (scope-open-at w scope) true)) (simp only [Bool.and_eq_true] at hg) (exact (And.right hg))
  (simp only [t-create-link-top hg accept])
  (exact (i1-detached-closed-source-ins w (new-link (:next-id w) scope 0) (rfl)
           (src0-link w (:next-id w) scope 0 (scope-pos w scope (i1-detached-closed-well-formed w h) (open-at-has w scope hso))) h)))

;; ---- OB's hand steps: S shrinks freely; closing source s adds s to S
(a/theorem shut-mono [S :- (List Nat), S2 :- (List Nat), hs :- (forall [z :- Nat] (=> (= (reach-mem z S2) true) (= (reach-mem z S) true))), s :- SourceRow]
  (=> (= (src-shut S s) true) (= (src-shut S2 s) true))
  (intro h)
  (simp only [src-shut nzo Bool.or_eq_true] at h) (simp only [src-shut nzo Bool.or_eq_true])
  (cases h) (case [inl a] (exact (Or.inl a)))
  (case [inr b] (cases b) (case [inl a] (exact (Or.inr (Or.inl a))))
    (case [inr c]
      (apply Or.inr) (apply Or.inr)
      (cases hm (reach-mem (:id s) S2))
      (case [false] (rfl))
      (case [true] (have m := (hs _ hm)) (have c2 := (bnot-true _ c)) (rw [m] at c2) (cases c2)))))
(a/theorem oblig-shut-mono [S :- (List Nat), S2 :- (List Nat), x :- RouterRow, w :- World]
  (=> (= (oblig-shut S x w) true) (forall [z :- Nat] (=> (= (reach-mem z S2) true) (= (reach-mem z S) true))) (= (oblig-shut S2 x w) true))
  (intros h hs)
  (exact (oblig-shut-mk S2 x w (oblig-shut-well-formed S x w h)
           (tbl-all-mono SourceRow (src-shut S) (src-shut S2) (fn [s :- SourceRow, q :- (= (src-shut S s) true)] (shut-mono S S2 hs s q)) (:sources w) (oblig-shut-source S x w h))
           (oblig-shut-routers S x w h))))
(a/theorem shut-close [S :- (List Nat), y :- Nat, s :- SourceRow]
  (=> (= (src-shut S s) true) (= (Nat.beq (source-id s) y) false) (= (src-shut (List.cons Nat y S) s) true))
  (intros h hx)
  (have hx2 (= (Nat.beq (:id s) y) false)) (exact hx)
  (simp only [src-shut reach-mem-cons hx2 Bool.false_or]) (simp only [src-shut] at h) (exact h))
(a/theorem shut-close-row [S :- (List Nat), s :- SourceRow] (= (src-shut S (source-close-row s)) true)
  (have e (= (:open (source-close-row s)) false)) (rfl)
  (simp only [src-shut nzo e Bool.not_false Bool.true_or Bool.or_true]))
(a/theorem oblig-shut-close-row [S :- (List Nat), x :- RouterRow, w :- World, y :- Nat]
  (=> (= (oblig-shut S x w) true) (= (oblig-shut (List.cons Nat y S) x (source-upd w y source-close-row)) true))
  (intro h)
  (exact (oblig-shut-mk _ x _ (well-formed-source-upd w y source-close-row source-close-row-id (oblig-shut-well-formed S x w h))
           (tbl-all-upd SourceRow source-id y source-close-row (src-shut S) (src-shut (List.cons Nat y S))
             (fn [s :- SourceRow, h1 :- (= (src-shut S s) true), hx :- (= (Nat.beq (source-id s) y) true)]
               (shut-close-row (List.cons Nat y S) s))
             (fn [s :- SourceRow, h1 :- (= (src-shut S s) true), hx :- (= (Nat.beq (source-id s) y) false)] (shut-close S y s h1 hx))
             (:sources w) (oblig-shut-source S x w h))
           (oblig-shut-routers S x w h))))
;; a missing source: no row has its id
(a/theorem tbl-find-none-ne [A :- Type, idf :- (=> A Nat), y :- Nat, xs :- (List A)]
  (=> (= (tbl-find idf y xs) (Option.none A)) (forall [r :- A] (=> (List.Mem r xs) (= (Nat.beq (idf r) y) false))))
  (induction xs)
  (case [nil] (intros h r m) (cases m))
  (case [cons hd t ih]
    (intros h r m)
    (cases hb (Nat.beq (idf hd) y))
    (case [true] (simp only [tbl-find hb] at h) (cases h))
    (case [false] (simp only [tbl-find hb] at h)
      (cases m) (case [head] (exact hb)) (case [tail m2] (exact (ih h r m2))))))
(a/theorem oblig-shut-none [S :- (List Nat), x :- RouterRow, w :- World, y :- Nat]
  (=> (= (source-find w y) (Option.none SourceRow)) (= (oblig-shut S x w) true) (= (oblig-shut (List.cons Nat y S) x w) true))
  (intros hf h)
  (exact (oblig-shut-mk _ x w (oblig-shut-well-formed S x w h)
           (all-of-mem SourceRow (src-shut (List.cons Nat y S)) (:sources w)
             (fn [s :- SourceRow, m :- (List.Mem s (:sources w))]
               (shut-close S y s (tbl-all-mem SourceRow (src-shut S) s (:sources w) (oblig-shut-source S x w h) m)
                 (tbl-find-none-ne SourceRow source-id y (:sources w) hf s m))))
           (oblig-shut-routers S x w h))))
;; a closed source: its row is the only one with its id (ids-unique)
(a/theorem mem-ids-eq [A :- Type, idf :- (=> A Nat), y :- A, z :- Nat, e :- (= (idf y) z), xs :- (List A)]
  (=> (List.Mem y xs) (= (nat-mem z (tbl-ids idf xs)) true))
  (induction xs)
  (case [nil] (intro m) (cases m))
  (case [cons hd t ih]
    (intro m)
    (cases m)
    (case [head] (simp only [tbl-ids nat-mem e Nat.beq_refl]))
    (case [tail m2]
      (simp only [tbl-ids nat-mem])
      (cases hb (Nat.beq (idf hd) z)) (case [true] (simp only [hb])) (case [false] (simp only [hb]) (exact (ih m2))))))
(a/theorem find-uniq-mem [A :- Type, idf :- (=> A Nat), y :- Nat, q :- A, xs :- (List A)]
  (=> (= (nat-nodup (tbl-ids idf xs)) true) (= (tbl-find idf y xs) (Option.some A q))
      (forall [r :- A] (=> (List.Mem r xs) (= (Nat.beq (idf r) y) true) (= r q))))
  (induction xs)
  (case [nil] (intros hn hf r m) (cases m))
  (case [cons hd t ih]
    (intros hn hf r m he)
    (simp only [tbl-ids nat-nodup Bool.and_eq_true] at hn)
    (have hnot := (bnot-true _ (And.left hn)))
    (cases hb (Nat.beq (idf hd) y))
    (case [true]
      (simp only [tbl-find hb] at hf) (have eq := (Option.some.inj hf))
      (cases m)
      (case [head] (exact eq))
      (case [tail m2]
        (have e1 := (Nat.eq_of_beq_eq_true he)) (have e2 := (Nat.eq_of_beq_eq_true hb))
        (have e3 (= (idf r) (idf hd))) (rw [e1 e2])
        (have mm := (mem-ids-eq A idf r (idf hd) e3 t m2)) (rw [mm] at hnot) (cases hnot)))
    (case [false]
      (simp only [tbl-find hb] at hf)
      (cases m) (case [head] (rw [hb] at he) (cases he)) (case [tail m2] (exact (ih (And.right hn) hf r m2 he))))))
(a/theorem sources-nodup [w :- World] (=> (= (well-formed w) true) (= (nat-nodup (tbl-ids source-id (:sources w))) true))
  (intro h)
  (have hi := (And.right (And.right (well-formed-parts w h))))
  (simp only [ids-ok ids-unique all-ids Bool.and_eq_true] at hi)
  (exact (nat-nodup-app-left _ _ (nat-nodup-app-right _ _ (nat-nodup-app-right _ _ (nat-nodup-app-right _ _ (nat-nodup-app-right _ _ (And.left hi))))))))
(a/theorem shut-row [S :- (List Nat), y :- Nat, s :- SourceRow]
  (=> (= (src-shut S s) true) (=> (= (Nat.beq (source-id s) y) true) (= (:open s) false)) (= (src-shut (List.cons Nat y S) s) true))
  (intros h hc)
  (cases hx (Nat.beq (source-id s) y))
  (case [false] (exact (shut-close S y s h hx)))
  (case [true] (simp only [src-shut nzo (hc hx) Bool.not_false Bool.true_or Bool.or_true])))
(a/theorem oblig-shut-closed [S :- (List Nat), x :- RouterRow, w :- World, y :- Nat, q :- SourceRow]
  (=> (= (source-find w y) (Option.some SourceRow q)) (= (:open q) false) (= (oblig-shut S x w) true) (= (oblig-shut (List.cons Nat y S) x w) true))
  (intros hf ho h)
  (have nd := (sources-nodup w (oblig-shut-well-formed S x w h)))
  (exact (oblig-shut-mk _ x w (oblig-shut-well-formed S x w h)
           (all-of-mem SourceRow (src-shut (List.cons Nat y S)) (:sources w)
             (fn [s :- SourceRow, m :- (List.Mem s (:sources w))]
               (shut-row S y s (tbl-all-mem SourceRow (src-shut S) s (:sources w) (oblig-shut-source S x w h) m)
                 (fn [hy :- (= (Nat.beq (source-id s) y) true)] (Eq.trans (congrArg (fn [t :- SourceRow] (:open t)) (find-uniq-mem SourceRow source-id y q (:sources w) nd hf s m hy)) ho)))))
           (oblig-shut-routers S x w h))))

;; OB on the generic tree: the close obligation's tails and replies keep it (they edit no router row)
(def OB (mk-bundle 'oblig-shut '[ohs :- (List Nat), ohx :- RouterRow] "oblig-shut-"
          {'well-formed-source-upd ['(fn [s :- SourceRow, z :- Bool, q :- (= (nzo s z) true)] q) 4]
           'well-formed-serve-or ['(fn [s :- SourceRow, z :- Bool, q :- (= (nzo s z) true)] q) 5]
           'well-formed-source-ins-fresh ['(Eq.refl true) 3]}))
(swap! (:renames OB) assoc 'well-formed-parts 'oblig-shut-parts 'well-formed-source-upd 'oblig-shut-source-upd
       'well-formed-source-ins-fresh 'oblig-shut-source-ins)
(defpart OB :reads '[routers sources])
(tree/part! OB
  :over '{well-formed-serve-or oblig-shut-serve-or}
  :sites '{[well-formed-source-upd source-close-row]  (oblig-shut-source-close ohs ohx w x h0)
           [well-formed-source-upd source-detach-row] (oblig-shut-source-detach ohs ohx w x h0)
           [well-formed-source-upd source-consume]    (oblig-shut-source-consume ohs ohx w x h0)})
(tree/restate! OB '[well-formed-fire-edge])
(a/theorem oblig-shut-serve-or [ohs :- (List Nat), ohx :- RouterRow, w :- World, x :- Nat, res :- RunResult, keep :- (=> SourceRow SourceRow),
                         hk :- (forall [s :- SourceRow] (= (source-id (keep s)) (source-id s))),
                         hg :- (forall [s :- SourceRow, z :- Bool] (=> (= (nzo s z) true) (= (nzo (keep s) z) true)))]
  (=> (= (oblig-shut ohs ohx w) true) (= (oblig-shut ohs ohx (serve-or w x res keep)) true))
  (intro h)
  (cases hz (Nat.beq (oldest-waiter w x) 0))
  (simp only [serve-or hz]) (exact (oblig-shut-fire-edge ohs ohx res w _ h))
  (simp only [serve-or hz]) (exact (oblig-shut-source-upd ohs ohx w x keep hk hg h)))
(tree/restate! OB '[well-formed-end-link well-formed-end-stream well-formed-wake-closed well-formed-t10-finalize-debtor well-formed-oblig-replies])

(a/theorem oblig-shut-close [fl :- Bool, v :- Nat, S :- (List Nat), x :- RouterRow, w :- World, y :- Nat]
  (=> (= (oblig-shut S x w) true) (= (oblig-shut (List.cons Nat y S) x (oblig-close fl v w y)) true))
  (intro h)
  (cases hf (source-find w y)) (case' [some q]) (case' [none])
  (simp only [oblig-close hf]) (exact (oblig-shut-none S x w y hf h))
  (cases ho (:open q))
  (simp only [oblig-close hf ho]) (exact (oblig-shut-closed S x w y q hf ho h))
  (simp only [oblig-close hf ho close-source close-source-ended])
  (exact (oblig-shut-t10-finalize-debtor _ x _ y (oblig-shut-wake-closed _ x _ y
           (oblig-shut-close-row S x _ y (oblig-shut-end-stream S x _ y (oblig-shut-end-link S x w (:tail q) fl v h)))))))
(a/theorem reach-cons-app [y :- Nat, t :- (List Nat), S :- (List Nat), z :- Nat]
  (=> (= (reach-mem z (nat-app (List.cons Nat y t) S)) true) (= (reach-mem z (nat-app t (List.cons Nat y S))) true))
  (intro hz)
  (simp only [nat-app reach-mem-cons reach-mem-nat-app Bool.or_eq_true] at hz)
  (simp only [reach-mem-nat-app reach-mem-cons Bool.or_eq_true])
  (cases hz) (case [inl a] (exact (Or.inr (Or.inl a))))
  (case [inr b] (cases b) (case [inl a] (exact (Or.inl a))) (case [inr c] (exact (Or.inr (Or.inr c))))))
(a/theorem oblig-shut-closes [fl :- Bool, v :- Nat, x :- RouterRow, ys :- (List Nat)]
  (forall [w :- World, S :- (List Nat)] (=> (= (oblig-shut S x w) true) (= (oblig-shut (nat-app ys S) x (nat-fold (oblig-close fl v) w ys)) true)))
  (induction ys)
  (case [nil] (intros w S h) (simp only [nat-fold nat-app]) (exact h))
  (case [cons y t ih]
    (intros w S h)
    (simp only [nat-fold])
    (exact (oblig-shut-mono _ _ x _ (ih _ _ (oblig-shut-close fl v S x w y h)) (fn [z :- Nat, hz :- (= (reach-mem z (nat-app (List.cons Nat y t) S)) true)] (reach-cons-app y t S z hz))))))
(a/theorem held-in-app [x :- RouterRow, z :- Nat]
  (=> (= (reach-mem z (held-ids x)) true) (= (reach-mem z (nat-app (:streams x) (List.cons Nat (:ctl x) (List.nil Nat)))) true))
  (intro hz)
  (simp only [held-ids reach-mem-cons Bool.or_eq_true] at hz)
  (simp only [reach-mem-nat-app reach-mem-cons Bool.or_eq_true])
  (cases hz) (case [inl a] (exact (Or.inr (Or.inl a)))) (case [inr b] (exact (Or.inl b))))
(a/theorem oblig-shut-tails [fl :- Bool, v :- Nat, w :- World, x :- RouterRow]
  (=> (= (oblig-shut (List.nil Nat) x w) true) (= (oblig-shut (held-ids x) x (oblig-tails fl v w x)) true))
  (intro h) (simp only [oblig-tails])
  (have c1 := (oblig-shut-closes fl v x (:streams x) _ _ (oblig-shut-close fl v (List.nil Nat) x w (:ctl x) h)))
  (exact (oblig-shut-mono _ (held-ids x) x _ (oblig-shut-end-link _ x _ (:t x) fl v c1) (fn [z :- Nat, hz :- (= (reach-mem z (held-ids x)) true)] (held-in-app x z hz)))))

;; ---- the start: no source is required shut yet; x is the only router with its id (routers-ok)
(a/theorem shut-nil [s :- SourceRow] (= (src-shut (List.nil Nat) s) true)
  (simp only [src-shut nzo reach-mem Bool.not_false Bool.or_true]))
(a/theorem mem-uniq [A :- Type, idf :- (=> A Nat), xs :- (List A)]
  (forall [a :- A, b :- A] (=> (= (nat-nodup (tbl-ids idf xs)) true) (List.Mem a xs) (List.Mem b xs) (= (Nat.beq (idf b) (idf a)) true) (= b a)))
  (induction xs)
  (case [nil] (intros a b hn ma mb he) (cases ma))
  (case [cons hd t ih]
    (intros a b hn ma mb he)
    (simp only [tbl-ids nat-nodup Bool.and_eq_true] at hn)
    (have hnot := (bnot-true _ (And.left hn)))
    (cases ma)
    (case [head]
      (cases mb)
      (case [head] (rfl))
      (case [tail mb2] (have e1 := (Nat.eq_of_beq_eq_true he)) (have mm := (mem-ids-eq A idf _ _ e1 t mb2)) (rw [mm] at hnot) (cases hnot)))
    (case [tail ma2]
      (cases mb)
      (case [head] (have e1 := (Nat.eq_of_beq_eq_true he)) (have mm := (mem-ids-eq A idf _ _ (Eq.symm e1) t ma2)) (rw [mm] at hnot) (cases hnot))
      (case [tail mb2] (exact (ih _ _ (And.right hn) ma2 mb2 he))))))
(a/theorem reach-head [h :- Nat, t :- (List Nat)] (= (reach-mem h (List.cons Nat h t)) true)
  (simp only [reach-mem-cons Nat.beq_refl Bool.true_or]))
(a/theorem reach-tail [h :- Nat, t :- (List Nat), z :- Nat] (=> (= (reach-mem z t) true) (= (reach-mem z (List.cons Nat h t)) true))
  (intro hz) (simp only [reach-mem-cons hz Bool.or_true]))
(a/theorem all-reach-sub [zs :- (List Nat), ys :- (List Nat)]
  (=> (forall [z :- Nat] (=> (= (reach-mem z ys) true) (= (reach-mem z zs) true))) (= (tbl-all (fn [z :- Nat] (reach-mem z zs)) ys) true))
  (induction ys)
  (case [nil] (intro hs) (simp only [tbl-all]))
  (case [cons hd t ih]
    (intro hs)
    (have a1 := (hs hd (reach-head hd t)))
    (have a2 := (ih (fn [z :- Nat, hz :- (= (reach-mem z t) true)] (hs z (reach-tail hd t z hz)))))
    (simp only [tbl-all a1 a2 Bool.and_self])))
(a/theorem held-self [x :- RouterRow] (= (held-by x x) true)
  (simp only [held-by held-ids (reach-head (:ctl x) (:streams x))
              (all-reach-sub (List.cons Nat (:ctl x) (:streams x)) (:streams x) (fn [z :- Nat, hz :- (= (reach-mem z (:streams x)) true)] (reach-tail (:ctl x) (:streams x) z hz)))
              Bool.and_self]))
(a/theorem same-held-of [x :- RouterRow, y :- RouterRow, rs :- (List RouterRow)]
  (=> (= (nat-nodup (tbl-ids router-id rs)) true) (List.Mem x rs) (List.Mem y rs) (= (same-held x y) true))
  (intros hn mx my)
  (cases hb (Nat.beq (:id y) (:id x)))
  (case [false] (simp only [same-held hb Bool.not_false Bool.true_or]))
  (case [true]
    (have e := (mem-uniq RouterRow router-id rs x y hn mx my hb))
    (rw [e]) (simp only [same-held (held-self x) Bool.or_true])))
(a/theorem oblig-shut-start [w :- World, x :- RouterRow]
  (=> (List.Mem x (:routers w)) (= (i1-detached-closed w) true) (= (oblig-shut (List.nil Nat) x w) true))
  (intros hm h)
  (have ru := (i1-detached-closed-routers w h)) (simp only [routers-ok Bool.and_eq_true] at ru)
  (exact (oblig-shut-mk (List.nil Nat) x w (i1-detached-closed-well-formed w h)
           (all-of-mem SourceRow (src-shut (List.nil Nat)) (:sources w) (fn [s :- SourceRow, m :- (List.Mem s (:sources w))] (shut-nil s)))
           (all-of-mem RouterRow (same-held x) (:routers w) (fn [y :- RouterRow, my :- (List.Mem y (:routers w))] (same-held-of x y (:routers w) (And.right ru) hm my))))))

;; ---- the end: x's streams are shut, so R's row may drop them
(a/theorem all-reach [P :- (=> Nat Bool), s :- Nat, xs :- (List Nat)]
  (=> (= (tbl-all P xs) true) (= (reach-mem s xs) true) (= (P s) true))
  (induction xs)
  (case [nil] (intros h m) (simp [reach-mem] at m))
  (case [cons hd t ih]
    (intros h m)
    (simp only [tbl-all Bool.and_eq_true] at h)
    (cases hb (Nat.beq s hd))
    (case [true] (have e := (Nat.eq_of_beq_eq_true hb)) (rw [e]) (exact (And.left h)))
    (case [false] (simp only [reach-mem hb] at m) (exact (ih (And.right h) m)))))
(a/theorem held-of [x :- RouterRow, y :- RouterRow, s :- Nat]
  (=> (= (held-by x y) true) (= (router-holds-row s y) true) (= (reach-mem s (held-ids x)) true))
  (intros hb hh)
  (simp only [held-by Bool.and_eq_true] at hb)
  (simp only [router-holds-row Bool.and_eq_true Bool.or_eq_true] at hh)
  (have o := (And.right hh))
  (cases o)
  (case [inl a] (have e := (Nat.eq_of_beq_eq_true a)) (rw [← e]) (exact (And.left hb)))
  (case [inr b] (exact (all-reach (fn [z :- Nat] (reach-mem z (held-ids x))) s (:streams y) (And.right hb) b))))
(a/theorem done-any [x :- RouterRow, tag :- Nat, s :- Nat, hs :- (= (reach-mem s (held-ids x)) false), rs :- (List RouterRow)]
  (=> (= (tbl-all (same-held x) rs) true) (= (tbl-any (router-holds-row s) rs) true)
      (= (tbl-any (router-holds-row s) (tbl-upd router-id (:id x) (router-done-row tag) rs)) true))
  (induction rs)
  (case [nil] (intros ha h) (simp [tbl-any] at h))
  (case [cons hd t ih]
    (intros ha h)
    (simp only [tbl-all Bool.and_eq_true] at ha)
    (simp only [tbl-any Bool.or_eq_true] at h)
    (cases hx (Nat.beq (router-id hd) (:id x)))
    (case [false]
      (simp only [tbl-upd hx tbl-any Bool.or_eq_true])
      (cases h) (case [inl a] (exact (Or.inl a))) (case [inr b] (exact (Or.inr (ih (And.right ha) b)))))
    (case [true]
      (simp only [tbl-upd hx tbl-any Bool.or_eq_true])
      (apply Or.inr)
      (cases h)
      (case [inl a]
        (have sh := (And.left ha))
        (have hx2 (= (Nat.beq (:id hd) (:id x)) true)) (exact hx)
        (simp only [same-held hx2 Bool.not_true Bool.false_or] at sh)
        (cases hr (Nat.beq (:state hd) rs-running))
        (case [false] (simp [router-holds-row hr] at a))
        (case [true] (simp only [hr Bool.not_true Bool.false_or] at sh) (have m := (held-of x hd s sh a)) (rw [hs] at m) (cases m)))
      (case [inr b] (exact (ih (And.right ha) b))))))
(a/theorem src0-done [w :- World, x :- RouterRow, tag :- Nat, s :- SourceRow]
  (=> (= (tbl-all (same-held x) (:routers w)) true) (= (src0-ok w s) true) (= (src-shut (held-ids x) s) true)
      (= (src0-ok (router-upd w (:id x) (router-done-row tag)) s) true))
  (intros ha h1 h2)
  (simp only [src0-ok Bool.or_eq_true] at h1)
  (simp only [src0-ok Bool.or_eq_true])
  (cases h1) (case [inl a] (exact (Or.inl a)))
  (case [inr b] (cases b) (case [inl a] (exact (Or.inr (Or.inl a))))
    (case [inr c]
      (cases hr (reach-mem (:id s) (held-ids x)))
      (case [false] (exact (Or.inr (Or.inr (done-any x tag (:id s) hr (:routers w) ha c)))))
      (case [true]
        (simp only [src-shut nzo hr Bool.not_true Bool.or_false Bool.or_eq_true] at h2)
        (cases h2) (case [inl a] (exact (Or.inl a))) (case [inr d] (exact (Or.inr (Or.inl d))))))))
(a/theorem i1-detached-closed-done [w :- World, x :- RouterRow, tag :- Nat]
  (=> (= (i1-detached-closed w) true) (= (oblig-shut (held-ids x) x w) true)
      (= (i1-detached-closed (router-upd w (:id x) (router-done-row tag))) true))
  (intros h o)
  (exact (i1-detached-closed-mk w _ (well-formed-router-upd w (:id x) (router-done-row tag) (i1-detached-closed-well-formed w h))
           (tbl-all-mono2 SourceRow (src0-ok w) (src-shut (held-ids x)) (src0-ok (router-upd w (:id x) (router-done-row tag)))
             (fn [s :- SourceRow, q1 :- (= (src0-ok w s) true), q2 :- (= (src-shut (held-ids x) s) true)] (src0-done w x tag s (oblig-shut-routers _ x w o) q1 q2))
             (:sources w) (i1-detached-closed-source w h) (oblig-shut-source _ x w o))
           (i1-detached-closed-runs w h)
           (routers-ok-upd w (:id x) (router-done-row tag) (fn [y :- RouterRow] (Eq.refl (router-id y))) (i1-detached-closed-routers w h)))))
(a/theorem router-of-worker-mem [k :- Nat, xs :- (List RouterRow), x :- RouterRow]
  (=> (= (router-of-worker k xs) (Option.some RouterRow x)) (List.Mem x xs))
  (induction xs)
  (case [nil] (intro h) (simp [router-of-worker] at h))
  (case [cons hd t ih]
    (intro h)
    (cases hw (router-is-worker k hd))
    (case [false] (simp only [router-of-worker hw] at h) (exact (List.Mem.tail hd (ih h))))
    (case [true] (simp only [router-of-worker hw] at h) (have e := (Option.some.inj h)) (rw [← e]) (exact (List.Mem.head t)))))
(a/theorem router-running-of-mem [y :- Nat, xs :- (List RouterRow), x :- RouterRow]
  (=> (= (router-running-of y xs) (Option.some RouterRow x)) (List.Mem x xs))
  (induction xs)
  (case [nil] (intro h) (simp [router-running-of] at h))
  (case [cons hd t ih]
    (intro h)
    (cases hw (router-is-running y hd))
    (case [false] (simp only [router-running-of hw] at h) (exact (List.Mem.tail hd (ih h))))
    (case [true] (simp only [router-running-of hw] at h) (have e := (Option.some.inj h)) (rw [← e]) (exact (List.Mem.head t)))))

;; ---- §4.3 the close obligation: the tails and replies keep the bundle (no router row changes); x's streams
;; are then shut, and R's row drops them
(tree/restate! GSO '[well-formed-oblig-tails well-formed-oblig-replies])
(a/theorem i1-detached-closed-oblig-run [w :- World, x :- RouterRow, tag :- Nat, v :- Nat]
  (=> (List.Mem x (:routers w)) (= (i1-detached-closed w) true) (= (i1-detached-closed (oblig-run w x tag v)) true))
  (intros hm h)
  (simp only [oblig-run])
  (have o1 := (oblig-shut-oblig-replies (held-ids x) x _ x (oblig-shut-tails (Bool.not (Nat.beq tag rs-ended)) v w x (oblig-shut-start w x hm h))))
  (have g1 := (i1-detached-closed-oblig-replies _ x (i1-detached-closed-oblig-tails (Bool.not (Nat.beq tag rs-ended)) v w x h)))
  (exact (i1-detached-closed-done _ x tag g1 o1)))

;; ---- §4.3 a router's creation: R's row first (a fresh id), then its streams, held by it
(a/theorem fresh-router-id [w :- World, r :- RouterRow]
  (=> (= (router-id r) (:next-id w)) (= (i1-detached-closed w) true) (= (nat-mem (router-id r) (tbl-ids router-id (:routers (bump w)))) false))
  (intros e h)
  (have ru := (i1-detached-closed-routers w h)) (simp only [routers-ok Bool.and_eq_true] at ru)
  (rw [e]) (exact (below-not-mem (:next-id w) (:routers w) (And.left ru))))
(a/theorem fresh-router-below [w :- World, r :- RouterRow]
  (=> (= (router-id r) (:next-id w)) (= (router-below (:next-id (bump w)) r) true))
  (intro e) (have e2 (= (:id r) (:next-id w))) (exact e) (simp only [router-below bump set-next-id e2 Nat.blt_eq]) (omega))
(a/theorem src0-stream-held [w :- World] (=> (= (router-holds w (:next-id w)) true) (= (src0-ok w (new-stream (:next-id w) 0 0)) true))
  (intro hh) (simp only [src0-ok new-stream hh Bool.or_true]))
(a/theorem nzo-no-handles [s :- SourceRow, z :- Bool] (=> (= (nzo s z) true) (= (nzo (source-no-handles s) z) true)) (intro h) (exact h))
(tree/restate! GSO '[well-formed-terminal-link well-formed-spawn-rows well-formed-end-link well-formed-settle-reply])
(a/theorem i1-detached-closed-router-stream-rows [w :- World]
  (=> (= (router-holds w (:next-id w)) true) (= (i1-detached-closed w) true) (= (i1-detached-closed (router-stream-rows w)) true))
  (intros hh h)
  (simp only [router-stream-rows stream-rows])
  (exact (i1-detached-closed-source-upd _ (:next-id w) source-no-handles source-no-handles-id nzo-no-handles
           (i1-detached-closed-source-ins (bump (source-ins w (new-stream (:next-id w) 0 0))) (new-link (+ (:next-id w) 1) root-scope-id (:next-id w))
             (rfl) (Eq.refl true) (i1-detached-closed-source-ins w (new-stream (:next-id w) 0 0) (rfl) (src0-stream-held w hh) h)))))
(a/theorem new-row-holds [w :- World, scope :- Nat]
  (= (router-holds (router-ins (bump w) (router-new-row (:next-id w) scope)) (:next-id (router-ins (bump w) (router-new-row (:next-id w) scope)))) true)
  (simp [router-holds router-ins set-routers tbl-ins tbl-any router-holds-row router-new-row bump set-next-id Nat.beq_refl]))
(a/theorem i1-detached-closed-router-rows [w :- World, owner :- Nat, scope :- Nat, loc :- Bool]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (router-rows w owner scope loc)) true))
  (intro h) (simp only [router-rows])
  (have b1 := (i1-detached-closed-router-ins (bump w) (router-new-row (:next-id w) scope) (fresh-router-below w (router-new-row (:next-id w) scope) (rfl)) (fresh-router-id w (router-new-row (:next-id w) scope) (rfl) h)
                (i1-detached-closed-bump w h)))
  (have b2 := (i1-detached-closed-router-stream-rows _ (new-row-holds w scope) b1))
  (exact (i1-detached-closed-task-upd _ (+ (:next-id w) 4) task-no-handles task-no-handles-id
           (i1-detached-closed-spawn-rows _ owner (List.nil Nat) loc (i1-detached-closed-terminal-link _ b2)))))
(a/theorem i1-detached-closed-t-router-sealed [w :- World, x :- Nat, v :- Nat]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (:world (t-router-sealed w x v))) true))
  (intro h)
  (cases hx (Nat.beq x (:next-id w)))
  (simp only [t-router-sealed hx refuse]) (exact h)
  (have ex := (Nat.eq_of_beq_eq_true hx))
  (simp only [t-router-sealed hx accept])
  (have b1 := (i1-detached-closed-router-ins (bump w) (RouterRow.mk x rs-failed 0 (List.nil Nat) (List.nil Nat) (+ x 1) 0 0 0 0 1)
                (fresh-router-below w (RouterRow.mk x rs-failed 0 (List.nil Nat) (List.nil Nat) (+ x 1) 0 0 0 0 1) ex) (fresh-router-id w (RouterRow.mk x rs-failed 0 (List.nil Nat) (List.nil Nat) (+ x 1) 0 0 0 0 1) ex h) (i1-detached-closed-bump w h)))
  (exact (i1-detached-closed-end-link _ (+ x 1) true v (i1-detached-closed-terminal-link _ b1))))

;; ---- §4.3 the other router row edits keep the id and what the row holds: handle zeroing, a sub's enqueue,
;; the worker's staged outcome
(a/theorem router-keeps [f :- (=> RouterRow RouterRow), hi :- (forall [y :- RouterRow] (= (router-id (f y)) (router-id y))),
                         hs :- (forall [y :- RouterRow] (= (:state (f y)) (:state y))), hc :- (forall [y :- RouterRow] (= (:ctl (f y)) (:ctl y))),
                         ht :- (forall [y :- RouterRow] (= (:streams (f y)) (:streams y))), y :- RouterRow]
  (And (= (router-id (f y)) (router-id y)) (forall [z :- Nat] (=> (= (router-holds-row z y) true) (= (router-holds-row z (f y)) true))))
  (apply And.intro) (exact (hi y))
  (intros z hz) (simp only [router-holds-row (hs y) (hc y) (ht y)]) (simp only [router-holds-row] at hz) (exact hz))
(a/theorem i1-detached-closed-router-zero-handles [w :- World, x :- Nat]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (router-zero-handles w x)) true))
  (intro h) (simp only [router-zero-handles])
  (exact (i1-detached-closed-router-upd w x router-no-handles
           (router-keeps router-no-handles (fn [y :- RouterRow] (Eq.refl (router-id y))) (fn [y :- RouterRow] (Eq.refl (:state y)))
             (fn [y :- RouterRow] (Eq.refl (:ctl y))) (fn [y :- RouterRow] (Eq.refl (:streams y)))) h)))
(a/theorem i1-detached-closed-zero-handles [w :- World]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (zero-handles w)) true))
  (intro h)
  (have hc (forall [w :- World, x :- Nat] (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (comp-zero-handles w x)) true))))
  (intros w2 x h2) (exact (i1-detached-closed-comp-upd w2 x comp-no-handles comp-no-handles-id comp-no-handles-pending h2))
  (have ht (forall [w :- World, x :- Nat] (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (task-zero-handles w x)) true))))
  (intros w2 x h2) (exact (i1-detached-closed-task-upd w2 x task-no-handles task-no-handles-id h2))
  (have hs (forall [w :- World, x :- Nat] (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (source-zero-handles w x)) true))))
  (intros w2 x h2) (exact (i1-detached-closed-source-upd w2 x source-no-handles source-no-handles-id nzo-no-handles h2))
  (have hp (forall [w :- World, x :- Nat] (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (pub-zero-handles w x)) true))))
  (intros w2 x h2) (exact (i1-detached-closed-pub-upd w2 x pub-no-handles pub-no-handles-id h2))
  (simp only [zero-handles])
  (exact (nat-fold-pres i1-detached-closed router-zero-handles i1-detached-closed-router-zero-handles _ _
           (nat-fold-pres i1-detached-closed pub-zero-handles hp _ _ (nat-fold-pres i1-detached-closed source-zero-handles hs _ _
             (nat-fold-pres i1-detached-closed task-zero-handles ht _ _ (nat-fold-pres i1-detached-closed comp-zero-handles hc _ _ h)))))))
(a/theorem i1-detached-closed-inherit-zero [w :- World]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (inherit-zero w)) true))
  (intro h)
  (have hc (forall [w :- World, x :- Nat] (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (comp-zero-handles w x)) true))))
  (intros w2 x h2) (exact (i1-detached-closed-comp-upd w2 x comp-no-handles comp-no-handles-id comp-no-handles-pending h2))
  (have ht (forall [w :- World, x :- Nat] (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (task-zero-handles w x)) true))))
  (intros w2 x h2) (exact (i1-detached-closed-task-upd w2 x task-no-handles task-no-handles-id h2))
  (have hs (forall [w :- World, x :- Nat] (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (source-zero-handles w x)) true))))
  (intros w2 x h2) (exact (i1-detached-closed-source-upd w2 x source-no-handles source-no-handles-id nzo-no-handles h2))
  (simp only [inherit-zero])
  (exact (nat-fold-pres i1-detached-closed router-zero-handles i1-detached-closed-router-zero-handles _ _
           (nat-fold-pres i1-detached-closed source-zero-handles hs _ _
             (nat-fold-pres i1-detached-closed task-zero-handles ht _ _ (nat-fold-pres i1-detached-closed comp-zero-handles hc _ _ h))))))
(tree/restate! GSO '[well-formed-reply-rows well-formed-append-raw])
(a/theorem i1-detached-closed-sub-enqueue [w :- World, x :- RouterRow, d :- Nat, e :- Nat]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (:world (sub-enqueue w x d e))) true))
  (intro h)
  (cases hf (source-find w (:ctl x))) (case' [some c]) (case' [none])
  (simp only [sub-enqueue hf refuse]) (exact h)
  (cases hg (Bool.and (open-kind sk-stream c) (link-pending w (:tail c))))
  (simp only [sub-enqueue hf hg refuse]) (exact h)
  (simp only [sub-enqueue hf hg accept])
  (exact (i1-detached-closed-router-upd _ (:id x) (router-enqueue-row d)
           (router-keeps (router-enqueue-row d) (fn [y :- RouterRow] (Eq.refl (router-id y))) (fn [y :- RouterRow] (Eq.refl (:state y)))
             (fn [y :- RouterRow] (Eq.refl (:ctl y))) (fn [y :- RouterRow] (Eq.refl (:streams y))))
           (i1-detached-closed-append-raw _ (:ctl x) e (:tail c) (i1-detached-closed-reply-rows w h)))))
(a/theorem i1-detached-closed-t-router-stage [w :- World, x :- Nat, tag :- Nat, v :- Nat]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (:world (t-router-stage w x tag v))) true))
  (intro h)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [t-router-stage hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.or (Nat.beq tag rs-ended) (Nat.beq tag rs-failed))))
  (simp only [t-router-stage hf hg refuse]) (exact h)
  (simp only [t-router-stage hf hg accept])
  (exact (i1-detached-closed-router-upd w x (router-stage-row tag v)
           (router-keeps (router-stage-row tag v) (fn [y :- RouterRow] (Eq.refl (router-id y))) (fn [y :- RouterRow] (Eq.refl (:state y)))
             (fn [y :- RouterRow] (Eq.refl (:ctl y))) (fn [y :- RouterRow] (Eq.refl (:streams y)))) h)))

(a/theorem i1-detached-closed-drop-router-handle [w :- World, x :- Nat]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (:world (drop-router-handle w x))) true))
  (intro h)
  (cases hf (router-find w x)) (case' [some c]) (case' [none])
  (simp only [drop-router-handle hf refuse]) (exact h)
  (cases hn (Nat.blt 0 (:handles c)))
  (simp only [drop-router-handle hf hn refuse]) (exact h)
  (simp only [drop-router-handle hf hn accept])
  (exact (i1-detached-closed-router-upd w x router-dec-handles
           (router-keeps router-dec-handles (fn [y :- RouterRow] (Eq.refl (router-id y))) (fn [y :- RouterRow] (Eq.refl (:state y)))
             (fn [y :- RouterRow] (Eq.refl (:ctl y))) (fn [y :- RouterRow] (Eq.refl (:streams y)))) h)))

;; ---- §4.3 serve: a fresh topic stream joins R's streams before its rows exist
(a/theorem served-keeps [s :- Nat, fr :- Bool, y :- RouterRow]
  (And (= (router-id (router-served-row s fr y)) (router-id y))
       (forall [z :- Nat] (=> (= (router-holds-row z y) true) (= (router-holds-row z (router-served-row s fr y)) true))))
  (apply And.intro) (rfl)
  (intros z hz)
  (cases fr)
  (case [false] (exact hz))
  (case [true]
    (simp only [router-holds-row Bool.and_eq_true Bool.or_eq_true] at hz)
    (simp only [router-holds-row router-served-row reach-mem-nat-app Bool.and_eq_true Bool.or_eq_true])
    (apply And.intro) (exact (And.left hz))
    (have o := (And.right hz))
    (cases o) (case [inl a] (exact (Or.inl a))) (case [inr b] (exact (Or.inr (Or.inl b))))))
(a/theorem served-any [x :- Nat, rx :- RouterRow, s :- Nat, rs :- (List RouterRow)]
  (=> (= (tbl-find router-id x rs) (Option.some RouterRow rx)) (= (Nat.beq (:state rx) rs-running) true)
      (= (tbl-any (router-holds-row s) (tbl-upd router-id x (router-served-row s true) rs)) true))
  (induction rs)
  (case [nil] (intros hf hr) (simp [tbl-find] at hf))
  (case [cons hd t ih]
    (intros hf hr)
    (cases hb (Nat.beq (router-id hd) x))
    (case [true]
      (simp only [tbl-find hb] at hf) (have e := (Option.some.inj hf)) (rw [← e] at hr)
      (simp [tbl-upd hb tbl-any router-holds-row router-served-row hr reach-mem-nat-app reach-mem-cons Nat.beq_refl]))
    (case [false]
      (simp only [tbl-find hb] at hf)
      (simp only [tbl-upd hb tbl-any (ih hf hr) Bool.or_true]))))
(a/theorem i1-detached-closed-t-router-serve [w :- World, x :- Nat, d :- Nat, s :- Nat, v :- Nat]
  (=> (= (i1-detached-closed w) true) (= (i1-detached-closed (:world (t-router-serve w x d s v))) true))
  (intro h)
  (cases hf (router-find w x)) (case' [some rx]) (case' [none])
  (simp only [t-router-serve hf refuse]) (exact h)
  (cases hg (Bool.and (Nat.beq (:state rx) rs-running) (Bool.and (Nat.beq d (pending-head rx)) (Nat.blt 0 d))))
  (simp only [t-router-serve hf hg refuse]) (exact h)
  (have hr := (bool-and-left _ _ hg))
  (cases hs (Nat.beq s (:next-id w)))
  (case [true]
    (have es := (Nat.eq_of_beq_eq_true hs))
    (simp only [t-router-serve hf hg hs accept])
    (have u := (i1-detached-closed-router-upd w x (router-served-row s true) (served-keeps s true) h))
    (have hh (= (router-holds (router-upd w x (router-served-row s true)) (:next-id w)) true))
    (have q := (served-any x rx s (:routers w) hf hr)) (rw [← es]) (exact q)
    (exact (i1-detached-closed-settle-reply _ d v (i1-detached-closed-router-stream-rows _ hh u))))
  (case [false]
    (cases hm (reach-mem s (:streams rx)))
    (case [false] (simp only [t-router-serve hf hg hs hm refuse]) (exact h))
    (case [true] (simp only [t-router-serve hf hg hs hm accept])
      (exact (i1-detached-closed-router-upd _ x (router-served-row s false) (served-keeps s false) (i1-detached-closed-settle-reply w d v h))))))

(tree/restate! GSO '[well-formed-raw well-formed-normalize])

;; Rule R's filter keeps every running router (router-kept), so what a row held stays held
(a/theorem any-filter-keep [A :- Type, p :- (=> A Bool), q :- (=> A Bool), hpq :- (forall [r :- A] (=> (= (p r) true) (= (q r) true))), xs :- (List A)]
  (=> (= (tbl-any p xs) true) (= (tbl-any p (tbl-filter q xs)) true))
  (induction xs)
  (case [nil] (intro h) (simp [tbl-any] at h))
  (case [cons hd t ih]
    (intro h) (simp only [tbl-any Bool.or_eq_true] at h)
    (cases hq (q hd))
    (case [true] (simp only [tbl-filter hq tbl-any Bool.or_eq_true]) (cases h) (case [inl a] (exact (Or.inl a))) (case [inr b] (exact (Or.inr (ih b)))))
    (case [false] (simp only [tbl-filter hq])
      (cases h) (case [inl a] (have c := (hpq hd a)) (rw [hq] at c) (cases c)) (case [inr b] (exact (ih b))))))
(a/theorem holds-kept [b :- Nat, z :- Nat, y :- RouterRow] (=> (= (router-holds-row z y) true) (= (router-kept b y) true))
  (intro h) (simp only [router-holds-row Bool.and_eq_true] at h) (simp only [router-kept (And.left h) Bool.true_or]))
(a/theorem ids-filter-sub [A :- Type, idf :- (=> A Nat), q :- (=> A Bool), z :- Nat, xs :- (List A)]
  (=> (= (nat-mem z (tbl-ids idf (tbl-filter q xs))) true) (= (nat-mem z (tbl-ids idf xs)) true))
  (induction xs)
  (case [nil] (intro h) (simp [tbl-filter tbl-ids nat-mem] at h))
  (case [cons hd t ih]
    (intro h)
    (cases hb (Nat.beq (idf hd) z))
    (case [true] (simp only [tbl-ids nat-mem hb]))
    (case [false]
      (simp only [tbl-ids nat-mem hb])
      (cases hq (q hd))
      (case [true] (simp only [tbl-filter hq tbl-ids nat-mem hb] at h) (exact (ih h)))
      (case [false] (simp only [tbl-filter hq] at h) (exact (ih h))))))
(a/theorem nodup-filter-ids [A :- Type, idf :- (=> A Nat), q :- (=> A Bool), xs :- (List A)]
  (=> (= (nat-nodup (tbl-ids idf xs)) true) (= (nat-nodup (tbl-ids idf (tbl-filter q xs))) true))
  (induction xs)
  (case [nil] (intro h) (simp only [tbl-filter tbl-ids nat-nodup]))
  (case [cons hd t ih]
    (intro h) (simp only [tbl-ids nat-nodup Bool.and_eq_true] at h)
    (cases hq (q hd))
    (case [false] (simp only [tbl-filter hq]) (exact (ih (And.right h))))
    (case [true]
      (simp only [tbl-filter hq tbl-ids nat-nodup (ih (And.right h)) Bool.and_true])
      (cases hm (nat-mem (idf hd) (tbl-ids idf (tbl-filter q t))))
      (case [false] (simp only [hm Bool.not_false]))
      (case [true] (have c := (ids-filter-sub A idf q (idf hd) t hm)) (have n := (bnot-true _ (And.left h))) (rw [c] at n) (cases n)))))
(a/theorem i1-detached-closed-filter-world [w :- World, K :- (=> Nat Bool)]
  (=> (= (i1-detached-closed w) true) (= (filter-safe-for K w) true) (= (i1-detached-closed (filter-world K w)) true))
  (intros h hf)
  (have ru := (i1-detached-closed-routers w h)) (simp only [routers-ok Bool.and_eq_true] at ru)
  (have r3 (= (routers-ok (filter-world K w)) true))
  (simp only [routers-ok filter-world Bool.and_eq_true])
  (exact (And.intro (tbl-all-filter RouterRow (router-below (:next-id w)) (router-kept (:base w)) (:routers w) (And.left ru))
                    (nodup-filter-ids RouterRow router-id (router-kept (:base w)) (:routers w) (And.right ru))))
  (exact (i1-detached-closed-mk w _ (well-formed-filter-world w K (i1-detached-closed-well-formed w h) hf)
           (tbl-all-keep SourceRow K source-id (src0-ok w) (src0-ok (filter-world K w))
             (fn [s :- SourceRow, h1 :- (= (src0-ok w s) true), h2 :- (= (K (source-id s)) true)]
               (src0-holds w (filter-world K w) s (fn [z :- Nat, c :- (= (router-holds w z) true)]
                                   (any-filter-keep RouterRow (router-holds-row z) (router-kept (:base w)) (holds-kept (:base w) z) (:routers w) c)) h1))
             (:sources w) (i1-detached-closed-source w h))
           (tbl-all-keep RunRow K run-id rscope-nz rscope-nz (fn [s :- RunRow, h1 :- (= (rscope-nz s) true), h2 :- (= (K (run-id s)) true)] h1) (:runs w) (i1-detached-closed-runs w h))
           r3)))
(a/theorem i1-detached-closed-rule-r-round [w :- World]
  (=> (= (i1-detached-closed w) true) (= (filter-safe (normalize w)) true) (= (i1-detached-closed (rule-r-round w)) true))
  (intros h hf) (simp only [rule-r-round]) (rw [rule-r-filter-eq])
  (exact (i1-detached-closed-filter-world _ (keep-fn (normalize w)) (i1-detached-closed-normalize w h) hf)))
(a/theorem i1-detached-closed-rule-r-loop [fuel :- (List Nat)]
  (forall [w0 :- World] (=> (= (i1-detached-closed w0) true) (= (rounds-safe-loop fuel w0) true) (= (i1-detached-closed (rule-r-loop fuel (rule-r-round w0))) true)))
  (induction fuel)
  (case [nil] (intros w0 h hs) (simp only [rounds-safe-loop] at hs) (simp only [rule-r-loop]) (exact (i1-detached-closed-rule-r-round w0 h hs)))
  (case [cons x f ih]
    (intros w0 h hs)
    (simp only [rounds-safe-loop Bool.and_eq_true] at hs)
    (have h1 := (i1-detached-closed-rule-r-round w0 h (And.left hs)))
    (cases ho (no-orphans (rule-r-round w0)))
    (case [false] (simp only [ho] at hs) (simp only [rule-r-loop ho]) (exact (ih (rule-r-round w0) h1 (And.right hs))))
    (case [true] (simp only [rule-r-loop ho]) (exact h1))))
(a/theorem i1-detached-closed-rule-r [w :- World] (=> (= (i1-detached-closed w) true) (= (rule-r-safe w) true) (= (i1-detached-closed (rule-r w)) true))
  (intros h hs) (simp only [rule-r-safe] at hs) (simp only [rule-r]) (exact (i1-detached-closed-rule-r-loop (rule-r-fuel w) w h hs)))
(a/theorem i1-detached-closed-empty [] (= (i1-detached-closed empty-world) true) (rfl))

(a/theorem all-not-any [A :- Type, p :- (=> A Bool), q :- (=> A Bool), hq :- (forall [r :- A] (=> (= (p r) false) (= (q r) true))), xs :- (List A)]
  (=> (= (tbl-any p xs) false) (= (tbl-all q xs) true))
  (induction xs)
  (case [nil] (intro h) (simp only [tbl-all]))
  (case [cons hd t ih]
    (intro h) (simp only [tbl-any Bool.or_eq_false_iff] at h)
    (simp only [tbl-all (hq hd (And.left h)) (ih (And.right h)) Bool.and_self])))
(a/theorem gone-owner [w :- World, o :- Nat]
  (=> (= (owner-gone w o) false) (= (Bool.or (Nat.beq o 0) (owner-exists w o)) true))
  (intro h)
  (cases hz (Nat.beq o 0))
  (case [true] (simp only [hz Bool.true_or]))
  (case [false]
    (simp only [owner-gone hz Bool.not_false Bool.true_and] at h)
    (simp only [owner-exists Bool.false_or])
    (cases hs (scope-has w o))
    (case [true] (simp only [Bool.true_or]))
    (case [false] (simp only [hs Bool.not_false Bool.true_and] at h) (simp only [Bool.false_or]) (exact (bnot-false _ h)))))
(a/theorem lit-i1-own-of [w :- World] (=> (= (no-orphans w) true) (= (i1-detached-closed w) true) (= (lit-i1-own w) true))
  (intros hn hg)
  (simp only [no-orphans Bool.and_eq_true] at hn)
  (have n1 := (bnot-true _ (And.left hn)))
  (have n2 := (bnot-true _ (And.left (And.right hn))))
  (have n3 := (bnot-true _ (And.right (And.right hn))))
  (have a1 := (all-not-any TaskRow (task-orphan w) (task-owner-ok w)
                (fn [t :- TaskRow, q :- (= (task-orphan w t) false)] (gone-owner w (:owner t) q)) (:tasks w) n2))
  (have a2 := (all-not-any CompRow (comp-orphan w) (comp-owner-ok w)
                (fn [t :- CompRow, q :- (= (comp-orphan w t) false)] (gone-owner w (:owner t) q)) (:comps w) n3))
  (have a3 (= (tbl-all (source-owner-ok w) (:sources w)) true))
  (apply (tbl-all-mono2 SourceRow (bnot-of (source-orphan w)) (src0-ok w) (source-owner-ok w) _ (:sources w) (any-false-all SourceRow (source-orphan w) (:sources w) n1) (i1-detached-closed-source w hg)))
  (intros s h1 h2)
  (simp only [bnot-of] at h1)
  (have g := (gone-owner w (:owner s) (bnot-true _ h1)))
  (cases hz (Nat.beq (:owner s) 0))
  (case [true] (simp only [src0-ok nzs hz Bool.not_true Bool.false_or] at h2) (simp only [source-owner-ok hz]) (exact h2))
  (case [false] (simp only [hz Bool.false_or] at g) (simp only [source-owner-ok hz]) (exact g))
  (simp only [lit-i1-own a1 a2 a3 Bool.and_self]))

(a/theorem step-i1-detached-closed [w :- World, it :- Item]
  (=> (= (i1-detached-closed w) true) (= (rule-r-safe (:world (raw w it))) true) (= (i1-detached-closed (:world (world-step w it))) true))
  (intros h hs)
  (cases ha (:accepted (raw w it)))
  (case [false] (have e1 := (step-refuse w it ha)) (simp only [e1 refuse]) (exact h))
  (case [true] (have e2 := (step-accepted w it ha)) (rw [e2]) (exact (i1-detached-closed-rule-r (:world (raw w it)) (i1-detached-closed-raw w it h) hs))))
(a/theorem chain-to-i1-detached-closed-parts [w :- World] (=> (= (chain-to-i1-detached-closed w) true) (And (= (chain-to-i5-dep-final w) true) (And (= (i1-detached-closed w) true) (= (lit-i1-own w) true))))
  (intro h) (simp only [chain-to-i1-detached-closed Bool.and_eq_true] at h) (exact h))
(a/theorem chain-to-i1-detached-closed-empty [] (= (chain-to-i1-detached-closed empty-world) true) (rfl))
(a/theorem step-chain-to-i1-detached-closed [w :- World, it :- Item] (=> (= (chain-to-i1-detached-closed w) true) (= (chain-to-i1-detached-closed (:world (world-step w it))) true))
  (intro h)
  (have p := (chain-to-i1-detached-closed-parts w h))
  (have pf := (chain-to-i5-dep-final-parts w (And.left p)))
  (have pe := (chain-to-i1-scopes-parts w (And.left pf)))
  (have pd := (chain-to-i11a-parts w (And.left pe)))
  (have pc := (chain-to-i10-current-parts w (And.left pd)))
  (have rs := (step-rule-r-safe w it (And.left pc)))
  (have a1 := (step-chain-to-i5-dep-final w it (And.left p)))
  (have a2 := (step-i1-detached-closed w it (And.left (And.right p)) rs))
  (have a3 (= (lit-i1-own (:world (world-step w it))) true))
  (cases ha (:accepted (raw w it)))
  (case [false] (have e1 := (step-refuse w it ha)) (simp only [e1 refuse]) (exact (And.right (And.right p))))
  (case [true]
    (have e2 := (step-accepted w it ha))
    (have hs := (well-formed-raw w it (i1-detached-closed-well-formed w (And.left (And.right p)))))
    (have no := (rule-r-no-orphans (:world (raw w it)) hs rs))
    (rw [← e2] at no)
    (exact (lit-i1-own-of _ no a2)))
  (simp only [chain-to-i1-detached-closed a1 a2 a3 Bool.and_self]))
;; Theorem: literal I1 for the owners of tasks, computations and sources (0 or an existing scope or
;; computation; a source with owner 0 is closed), through every step
(a/theorem step-lit-i1-owners-total [w :- World, it :- Item]
  (=> (= (chain-to-i1-detached-closed w) true) (= (lit-i1-own (:world (world-step w it))) true))
  (intro h) (exact (And.right (And.right (chain-to-i1-detached-closed-parts _ (step-chain-to-i1-detached-closed w it h))))))

