(ns ^:ansatz/lean spindel.proof.progress.z59-step
  "Cut-induced firings through Rule R. The epoch sampled at selection bounds
   every surviving row of C. Once a dep fires that bound increases strictly."
  (:require [ansatz.core :as a]
            [spindel.progress.z59-step :refer :all]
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
            [spindel.inv.base :refer :all]
            [spindel.proof.inv.base :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.proof.inv.copier :refer :all]
            [spindel.inv.idle]
            [spindel.proof.inv.idle]
            [spindel.inv.comp-facts :refer :all]
            [spindel.proof.inv.comp-facts :refer :all]
            [spindel.proof.pres.part :refer [mk-bundle defpart prim!]]
            [spindel.proof.pres.tree :as tree]
            [spindel.progress.z59 :refer :all]
            [spindel.proof.progress.z59 :refer :all]))

(a/theorem z59-watch-well-formed [cid :- Nat, ep :- Nat, w :- World]
  (=> (= (z59-watch cid ep w) true) (= (well-formed w) true))
  (intro h) (simp only [z59-watch Bool.and_eq_true] at h) (exact (And.left h)))
(a/theorem z59-watch-rest-of [cid :- Nat, ep :- Nat, w :- World]
  (=> (= (z59-watch cid ep w) true) (= (z59-watch-rest cid ep w) true))
  (intro h) (simp only [z59-watch Bool.and_eq_true] at h) (exact (And.right h)))
(a/theorem z59-watch-intro [cid :- Nat, ep :- Nat, w :- World]
  (=> (= (well-formed w) true) (= (z59-watch-rest cid ep w) true) (= (z59-watch cid ep w) true))
  (intros hw hr) (simp only [z59-watch hw hr Bool.and_self]))
(a/theorem z59-watch-move [cid :- Nat, ep :- Nat, w :- World, v :- World,
                          bounds :- (forall [k :- Nat] (=> (= (dispatch-epoch-kept-rest cid k w) true)
                                                            (= (dispatch-epoch-kept-rest cid k v) true))),
                          clean :- (=> (= (tbl-all (z59-nf cid) (:edges w)) true)
                                       (= (tbl-all (z59-nf cid) (:edges v)) true))]
  (=> (= (z59-watch-rest cid ep w) true) (= (z59-watch-rest cid ep v) true))
  (intro h)
  (simp only [z59-watch-rest Bool.or_eq_true Bool.and_eq_true] at h)
  (simp only [z59-watch-rest Bool.or_eq_true Bool.and_eq_true])
  (cases h)
  (case [inl p] (exact (Or.inl (And.intro (bounds ep (And.left p)) (clean (And.right p))))))
  (case [inr advanced] (exact (Or.inr (bounds _ advanced)))))

;; The paired comp/edge update in invalidate is the only operation that
;; can turn a dep from armed to fired. All rows with the creditor's id step.
(a/theorem z59-bump-bound [cid :- Nat, ep :- Nat, w :- World, e :- EdgeRow]
  (=> (= (:creditor e) cid) (= (dispatch-epoch-kept-rest cid ep w) true)
      (= (dispatch-epoch-kept-rest cid (+ ep 1) (invalidate w e)) true))
  (intros same h)
  (simp only [dispatch-epoch-kept-rest Bool.and_eq_true] at h)
  (simp only [dispatch-epoch-kept-rest invalidate comp-upd set-comps edge-upd set-edges same Bool.and_eq_true])
  (constructor)
  (simp only [Nat.blt_eq]) (omega)
  (rw [all-gdkeys])
  (have rows := (And.right h)) (rw [all-gdkeys] at rows)
  (apply (tbl-all-upd CompRow comp-id cid comp-inc-epoch
          (fn [r :- CompRow] (dispatch-epoch-kept-one cid ep (gdkey r)))
          (fn [r :- CompRow] (dispatch-epoch-kept-one cid (+ ep 1) (gdkey r))) _ _ _ rows))
  (intros r hr hit)
  (change (= (Nat.beq (:id r) cid) true) at hit)
  (simp only [dispatch-epoch-kept-one gdkey hit Bool.not_true Bool.false_or Bool.and_eq_true Nat.ble_eq Nat.blt_eq] at hr)
  (simp only [dispatch-epoch-kept-one gdkey comp-inc-epoch hit Bool.not_true Bool.false_or Bool.and_eq_true Nat.ble_eq Nat.blt_eq])
  (have lo := (And.left hr)) (have done := (And.right hr)) (constructor) (omega) (omega)
  (intros r hr miss)
  (change (= (Nat.beq (:id r) cid) false) at miss)
  (simp only [dispatch-epoch-kept-one gdkey miss Bool.not_false Bool.true_or]))

;; A looked-up non-dep, or another creditor's dep, can change phase without
;; changing the watched computation's no-fired predicate.
(a/theorem z59-other-phase [cid :- Nat, w :- World, e :- EdgeRow]
  (=> (= (well-formed w) true) (List.Mem e (:edges w)) (= (dep-of cid e) false)
      (= (tbl-all (z59-nf cid) (:edges w)) true)
      (= (tbl-all (z59-nf cid) (:edges (edge-upd w (:id e) (edge-set-phase ph-fired)))) true))
  (intros hw m other h)
  (have all := (uniq-all EdgeRow edge-id (fn [r :- EdgeRow] (Bool.not (dep-of cid r))) e (:edges w)
               (edges-nodup w hw) m (Eq.trans (congrArg Bool.not other) (Eq.refl true))))
  (have boths := (tbl-all-mono2 EdgeRow (z59-nf cid) (same-id-then edge-id (:id e) (fn [r :- EdgeRow] (Bool.not (dep-of cid r))))
                  _ (both-of EdgeRow _ _) (:edges w) h all))
  (apply (tbl-all-upd EdgeRow edge-id (:id e) (edge-set-phase ph-fired) _ (z59-nf cid) _ _ _ boths))
  (intros r p hit)
  (simp only [both Bool.and_eq_true] at p) (have q := (And.right p))
  (simp only [same-id-then hit Bool.not_true Bool.false_or] at q)
  (have hd := (bnot-true _ q))
  (change (= (Bool.not (Bool.and (dep-of cid r) (Nat.beq ph-fired ph-fired))) true))
  (simp only [hd Bool.false_and Bool.not_false])
  (intros r p miss) (simp only [both Bool.and_eq_true] at p) (exact (And.left p)))

(a/theorem z59-watch-invalidate [zc :- Nat, ze :- Nat, w :- World, e :- EdgeRow]
  (=> (List.Mem e (:edges w)) (= (z59-watch zc ze w) true) (= (z59-watch zc ze (invalidate w e)) true))
  (intros m h)
  (have hw := (z59-watch-well-formed zc ze w h))
  (have hr := (z59-watch-rest-of zc ze w h))
  (apply (z59-watch-intro zc ze _ (well-formed-invalidate w e hw)))
  (have bounds (forall [ep :- Nat] (=> (= (dispatch-epoch-kept-rest zc ep w) true) (= (dispatch-epoch-kept-rest zc ep (invalidate w e)) true))))
  (intros ep k)
  (exact (dispatch-epoch-kept-rest-of _ _ _ (dispatch-epoch-kept-invalidate zc ep w e (dispatch-epoch-kept-intro _ _ w hw k))))
  (cases hit (Nat.beq (:creditor e) zc))
  (case [true]
    (simp only [z59-watch-rest Bool.or_eq_true Bool.and_eq_true] at hr)
    (simp only [z59-watch-rest Bool.or_eq_true])
    (apply Or.inr) (cases hr)
    (case [inl p] (exact (z59-bump-bound zc ze w e (Nat.eq_of_beq_eq_true hit) (And.left p))))
    (case [inr p] (exact (bounds _ p))))
  (case [false]
    (have other (= (dep-of zc e) false)) (simp only [dep-of hit Bool.and_false])
    (exact (z59-watch-move zc ze w _ bounds (z59-other-phase zc w e hw m other) hr))))

(def watch (mk-bundle 'z59-watch '[zc :- Nat ze :- Nat] "z59-watch-" {}))
(defpart watch :reads '[comps edges])

;; Ordinary table edits preserve the epoch bound and only filter, re-arm
;; or update metadata on edges. These are the two premises of watch-move.
(doseq [[primitive bound args clean]
        '[[well-formed-remove-edge hkwr-remove-edge [w x] (ep-remove-edge (z59-nf zc) w x)]
          [well-formed-unmark-edge hkwr-unmark-edge [w x] (ep-unmark-edge (z59-nf zc) (fn [r :- EdgeRow, h :- (= (z59-nf zc r) true)] h) w x)]
          [well-formed-mark-edge hkwr-mark-edge [w x] (ep-mark-edge (z59-nf zc) (fn [r :- EdgeRow, h :- (= (z59-nf zc r) true)] h) w x)]
          [well-formed-drop-cred-edges hkwr-drop-cred [w a] (ep-filter (z59-nf zc) (cred-ne a) (:edges w))]
          [well-formed-drop-act hkwr-drop-act [w a] (ep-filter (z59-nf zc) (cred-ne a) (:edges w))]
          [well-formed-drop-edges hkwr-drop-edges [w p] (ep-filter (z59-nf zc) p (:edges w))]
          [well-formed-filter-world hkwr-filter-world [w K] (tbl-all-keep-same EdgeRow K edge-id (z59-nf zc) (:edges w))]
          [well-formed-comp-del-unref hkwr-comp-del [w x] (fn [h :- (= (tbl-all (z59-nf zc) (:edges w)) true)] h)]]]
  (prim! watch primitive (list 'z59-watch-move 'zc 'ze 'w '_
                               (list 'fn '[k :- Nat] (apply list bound 'zc 'k args)) clean 'R)))

(a/theorem z59-watch-edge-edit [zc :- Nat, ze :- Nat, w :- World, x :- Nat, f :- (=> EdgeRow EdgeRow),
                                hid :- (forall [r :- EdgeRow] (= (edge-id (f r)) (edge-id r))),
                                hk :- (forall [r :- EdgeRow] (= (:kind (f r)) (:kind r))),
                                hc :- (forall [r :- EdgeRow] (= (:creditor (f r)) (:creditor r))),
                                hd :- (forall [r :- EdgeRow] (= (:debtor (f r)) (:debtor r))),
                                hm :- (forall [r :- EdgeRow] (= (:marked (f r)) (:marked r))),
                                safe :- (forall [r :- EdgeRow] (=> (= (z59-nf zc r) true) (= (z59-nf zc (f r)) true)))]
  (=> (= (z59-watch zc ze w) true) (= (z59-watch zc ze (edge-upd w x f)) true))
  (intro h)
  (exact (z59-watch-intro zc ze _ (well-formed-edge-upd w x f hid hk hc hd hm (z59-watch-well-formed _ _ _ h))
     (z59-watch-move zc ze w (edge-upd w x f) (fn [k :- Nat, q :- (= (dispatch-epoch-kept-rest zc k w) true)] q)
        (ep-edge-upd _ w x f safe) (z59-watch-rest-of _ _ _ h)))))

(a/theorem z59-watch-comp-edit [zc :- Nat, ze :- Nat, w :- World, x :- Nat, f :- (=> CompRow CompRow),
                                hid :- (forall [r :- CompRow] (= (comp-id (f r)) (comp-id r))),
                                hp :- (forall [r :- CompRow] (= (:pending (f r)) (:pending r))),
                                bounds :- (forall [k :- Nat] (=> (= (dispatch-epoch-kept zc k w) true) (= (dispatch-epoch-kept zc k (comp-upd w x f)) true)))]
  (=> (= (z59-watch zc ze w) true) (= (z59-watch zc ze (comp-upd w x f)) true))
  (intro h)
  (have hw := (z59-watch-well-formed _ _ _ h))
  (exact (z59-watch-intro zc ze _ (well-formed-comp-upd w x f hid hp hw)
          (z59-watch-move zc ze w _
            (fn [k :- Nat, q :- (= (dispatch-epoch-kept-rest zc k w) true)]
              (dispatch-epoch-kept-rest-of zc k _ (bounds k (dispatch-epoch-kept-intro zc k w hw q))))
            (fn [q :- (= (tbl-all (z59-nf zc) (:edges w)) true)] q) (z59-watch-rest-of _ _ _ h)))))

;; Scope-closings and demotions use the same computation epoch transports
;; as comp-facts. A re-arm clears the fired phase, all remaining ordinary
;; edge updates in Rule R preserve kind, creditor and phase.
(tree/part! watch
  :over '{well-formed-invalidate z59-watch-invalidate
          well-formed-fire-wait-act z59-watch-fire-wait-act}
  :ctx '{well-formed-invalidate [(List.Mem e (:edges w))]
         well-formed-fire-wait-act [(List.Mem e (:edges w)) (= (Nat.beq (:kind e) ek-dep) false)]}
  :pass '{well-formed-invalidate-id {well-formed-invalidate [(tbl-find-mem EdgeRow edge-id x e (:edges w) hf)]}
          well-formed-settle-edge {well-formed-fire-dep [(tbl-find-mem EdgeRow edge-id x e (:edges w) hf)]}
          well-formed-fire-edge {well-formed-fire-dep [(tbl-find-mem EdgeRow edge-id x e (:edges w) hf)]
                                 well-formed-fire-wait [(tbl-find-mem EdgeRow edge-id x e (:edges w) hf) hk1]}}
  :sites (merge
           (tree/row-sites 'well-formed-comp-upd (constantly true)
             (fn [f]
               (list 'z59-watch-comp-edit 'zc 'ze 'w 'x f 'hid 'hp
                     (list 'fn '[k :- Nat] (dispatch-epoch-edit-proof 'zc 'k f)) 'h0)))
           (tree/row-sites 'well-formed-edge-upd (constantly true)
             (fn [f]
               (let [clean (if (= 'edge-rearm (when (seq? f) (first f)))
                             (list 'fn '[r :- EdgeRow, hr :- (= (z59-nf zc r) true)]
                                   (list 'z59-armed-nf 'zc (list f 'r) '(Eq.refl ph-armed)))
                             '(fn [r :- EdgeRow, hr :- (= (z59-nf zc r) true)] hr))]
                 (list 'z59-watch-edge-edit 'zc 'ze 'w 'x f 'hid 'hk 'hc 'hd 'hm clean 'h0))))))

(tree/restate! watch '[well-formed-fill-slot])
(a/theorem z59-watch-fire-wait-act [zc :- Nat, ze :- Nat, res :- RunResult, w :- World, e :- EdgeRow]
  (=> (List.Mem e (:edges w)) (= (Nat.beq (:kind e) ek-dep) false)
      (= (z59-watch zc ze w) true) (= (z59-watch zc ze (fire-wait-act res w e)) true))
  (intros m wk h)
  (have hw := (z59-watch-well-formed _ _ _ h))
  (have other (= (dep-of zc e) false)) (simp only [dep-of wk Bool.false_and])
  (have seen := (z59-watch-intro zc ze (edge-upd w (:id e) (edge-set-phase ph-fired))
                 (well-formed-edge-set-phase w (:id e) ph-fired hw)
                 (z59-watch-move zc ze w (edge-upd w (:id e) (edge-set-phase ph-fired))
                   (fn [k :- Nat, q :- (= (dispatch-epoch-kept-rest zc k w) true)] q)
                   (z59-other-phase zc w e hw m other) (z59-watch-rest-of _ _ _ h))))
  (cases ha (act-find w (:creditor e)))
  (case [none] (simp only [fire-wait-act ha]) (exact seen))
  (case [some a]
    (cases hc (run-current w (:run a)))
    (case [false] (simp only [fire-wait-act ha hc]) (exact seen))
    (case [true] (simp only [fire-wait-act ha hc]) (exact (z59-watch-fill-slot zc ze _ a _ res seen)))))

(tree/restate! watch '[well-formed-rule-r well-formed-cancel-losers])

;; Installing the fresh run changes C.run. Neither the epoch nor done-epoch
;; used by the bound depends on that field.
(a/theorem z59-run-installed [cid :- Nat, ep :- Nat, w :- World, c :- CompRow, ei :- Nat]
  (=> (= (dispatch-epoch-kept-rest cid ep w) true)
      (= (dispatch-epoch-kept-rest cid ep (new-run-of w c ei)) true))
  (intro h)
  (simp only [dispatch-epoch-kept-rest Bool.and_eq_true] at h)
  (simp only [dispatch-epoch-kept-rest Bool.and_eq_true])
  (constructor) (exact (And.left h))
  (rw [all-gdkeys])
  (have rows := (And.right h)) (rw [all-gdkeys] at rows)
  (exact (tbl-all-upd CompRow comp-id (:id c) (comp-set-run (:next-id w))
          (fn [r :- CompRow] (dispatch-epoch-kept-one cid ep (gdkey r)))
          (fn [r :- CompRow] (dispatch-epoch-kept-one cid ep (gdkey r)))
          (fn [r :- CompRow, ok :- (= (dispatch-epoch-kept-one cid ep (gdkey r)) true), hit :- (= (Nat.beq (comp-id r) (:id c)) true)] ok)
          (fn [r :- CompRow, ok :- (= (dispatch-epoch-kept-one cid ep (gdkey r)) true), miss :- (= (Nat.beq (comp-id r) (:id c)) false)] ok)
          (:comps w) rows)))

(a/theorem z59-selected-watch [w :- World, c :- CompRow]
  (=> (= (dispatch-epoch-kept (:id c) (:epoch c) w) true) (= (z59-watch (:id c) (:epoch c) (dispatch-selected w c)) true))
  (intro kept)
  (apply (z59-watch-intro _ _ _ (well-formed-dispatch-selected w c (dispatch-epoch-kept-well-formed _ _ _ kept))))
  (simp only [z59-watch-rest Bool.or_eq_true Bool.and_eq_true])
  (apply Or.inl) (constructor)
  (cases he (entry-edge w (:id c)))
  (case [none] (simp only [dispatch-selected he])
    (exact (z59-run-installed _ _ _ c 0 (dispatch-epoch-kept-rest-of _ _ _ (dispatch-epoch-kept-cut-suffix _ _ w (:id c) false 0 0 kept)))))
  (case [some e] (simp only [dispatch-selected he])
    (exact (z59-run-installed _ _ _ c _ (dispatch-epoch-kept-rest-of _ _ _ (dispatch-epoch-kept-consume-entry _ _ _ e (dispatch-epoch-kept-cut-suffix _ _ w (:id c) true (:at e) (:id e) kept))))))
  (exact (z59-selection-clears-fired w c)))

(a/theorem z59-watch-fired [cid :- Nat, ep :- Nat, w :- World, c :- CompRow, e :- EdgeRow]
  (=> (= (z59-watch cid ep w) true) (List.Mem c (:comps w)) (= (:id c) cid)
      (List.Mem e (:edges w)) (= (fired-dep-of cid e) true) (< ep (:epoch c)))
  (intros h mc ic me fired)
  (have rest := (z59-watch-rest-of _ _ _ h))
  (simp only [z59-watch-rest Bool.and_eq_true Bool.or_eq_true] at rest)
  (cases rest)
  (case [inl p] (have absent := (tbl-all-mem EdgeRow (z59-nf cid) e _ (And.right p) me))
    (simp [z59-nf fired] at absent))
  (case [inr greater]
    (simp only [dispatch-epoch-kept-rest Bool.and_eq_true] at greater)
    (have rows := (And.right greater)) (rw [all-gdkeys] at rows)
    (have one := (tbl-all-mem CompRow (fn [r :- CompRow] (dispatch-epoch-kept-one cid (+ ep 1) (gdkey r))) c _ rows mc))
    (simp only [dispatch-epoch-kept-one gdkey ic Nat.beq_refl Bool.not_true Bool.false_or Bool.and_eq_true Nat.ble_eq] at one)
    (have lower := (And.left one)) (omega)))

;; The start premises come from the accepted T11 guard (dirty computation
;; found by id) and the existing comp-facts invariant. Rule R's filter
;; safety premise is the standard one for a committed step.
(a/theorem z59-committed-dispatch [w :- World, c :- CompRow, selected :- CompRow, after :- World, out :- CompRow, e :- EdgeRow]
  (=> (= (comp-facts w) true) (List.Mem c (:comps w)) (= (Nat.beq (:done-epoch c) (:epoch c)) false)
      (= (comp-find (cancel-pred w c) (:id c)) (Option.some CompRow selected))
      (= (rule-r-safe (cancel-losers w (dispatch-raw w c))) true)
      (= after (rule-r (cancel-losers w (dispatch-raw w c))))
      (List.Mem out (:comps after)) (= (:id out) (:id c))
      (List.Mem e (:edges after)) (= (fired-dep-of (:id c) e) true)
      (< (:epoch selected) (:epoch out)))
  (intros hg mc dirty hf safe eq mo io me fired)
  (have id (= (:id selected) (:id c))) (exact (tbl-find-id CompRow comp-id (:id c) selected _ hf))
  (have k := (dispatch-epoch-kept-cancel-pred (:id c) (:epoch c) w c (dispatch-epoch-kept-start w c hg mc dirty)))
  (rw [← id] at k)
  (have refresh := (dispatch-epoch-refresh _ selected (:epoch c) (comp-facts-cancel-pred w c hg) (tbl-find-mem CompRow comp-id _ _ _ hf) k))
  (have initial (= (z59-watch (:id c) (:epoch selected) (dispatch-raw w c)) true))
  (simp only [dispatch-raw hf])
  (rw [← id])
  (exact (z59-selected-watch (cancel-pred w c) selected refresh))
  (have final := (z59-watch-rule-r (:id c) (:epoch selected) _ (z59-watch-cancel-losers (:id c) (:epoch selected) w _ initial) safe))
  (rw [← eq] at final)
  (exact (z59-watch-fired _ _ after out e final mo io me fired)))

;; The row installed by either branch of dispatch-selected carries exactly
;; the epoch supplied by the post-expiry computation.
(a/theorem z59-install-stamp [w :- World, c :- CompRow, ei :- Nat]
  (= (run-find (new-run-of w c ei) (:next-id w))
     (Option.some RunRow (new-run-row (:next-id w) (:id c) (:epoch c) (+ (:next-id w) 1) ei)))
  (change (= (tbl-find run-id (:next-id w)
               (List.cons RunRow (new-run-row (:next-id w) (:id c) (:epoch c) (+ (:next-id w) 1) ei) (:runs w)))
             (Option.some RunRow (new-run-row (:next-id w) (:id c) (:epoch c) (+ (:next-id w) 1) ei))))
  (simp only [tbl-find run-id new-run-row Nat.beq_refl]))

;; At the public transition, Rule R's filter safety follows from the
;; invariant chain. The only dispatch premises are its own guard and the
;; two successful computation lookups identifying the installed run.
(a/theorem z59-world-step [w :- World, c :- CompRow, fresh :- Nat, selected :- CompRow, out :- CompRow, e :- EdgeRow]
  (=> (= (chain-to-comp-facts w) true) (= (comp-find w (:id c)) (Option.some CompRow c))
      (= (dispatchable w c fresh) true)
      (= (comp-find (cancel-pred w c) (:id c)) (Option.some CompRow selected))
      (List.Mem out (:comps (:world (world-step w (Item.dispatch-comp (:id c) fresh))))) (= (:id out) (:id c))
      (List.Mem e (:edges (:world (world-step w (Item.dispatch-comp (:id c) fresh))))) (= (fired-dep-of (:id c) e) true)
      (< (:epoch selected) (:epoch out)))
  (intros chain hc guard hf mo io me fired)
  (have p := (chain-to-comp-facts-parts w chain))
  (have rs := (step-rule-r-safe w (Item.dispatch-comp (:id c) fresh) (And.left (chain-to-i8-closed-ctx w (And.left p)))))
  (have raw-eq (= (raw w (Item.dispatch-comp (:id c) fresh)) (accept (cancel-losers w (dispatch-raw w c)))))
  (simp only [raw host-guarded-transition host-item-refused host-item Bool.false_and Bool.and_false transition t11-dispatch hc guard then-cancel-losers accept])
  (rw [raw-eq] at rs)
  (have dirty (= (Nat.beq (:done-epoch c) (:epoch c)) false))
  (simp only [dispatchable needs-run Bool.and_eq_true] at guard)
  (exact (bnot-true _ (And.left (And.left (And.right (And.right (And.right guard)))))))
  (apply (z59-committed-dispatch w c selected (:world (world-step w (Item.dispatch-comp (:id c) fresh))) out e (And.right p) (tbl-find-mem CompRow comp-id _ _ _ hc) dirty hf rs _ mo io me fired))
  (simp only [world-step raw-eq then-rule-r accept]))
