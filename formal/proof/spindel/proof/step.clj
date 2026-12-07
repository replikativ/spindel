(ns ^:ansatz/lean spindel.proof.step
  "The theorems about spindel.step, whose definitions stay in spindel.step
  (which loads no proof)."
  (:require [ansatz.core :as a]
            [spindel.step :refer :all]
            [spindel.state :refer :all]
            [spindel.proof.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.proof.edits :refer :all]
            [spindel.reach :refer [reach-run reach-mem]]
            [spindel.proof.reach]
            [spindel.retain :refer [opt-test]]
            [spindel.proof.retain]))

(a/theorem run-tok-none [w :- World, st :- Nat]
  (=> (= (run-tok-ok w st) false) (= (tok-run w st) (Option.none RunRow)))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (rfl)
  (simp [run-tok-ok ht] at h))

(defmacro ^:private deffield-lemmas
  "For each [fn [params] row idf? & kept-fields]: <fn>-<field> lemmas (= (field (fn params r)) (field r))."
  [& specs]
  `(do
     ~@(for [[f params row & fields] specs
             field fields
             :let [nm (symbol (str f "-" (if (keyword? field) (name field) field)))
                   app (concat [f] (map first (partition 3 params)) ['r])
                   proj (fn [x] (if (keyword? field) (list field x) (list field x)))]]
         `(a/theorem ~nm [~@params ~'r :- ~row] (~'= ~(proj app) ~(proj 'r)) (~'rfl)))))

(deffield-lemmas
  [run-tick [] RunRow run-id]
  [run-arm [z :- Nat] RunRow run-id]
  [run-unres [z :- Nat] RunRow run-id]
  [run-set-act [n :- Nat] RunRow run-id]
  [run-wake [] RunRow run-id]
  [comp-add-basis [b :- Created] CompRow comp-id :pending]
  [comp-consume-adopt [site :- Nat, x :- Nat] CompRow comp-id :pending]
  [comp-inc-epoch [] CompRow comp-id :pending]
  [comp-dec-handles [] CompRow comp-id :pending]
  [comp-set-restart [] CompRow comp-id :pending]
  [comp-invalidate-row [n :- Nat] CompRow comp-id :pending]
  [source-write [v :- Nat] SourceRow source-id]
  [source-dec-handles [] SourceRow source-id]
  [task-dec-handles [] TaskRow task-id]
  [pub-dec-handles [] PubRow pub-id]
  [scope-close [] ScopeRow scope-id]
  [res-set-phase [p :- Nat] ResRow resource-id]
  [edge-set-phase [p :- Nat] EdgeRow edge-id :kind :creditor :debtor :marked]
  [edge-rearm [v :- Nat, ver :- Nat] EdgeRow edge-id :kind :creditor :debtor :marked]
  [edge-set-seen [n :- Nat] EdgeRow edge-id :kind :creditor :debtor :marked]
  [act-fill [x :- Nat, v :- RunResult] ActRow act-id])

;; ---- fire preserves well-formed

(a/theorem well-formed-resume [w :- World, a :- ActRow]
  (=> (= (well-formed w) true) (= (well-formed (resume w a)) true))
  (intro h)
  (exact (well-formed-run-upd (drop-act w (:id a)) (:run a) run-wake run-wake-run-id
           (well-formed-drop-act w (:id a) h))))

(a/theorem well-formed-fill-slot [w :- World, a :- ActRow, x :- Nat, v :- RunResult]
  (=> (= (well-formed w) true) (= (well-formed (fill-slot w a x v)) true))
  (intro h)
  (cases hm (act-ready (act-fill x v a)))
  (simp only [fill-slot hm]) (exact (well-formed-act-upd w (:id a) (act-fill x v) (act-fill-act-id x v) h))
  (simp only [fill-slot hm]) (exact (well-formed-resume w a h)))

(a/theorem well-formed-edge-set-phase [w :- World, x :- Nat, p :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (edge-upd w x (edge-set-phase p))) true))
  (exact (well-formed-edge-upd w x (edge-set-phase p) (edge-set-phase-edge-id p) (edge-set-phase-kind p)
           (edge-set-phase-creditor p) (edge-set-phase-debtor p) (edge-set-phase-marked p))))

(a/theorem well-formed-invalidate [w :- World, e :- EdgeRow]
  (=> (= (well-formed w) true) (= (well-formed (invalidate w e)) true))
  (intro h)
  (exact (well-formed-comp-upd (edge-upd w (:id e) (edge-set-phase ph-fired)) (:creditor e) comp-inc-epoch
           comp-inc-epoch-comp-id comp-inc-epoch-pending (well-formed-edge-set-phase w (:id e) ph-fired h))))

(a/theorem well-formed-dep-consumed [w :- World, e :- EdgeRow]
  (=> (= (well-formed w) true) (= (well-formed (dep-consumed w e)) true))
  (intro h)
  (cases hf (deb-final w (:debtor e)))
  (simp only [dep-consumed hf])
  (exact (well-formed-edge-upd w (:id e) (edge-rearm (deb-value w (:debtor e)) (deb-version w (:debtor e)))
           (edge-rearm-edge-id _ _) (edge-rearm-kind _ _) (edge-rearm-creditor _ _)
           (edge-rearm-debtor _ _) (edge-rearm-marked _ _) h))
  (simp only [dep-consumed hf]) (exact (well-formed-remove-edge w (:id e) h)))

;; the edit leaves the activation and run tables alone
(a/theorem dep-consumed-acts [w :- World, e :- EdgeRow] (= (:acts (dep-consumed w e)) (:acts w))
  (cases hf (deb-final w (:debtor e)))
  (simp only [dep-consumed hf edge-upd set-edges])
  (simp only [dep-consumed hf remove-edge])
  (cases ho (edge-find w (:id e))) (case' [some x]) (case' [none])
  (simp only [ho])
  (cases hm (:marked x))
  (all_goals (simp only [ho hm comp-upd edge-del set-comps set-edges])))
(a/theorem dep-consumed-runs [w :- World, e :- EdgeRow] (= (:runs (dep-consumed w e)) (:runs w))
  (cases hf (deb-final w (:debtor e)))
  (simp only [dep-consumed hf edge-upd set-edges])
  (simp only [dep-consumed hf remove-edge])
  (cases ho (edge-find w (:id e))) (case' [some x]) (case' [none])
  (simp only [ho])
  (cases hm (:marked x))
  (all_goals (simp only [ho hm comp-upd edge-del set-comps set-edges])))

(a/theorem well-formed-fire-dep [w :- World, e :- EdgeRow]
  (=> (= (well-formed w) true) (= (well-formed (fire-dep w e)) true))
  (intro h)
  (cases ha (act-with-member (:id e) (:acts w))) (case' [some a]) (case' [none])
  (simp only [fire-dep ha]) (exact (well-formed-invalidate w e h))
  (cases hc (Bool.and (run-current-of w (:run a) (:creditor e)) (deb-avail w (:debtor e))))
  (simp only [fire-dep ha hc]) (exact (well-formed-invalidate w e h))
  (simp only [fire-dep ha hc deliver-dep])
  (exact (well-formed-fill-slot _ a _ _ (well-formed-dep-consumed w e h))))

(a/theorem well-formed-fire-wait-act [res :- RunResult, w :- World, e :- EdgeRow]
  (=> (= (well-formed w) true) (= (well-formed (fire-wait-act res w e)) true))
  (intro h)
  (cases ha (act-find w (:creditor e))) (case' [some a]) (case' [none])
  (simp only [fire-wait-act ha]) (exact (well-formed-edge-set-phase w (:id e) ph-fired h))
  (cases hc (run-current w (:run a)))
  (simp only [fire-wait-act ha hc]) (exact (well-formed-edge-set-phase w (:id e) ph-fired h))
  (simp only [fire-wait-act ha hc]) (exact (well-formed-fill-slot _ a _ _ (well-formed-edge-set-phase w (:id e) ph-fired h))))

(a/theorem well-formed-fire-wait [res :- RunResult, w :- World, e :- EdgeRow]
  (=> (= (well-formed w) true) (= (well-formed (fire-wait res w e)) true))
  (intro h)
  (cases hc (Nat.beq (:creditor e) 0))
  (simp only [fire-wait hc]) (exact (well-formed-fire-wait-act res w e h))
  (simp only [fire-wait hc]) (exact (well-formed-remove-edge w (:id e) h)))

(a/theorem well-formed-fire-observe [w :- World, e :- EdgeRow]
  (=> (= (well-formed w) true) (= (well-formed (fire-observe w e)) true))
  (intro h)
  (cases hs (observe-new e (deb-version w (:debtor e))))
  (simp only [fire-observe hs]) (exact h)
  (simp only [fire-observe hs])
  (exact (well-formed-edge-upd w (:id e) (edge-set-seen (deb-version w (:debtor e)))
           (edge-set-seen-edge-id _) (edge-set-seen-kind _) (edge-set-seen-creditor _)
           (edge-set-seen-debtor _) (edge-set-seen-marked _) h)))

(a/theorem well-formed-fire-edge [res :- RunResult, w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (fire-edge res w x)) true))
  (intro h)
  (cases hf (edge-find w x)) (case' [some e]) (case' [none])
  (simp only [fire-edge hf]) (exact h)
  (cases hp (Nat.beq (:phase e) ph-armed))
  (simp only [fire-edge hf hp]) (exact h)
  (cases hk1 (Nat.beq (:kind e) ek-dep))
  (cases hk2 (Nat.beq (:kind e) ek-wait))
  (cases hk3 (Nat.beq (:kind e) ek-observe))
  (simp only [fire-edge hf hp hk1 hk2 hk3 fire-savepoint-todo]) (exact h)
  (simp only [fire-edge hf hp hk1 hk2 hk3]) (exact (well-formed-fire-observe w e h))
  (simp only [fire-edge hf hp hk1 hk2]) (exact (well-formed-fire-wait res w e h))
  (simp only [fire-edge hf hp hk1]) (exact (well-formed-fire-dep w e h)))

(a/theorem well-formed-record-basis [w :- World, r :- RunRow, id :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (record-basis w r id)) true))
  (intro h)
  (cases hc (in-comp w r))
  (simp only [record-basis hc]) (exact h)
  (simp only [record-basis hc])
  (exact (well-formed-comp-upd w (:of r) (comp-add-basis (Created.mk id (:effect-index r)))
           (comp-add-basis-comp-id _) (comp-add-basis-pending _) h)))

(a/theorem well-formed-t1-create-nonstream-top [w :- World, scope :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t1-create-nonstream-top w scope kind v fresh))) true))
  (intro h)
  (cases hg (Bool.and (Bool.and (Nat.beq fresh (:next-id w)) (source-kind-ok kind)) (scope-open-at w scope)))
  (simp only [t1-create-nonstream-top hg refuse]) (exact h)
  (simp only [t1-create-nonstream-top hg accept])
  (exact (well-formed-source-ins-fresh w (new-source (:next-id w) scope kind v) (rfl) h)))

(a/theorem t1-create-nonstream-top-refuse [w :- World, scope :- Nat, kind :- Nat, v :- Nat, fresh :- Nat]
  (=> (= (:accepted (t1-create-nonstream-top w scope kind v fresh)) false)
      (= (:world (t1-create-nonstream-top w scope kind v fresh)) w))
  (intro ha)
  (cases hg (Bool.and (Bool.and (Nat.beq fresh (:next-id w)) (source-kind-ok kind)) (scope-open-at w scope)))
  (simp only [t1-create-nonstream-top hg refuse])
  (simp [t1-create-nonstream-top hg accept] at ha))

(a/theorem well-formed-write-raw [w :- World, x :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (write-raw w x v)) true))
  (intro h)
  (simp only [write-raw])
  (exact (well-formed-nat-fold mark-edge well-formed-mark-edge (mark-targets (dirty-set w x) (:edges w)) _
           (well-formed-nat-fold (fire-edge (RunResult.mk res-ok v)) (well-formed-fire-edge (RunResult.mk res-ok v))
             (edges-onto x (:edges w)) _
             (well-formed-source-upd w x (source-write v) (source-write-source-id v) h)))))

(a/theorem well-formed-t2-write [w :- World, x :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t2-write w x v))) true))
  (intro h)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t2-write hs refuse]) (exact h)
  (cases hg (writable s))
  (simp only [t2-write hs hg refuse]) (exact h)
  (simp only [t2-write hs hg accept]) (exact (well-formed-write-raw w x v h)))

(a/theorem t2-write-refuse [w :- World, x :- Nat, v :- Nat]
  (=> (= (:accepted (t2-write w x v)) false) (= (:world (t2-write w x v)) w))
  (intro ha)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t2-write hs refuse])
  (cases hg (writable s))
  (simp only [t2-write hs hg refuse])
  (simp [t2-write hs hg accept] at ha))
;; The rule as theorems (they are true also when k itself is the restart code): a run that holds a
;; finalizer entry, or a resource, gets `cont-restart`; so a cont other than restart needs neither.
(a/theorem track-cont-restart-with-finalizer [r :- RunRow, k :- Nat]
  (=> (= (fins-empty (:finalizers r)) false) (= (track-cont r k) cont-restart))
  (intro h)
  (simp only [track-cont h Bool.false_and]))

(a/theorem track-cont-restart-with-resource [r :- RunRow, k :- Nat]
  (=> (= (nats-empty (:resources r)) false) (= (track-cont r k) cont-restart))
  (intro h)
  (simp only [track-cont h Bool.and_false]))

(a/theorem track-cont-reentrant-needs-no-finalizer [r :- RunRow, k :- Nat]
  (=> (Not (= (track-cont r k) cont-restart))
      (And (= (fins-empty (:finalizers r)) true) (= (nats-empty (:resources r)) true)))
  (intro hne)
  (cases hf (fins-empty (:finalizers r)))
  (case [false] (exact (absurd (track-cont-restart-with-finalizer r k hf) hne)))
  (case [true]
    (cases hz (nats-empty (:resources r)))
    (case [false] (exact (absurd (track-cont-restart-with-resource r k hz) hne)))
    (case [true] (exact (And.intro (rfl) (rfl))))))

(deffield-lemmas
  [edge-reread [c :- Nat, s :- SourceRow] EdgeRow edge-id :kind :creditor :debtor :marked])

(a/theorem track-edge-ok [w :- World, r :- RunRow, x :- Nat, s :- SourceRow, k :- Nat]
  (=> (= (comp-has w (:of r)) true) (= (source-find w x) (Option.some SourceRow s))
      (= (edge-ok-in w (track-edge r x s k)) true))
  (intros hc hs)
  (have hx (= (tbl-has source-id x (:sources w)) true))
  (exact (tbl-find-has SourceRow source-id x s (:sources w) hs))
  (simp only [comp-has] at hc)
  (simp [edge-ok-in edge-ok cred-ok deb-ok track-edge hc hx]))

(a/theorem well-formed-track-fin [s :- SourceRow, y :- Nat, w :- World]
  (=> (= (well-formed w) true) (= (well-formed (track-fin s y w)) true))
  (intro h)
  (cases ho (:open s))
  (case [true] (simp only [track-fin ho]) (exact h))
  (case [false] (simp only [track-fin ho]) (exact (well-formed-remove-edge w y h))))

(a/theorem well-formed-track-raw [w :- World, r :- RunRow, x :- Nat, s :- SourceRow, k :- Nat]
  (=> (= (comp-has w (:of r)) true) (= (source-find w x) (Option.some SourceRow s))
      (= (well-formed w) true) (= (well-formed (track-raw w r x s k)) true))
  (intros hc hs h)
  (have h2 (= (well-formed (match (site-edge (:edges w) (:of r) (:effect-index r) x)
                             none (track-new w r x s k)
                             (some e) (comp-upd (track-fin s (:id e) (edge-upd w (:id e) (edge-reread (track-cont r k) s)))
                                                (:of r) (comp-consume-adopt (:effect-index r) x)))) true))
  (cases he (site-edge (:edges w) (:of r) (:effect-index r) x)) (case' [some e]) (case' [none])
  (simp only [track-new])
  (exact (well-formed-comp-upd _ (:of r) (comp-consume-adopt (:effect-index r) x)
           (comp-consume-adopt-comp-id _ _) (comp-consume-adopt-pending _ _)
           (well-formed-track-fin s (:next-id w) _ (well-formed-insert-edge-fresh w (track-edge r x s k) (track-edge-ok w r x s k hc hs) h))))
  (exact (well-formed-comp-upd _ (:of r) (comp-consume-adopt (:effect-index r) x)
           (comp-consume-adopt-comp-id _ _) (comp-consume-adopt-pending _ _)
           (well-formed-track-fin s (:id e) _
             (well-formed-edge-upd w (:id e) (edge-reread (track-cont r k) s) (edge-reread-edge-id _ _) (edge-reread-kind _ _)
               (edge-reread-creditor _ _) (edge-reread-debtor _ _) (edge-reread-marked _ _) h))))
  (simp only [track-raw])
  (exact (well-formed-run-upd _ (:id r) run-tick run-tick-run-id h2)))

(a/theorem well-formed-t7-track [w :- World, st :- Nat, x :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t7-track w st x k fresh))) true))
  (intro h)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t7-track ht refuse]) (exact h)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t7-track ht hs refuse]) (exact h)
  (cases hk (trackable s))
  (simp only [t7-track ht hs hk refuse]) (exact h)
  (cases hc (comp-has w (:of r)))
  (cases hta (task-has w (:of r)))
  (simp only [t7-track ht hs hk hc hta refuse]) (exact h)
  (simp only [t7-track ht hs hk hc hta accept]) (exact (well-formed-run-upd w (:id r) run-tick run-tick-run-id h))
  (cases hf (track-deliverable w r x fresh))
  (simp only [t7-track ht hs hk hc hf refuse]) (exact h)
  (simp only [t7-track ht hs hk hc hf accept]) (exact (well-formed-track-raw w r x s k hc hs h)))

(a/theorem t7-track-refuse [w :- World, st :- Nat, x :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (:accepted (t7-track w st x k fresh)) false) (= (:world (t7-track w st x k fresh)) w))
  (intro ha)
  (cases ht (tok-run w st)) (case' [some r]) (case' [none])
  (simp only [t7-track ht refuse])
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp only [t7-track ht hs refuse])
  (cases hk (trackable s))
  (simp only [t7-track ht hs hk refuse])
  (cases hc (comp-has w (:of r)))
  (cases hta (task-has w (:of r)))
  (simp only [t7-track ht hs hk hc hta refuse])
  (simp [t7-track ht hs hk hc hta accept] at ha)
  (cases hf (track-deliverable w r x fresh))
  (simp only [t7-track ht hs hk hc hf refuse])
  (simp [t7-track ht hs hk hc hf accept] at ha))

(a/theorem t7-track-l4 [w :- World, st :- Nat, x :- Nat, k :- Nat, fresh :- Nat]
  (=> (= (run-tok-ok w st) false) (= (:world (t7-track w st x k fresh)) w))
  (intro hf)
  (simp only [t7-track (run-tok-none w st hf) refuse]))

;; ---- T7: the cont of the edge it writes (§2 re-entrant sites, as a postcondition of the raw
;; transition). `track-raw` writes one edge: a fresh one with the next id, or the site's existing
;; edge re-read in place (`track-edge-id`). If that edge is in the resulting world (a read of a
;; closed source consumes it in the same commit, Z#48), its cont is `track-cont r k`, r being the
;; run as it is in the input world. `t7-track-reentrant-needs-no-finalizer` is the statement for an
;; accepted T7 of a computation's run (a task's run writes no edge). It is about the world before
;; Rule R, and it is a postcondition of this transition, not an invariant of later worlds.
(a/theorem track-edge-cont [r :- RunRow, x :- Nat, s :- SourceRow, k :- Nat]
  (= (:cont (track-edge r x s k)) (track-cont r k)) (rfl))

(a/theorem edge-reread-cont [c :- Nat, s :- SourceRow, e :- EdgeRow]
  (= (:cont (edge-reread c s e)) c) (rfl))

(a/theorem tbl-find-del-self [A :- Type, idf :- (=> A Nat), x :- Nat, xs :- (List A)]
  (= (tbl-find idf x (tbl-del idf x xs)) (Option.none A))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-find tbl-del])
  (cases hx (Nat.beq (idf h) x))
  (all_goals (simp [tbl-find tbl-del hx ih])))

(a/theorem edge-find-remove-edge-self [w :- World, y :- Nat]
  (= (edge-find (remove-edge w y) y) (Option.none EdgeRow))
  (cases hf (edge-find w y))
  (case [none] (simp only [remove-edge hf]))
  (case [some e]
    (cases hm (:marked e))
    (case [false] (simp only [remove-edge hf hm])
      (simp only [edge-find edge-del set-edges])
      (exact (tbl-find-del-self EdgeRow edge-id y (:edges w))))
    (case [true] (simp only [remove-edge hf hm])
      (simp only [edge-find comp-upd set-comps edge-del set-edges])
      (exact (tbl-find-del-self EdgeRow edge-id y (:edges w))))))

(a/theorem tbl-find-upd-self-cont [f :- (=> EdgeRow EdgeRow), c :- Nat, x :- Nat, e :- EdgeRow, xs :- (List EdgeRow)]
  (=> (forall [q :- EdgeRow] (= (edge-id (f q)) (edge-id q)))
      (forall [q :- EdgeRow] (= (:cont (f q)) c))
      (= (tbl-find edge-id x (tbl-upd edge-id x f xs)) (Option.some EdgeRow e))
      (= (:cont e) c))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intros hid hc hf) (simp [tbl-find tbl-upd] at hf)
  (intros hid hc hf)
  (cases hx (Nat.beq (edge-id h) x))
  (case [false] (simp only [tbl-upd hx tbl-find] at hf) (exact (ih hid hc hf)))
  (case [true]
    (have hx2 (= (Nat.beq (edge-id (f h)) x) true)) (rw [(hid h)]) (exact hx)
    (simp only [tbl-upd hx tbl-find hx2 Option.some.injEq] at hf)
    (rw [← hf]) (exact (hc h))))

(a/theorem track-raw-new-edge-cont [w :- World, r :- RunRow, x :- Nat, s :- SourceRow, k :- Nat, e :- EdgeRow]
  (=> (= (site-edge (:edges w) (:of r) (:effect-index r) x) (Option.none EdgeRow))
      (= (edge-find (track-raw w r x s k) (:next-id w)) (Option.some EdgeRow e))
      (= (:cont e) (track-cont r k)))
  (intros hs hf)
  (have frame (= (edge-find (track-raw w r x s k) (:next-id w))
                 (edge-find (track-fin s (:next-id w) (insert-edge-fresh w (track-edge r x s k))) (:next-id w))))
  (simp only [track-raw hs track-new edge-find run-upd set-runs comp-upd set-comps])
  (rw [frame] at hf)
  (cases ho (:open s))
  (case [false]
    (simp only [track-fin ho] at hf)
    (rw [(edge-find-remove-edge-self (insert-edge-fresh w (track-edge r x s k)) (:next-id w))] at hf)
    (simp at hf))
  (case [true]
    (simp only [track-fin ho insert-edge-fresh insert-edge edge-ins bump set-next-id set-edges tbl-ins
                edge-find tbl-find edge-id edge-set-marked edge-set-id Nat.beq_refl Option.some.injEq track-edge] at hf)
    (rw [← hf])))

(a/theorem track-raw-reused-edge-cont [w :- World, r :- RunRow, x :- Nat, s :- SourceRow, k :- Nat, e0 :- EdgeRow, e :- EdgeRow]
  (=> (= (site-edge (:edges w) (:of r) (:effect-index r) x) (Option.some EdgeRow e0))
      (= (edge-find (track-raw w r x s k) (:id e0)) (Option.some EdgeRow e))
      (= (:cont e) (track-cont r k)))
  (intros hs hf)
  (have frame (= (edge-find (track-raw w r x s k) (:id e0))
                 (edge-find (track-fin s (:id e0) (edge-upd w (:id e0) (edge-reread (track-cont r k) s))) (:id e0))))
  (simp only [track-raw hs edge-find run-upd set-runs comp-upd set-comps])
  (rw [frame] at hf)
  (cases ho (:open s))
  (case [false]
    (simp only [track-fin ho] at hf)
    (rw [(edge-find-remove-edge-self (edge-upd w (:id e0) (edge-reread (track-cont r k) s)) (:id e0))] at hf)
    (simp at hf))
  (case [true]
    (simp only [track-fin ho edge-find edge-upd set-edges] at hf)
    (exact (tbl-find-upd-self-cont (edge-reread (track-cont r k) s) (track-cont r k) (:id e0) e (:edges w)
             (edge-reread-edge-id (track-cont r k) s) (edge-reread-cont (track-cont r k) s) hf))))

(a/theorem track-raw-edge-cont [w :- World, r :- RunRow, x :- Nat, s :- SourceRow, k :- Nat, e :- EdgeRow]
  (=> (= (edge-find (track-raw w r x s k) (track-edge-id w r x)) (Option.some EdgeRow e))
      (= (:cont e) (track-cont r k)))
  (intro hf)
  (cases hs (site-edge (:edges w) (:of r) (:effect-index r) x))
  (case [none] (simp only [track-edge-id hs] at hf) (exact (track-raw-new-edge-cont w r x s k e hs hf)))
  (case [some e0] (simp only [track-edge-id hs] at hf) (exact (track-raw-reused-edge-cont w r x s k e0 e hs hf))))

(a/theorem t7-track-reentrant-needs-no-finalizer [w :- World, st :- Nat, x :- Nat, k :- Nat, fresh :- Nat, r :- RunRow, e :- EdgeRow]
  (=> (= (tok-run w st) (Option.some RunRow r)) (= (comp-has w (:of r)) true)
      (= (:accepted (t7-track w st x k fresh)) true)
      (= (edge-find (:world (t7-track w st x k fresh)) (track-edge-id w r x)) (Option.some EdgeRow e))
      (Not (= (:cont e) cont-restart))
      (And (= (fins-empty (:finalizers r)) true) (= (nats-empty (:resources r)) true)))
  (intros ht hc ha hf hne)
  (apply (track-cont-reentrant-needs-no-finalizer r k))
  (intro hk0)
  (apply hne)
  (cases hs (source-find w x)) (case' [some s]) (case' [none])
  (simp [t7-track ht hs refuse] at ha)
  (cases hk (trackable s))
  (simp [t7-track ht hs hk refuse] at ha)
  (cases hg (track-deliverable w r x fresh))
  (simp [t7-track ht hs hk hc hg refuse] at ha)
  (simp only [t7-track ht hs hk hc hg accept] at hf)
  (rw [(track-raw-edge-cont w r x s k e hf)]) (exact hk0))

(a/theorem well-formed-t8-unobserve [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t8-unobserve w x))) true))
  (intro h)
  (cases hf (edge-find w x)) (case' [some e]) (case' [none])
  (simp only [t8-unobserve hf refuse]) (exact h)
  (cases hk (Nat.beq (:kind e) ek-observe))
  (simp only [t8-unobserve hf hk refuse]) (exact h)
  (simp only [t8-unobserve hf hk accept]) (exact (well-formed-remove-edge w x h)))

(a/theorem t8-unobserve-refuse [w :- World, x :- Nat]
  (=> (= (:accepted (t8-unobserve w x)) false) (= (:world (t8-unobserve w x)) w))
  (intro ha)
  (cases hf (edge-find w x)) (case' [some e]) (case' [none])
  (simp only [t8-unobserve hf refuse])
  (cases hk (Nat.beq (:kind e) ek-observe))
  (simp only [t8-unobserve hf hk refuse])
  (simp [t8-unobserve hf hk accept] at ha))

(a/theorem t9-computation-wait-live [w :- World, x :- Nat, tag :- Nat, v :- Nat, e :- EdgeRow, c :- CompRow]
  (=> (= (:accepted (t9-fire w x tag v)) true)
      (= (edge-find w x) (Option.some EdgeRow e)) (= (Nat.beq (:kind e) ek-wait) true)
      (= (comp-find w (:debtor e)) (Option.some CompRow c)) (= (comp-live c) true))
  (intros ha he hk hc)
  (cases hg (t9-fire-ok w x))
  (case [false] (simp [t9-fire hg refuse] at ha))
  (case [true]
    (simp only [t9-fire-ok he opt-test coherent-wait-fire hk hc Bool.not_true Bool.false_or Bool.and_eq_true] at hg)
    (exact (And.right hg))))

(a/theorem well-formed-t9-fire [w :- World, x :- Nat, tag :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t9-fire w x tag v))) true))
  (intro h)
  (cases hg (t9-fire-ok w x))
  (simp only [t9-fire hg refuse]) (exact h)
  (simp only [t9-fire hg accept]) (exact (well-formed-fire-edge (RunResult.mk tag v) w x h)))

(a/theorem t9-fire-refuse [w :- World, x :- Nat, tag :- Nat, v :- Nat]
  (=> (= (:accepted (t9-fire w x tag v)) false) (= (:world (t9-fire w x tag v)) w))
  (intro ha)
  (cases hg (t9-fire-ok w x))
  (simp only [t9-fire hg refuse])
  (simp [t9-fire hg accept] at ha))

(a/theorem t9-fire-l4 [w :- World, x :- Nat, tag :- Nat, v :- Nat]
  (=> (= (fire-tok-ok w x) false) (= (:world (t9-fire w x tag v)) w))
  (intro hg) (simp only [t9-fire t9-fire-ok hg Bool.false_and refuse]))
(a/theorem well-formed-ack-raw [w :- World, z :- Nat, owner :- Nat]
  (=> (= (tbl-all (no-debtor z) (:edges w)) true) (= (well-formed w) true) (= (well-formed (ack-raw w z owner)) true))
  (intros hu h)
  (simp only [ack-raw])
  (exact (well-formed-cleanup-upd _ owner (cleanup-drop z)
           (well-formed-run-upd _ owner (run-unres z) (run-unres-run-id z) (well-formed-resource-del w z hu h)))))

(a/theorem res-tok-none [w :- World, z :- Nat]
  (=> (= (res-tok-ok w z) false) (= (resource-find w z) (Option.none ResRow)))
  (intro hg)
  (cases hf (resource-find w z)) (case' [some zr]) (case' [none])
  (rfl)
  (have hh (= (tbl-has resource-id z (:res w)) true))
  (exact (tbl-find-has ResRow resource-id z zr (:res w) hf))
  (simp [res-tok-ok resource-has hh] at hg))

(a/theorem well-formed-arm-raw [w :- World, r :- RunRow, kind :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (arm-raw w r kind)) true))
  (intro h)
  (simp only [arm-raw])
  (exact (well-formed-run-upd _ (:id r) (run-arm (:next-id w)) (run-arm-run-id _)
           (well-formed-resource-ins-fresh w (ResRow.mk (:next-id w) (:id r) kind (:effect-index r) rp-armed) (rfl) h))))

;; an updated row is in the updated table
(a/theorem tbl-upd-mem-self [A :- Type, idf :- (=> A Nat), f :- (=> A A), r :- A, xs :- (List A)]
  (=> (List.Mem r xs) (List.Mem (f r) (tbl-upd idf (idf r) f xs)))
  (intro hm)
  (induction hm)
  (case' [tail b t hm2 ih])
  (case' [head t])
  (simp only [tbl-upd Nat.beq_refl])
  (exact (List.Mem.head _))
  (cases hx (Nat.beq (idf b) (idf r)))
  (simp only [tbl-upd hx]) (exact (List.Mem.tail _ ih))
  (simp only [tbl-upd hx]) (exact (List.Mem.tail _ ih)))

;; the armed run row is a row of the armed world
(a/theorem arm-raw-mem [w :- World, r :- RunRow, kind :- Nat]
  (=> (List.Mem r (:runs w)) (List.Mem (run-arm (:next-id w) r) (:runs (arm-raw w r kind))))
  (intro hm)
  (exact (tbl-upd-mem-self RunRow run-id (run-arm (:next-id w)) r (:runs w) hm)))

(a/theorem well-formed-t18-resource-fire [w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t18-resource-fire w z tag v))) true))
  (intro h)
  (cases hf (resource-find w z)) (case' [some zr]) (case' [none])
  (simp only [t18-resource-fire hf refuse]) (exact h)
  (cases hp (Nat.beq (:phase zr) rp-armed))
  (simp only [t18-resource-fire hf hp refuse]) (exact h)
  (simp only [t18-resource-fire hf hp accept])
  (exact (well-formed-nat-fold (fire-edge (RunResult.mk tag v)) (well-formed-fire-edge (RunResult.mk tag v)) (waits-on z (:edges w)) _
           (well-formed-resource-upd w z (res-set-phase rp-fired) (res-set-phase-resource-id rp-fired) h))))

(a/theorem t18-resource-fire-refuse [w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (:accepted (t18-resource-fire w z tag v)) false) (= (:world (t18-resource-fire w z tag v)) w))
  (intro ha)
  (cases hf (resource-find w z)) (case' [some zr]) (case' [none])
  (simp only [t18-resource-fire hf refuse])
  (cases hp (Nat.beq (:phase zr) rp-armed))
  (simp only [t18-resource-fire hf hp refuse])
  (simp [t18-resource-fire hf hp accept] at ha))

(a/theorem t18-resource-fire-l4 [w :- World, z :- Nat, tag :- Nat, v :- Nat]
  (=> (= (res-tok-ok w z) false) (= (:world (t18-resource-fire w z tag v)) w))
  (intro hg) (simp only [t18-resource-fire (res-tok-none w z hg) refuse]))

(defmacro ^:private defdrop-lemmas
  "inv and refusal lemmas for one level of the T19 lookup chain."
  [f find row upd dec inv-lemma inv-args next-f next-inv next-refuse]
  (let [inv (symbol (str "well-formed-" f)) ref (symbol (str f "-refuse"))]
    `(do
       (a/theorem ~inv [~'w :- ~'World, ~'x :- ~'Nat]
         (~'=> (~'= (~'well-formed ~'w) true) (~'= (~'well-formed (:world (~f ~'w ~'x))) true))
         (~'intro ~'h)
         (~'cases ~'hc (~find ~'w ~'x)) (~'case' [~'some ~'c]) (~'case' [~'none])
         ~@(if next-f
             [`(~'simp ~'only [~f ~'hc]) `(~'exact (~next-inv ~'w ~'x ~'h))]
             [`(~'simp ~'only [~f ~'hc ~'refuse]) `(~'exact ~'h)])
         (~'cases ~'hn (~'Nat.blt 0 (:handles ~'c)))
         (~'simp ~'only [~f ~'hc ~'hn ~'refuse]) (~'exact ~'h)
         (~'simp ~'only [~f ~'hc ~'hn ~'accept])
         (~'exact (~inv-lemma ~'w ~'x ~dec ~@inv-args ~'h)))
       (a/theorem ~ref [~'w :- ~'World, ~'x :- ~'Nat]
         (~'=> (~'= (:accepted (~f ~'w ~'x)) false) (~'= (:world (~f ~'w ~'x)) ~'w))
         (~'intro ~'ha)
         (~'cases ~'hc (~find ~'w ~'x)) (~'case' [~'some ~'c]) (~'case' [~'none])
         ~@(if next-f
             [`(~'simp ~'only [~f ~'hc] ~'at ~'ha) `(~'simp ~'only [~f ~'hc]) `(~'exact (~next-refuse ~'w ~'x ~'ha))]
             [`(~'simp ~'only [~f ~'hc ~'refuse])])
         (~'cases ~'hn (~'Nat.blt 0 (:handles ~'c)))
         (~'simp ~'only [~f ~'hc ~'hn ~'refuse])
         (~'simp [~f ~'hc ~'hn ~'accept] ~'at ~'ha)))))

(defdrop-lemmas drop-router-handle router-find RouterRow router-upd router-dec-handles well-formed-router-upd []
  nil nil nil)
(defdrop-lemmas drop-pub-handle pub-find PubRow pub-upd pub-dec-handles well-formed-pub-upd [pub-dec-handles-pub-id]
  drop-router-handle well-formed-drop-router-handle drop-router-handle-refuse)
(defdrop-lemmas drop-source-handle source-find SourceRow source-upd source-dec-handles well-formed-source-upd
  [source-dec-handles-source-id] drop-pub-handle well-formed-drop-pub-handle drop-pub-handle-refuse)
(defdrop-lemmas drop-task-handle task-find TaskRow task-upd task-dec-handles well-formed-task-upd
  [task-dec-handles-task-id] drop-source-handle well-formed-drop-source-handle drop-source-handle-refuse)
(defdrop-lemmas t19-handle-drop comp-find CompRow comp-upd comp-dec-handles well-formed-comp-upd
  [comp-dec-handles-comp-id comp-dec-handles-pending] drop-task-handle well-formed-drop-task-handle drop-task-handle-refuse)

(a/theorem well-formed-t19 [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t19-handle-drop w x))) true))
  (exact (well-formed-t19-handle-drop w x)))
(a/theorem t19-refuse [w :- World, x :- Nat]
  (=> (= (:accepted (t19-handle-drop w x)) false) (= (:world (t19-handle-drop w x)) w))
  (exact (t19-handle-drop-refuse w x)))

;; root while count > 0: membership in pins is a positive count
(a/theorem pin-count-pos [x :- Nat, ps :- (List Nat)]
  (= (nat-mem x ps) (Nat.blt 0 (pin-count x ps)))
  (induction ps)
  (case' [cons h t ih])
  (case' [nil])
  (simp [nat-mem pin-count tbl-count])
  (cases hb (Nat.beq h x))
  (all_goals (simp_all [nat-mem pin-count nat-eq-to tbl-count beq-comm])))

(a/theorem well-formed-t20-pin [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t20-pin w x))) true))
  (intro h)
  (cases hg (pin-target w x))
  (simp only [t20-pin hg refuse]) (exact h)
  (simp only [t20-pin hg accept]) (exact (well-formed-set-pins w (List.cons Nat x (:pins w)) h)))

(a/theorem t20-pin-refuse [w :- World, x :- Nat]
  (=> (= (:accepted (t20-pin w x)) false) (= (:world (t20-pin w x)) w))
  (intro ha)
  (cases hg (pin-target w x))
  (simp only [t20-pin hg refuse])
  (simp [t20-pin hg accept] at ha))

(a/theorem well-formed-t20-unpin [w :- World, x :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t20-unpin w x))) true))
  (intro h)
  (cases hm (nat-mem x (:pins w)))
  (simp only [t20-unpin hm refuse]) (exact h)
  (simp only [t20-unpin hm accept]) (exact (well-formed-set-pins w (nat-del1 x (:pins w)) h)))

(a/theorem t20-unpin-refuse [w :- World, x :- Nat]
  (=> (= (:accepted (t20-unpin w x)) false) (= (:world (t20-unpin w x)) w))
  (intro ha)
  (cases hm (nat-mem x (:pins w)))
  (simp only [t20-unpin hm refuse])
  (simp [t20-unpin hm accept] at ha))
