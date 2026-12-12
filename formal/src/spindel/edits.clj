(ns ^:ansatz/lean spindel.edits
  "Primitive table edits and their first invariant lemmas (spec v1.5).

  - Exact pending (§2, X#1): `C.pending = #{existing e | e.creditor = C ∧ e.marked}`.
    `pending-exact` checks it over all computations. The edge edits `mark-edge`,
    `unmark-edge`, `remove-edge` and `insert-edge` adjust the creditor's `pending` in the
    same edit and preserve `pending-exact` given unique edge ids. Every other table edit
    preserves it by a frame lemma (it reads only `comps`' ids/pending and `edges`'
    creditor/marked).
  - I2 sample (§6): `edges-ref-ok` — every edge's creditor and debtor exist; a `dep`
    edge's creditor is a computation, a `wait`/`savepoint` edge's an activation, an
    `observe` edge's the host, and a `wait` edge with creditor 0 is a host wait (T22,
    Z#27). The debtor is a computation, task or source, or, for a wait edge only, a resource
    (Z#6); so resource edits are no longer frames: `resource-upd-edges-ref-ok` (ids kept),
    `resource-ins-edges-ref-ok`, and `resource-del-edges-ref-ok` / `well-formed-resource-del` need
    `tbl-all (no-debtor z) edges` (the T15 token).
  - Id uniqueness over the global id space: `ids-unique` (no id twice in `all-ids`) and
    `ids-below` (every id is in 1 .. next-id-1, next-id >= 1). Inserting a row whose id is
    `next-id` and bumping the allocator preserves both."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]))

;; Reading map
;;
;;   well-formed w          the base invariant: pending-exact, edges-ref-ok and ids-ok
;;   <row>-upd, -ins, -del  the primitive edits of one table (run-upd, edge-ins, act-del, ...)
;;   mark-edge, unmark-edge, remove-edge, insert-edge
;;                          the four edge edits; they adjust the creditor's pending count
;;   pending-exact-<edit>, edges-ref-ok-<edit>, <edit>-ids-ok
;;                          the edit keeps one conjunct
;;   well-formed-<edit>     the edit keeps all three, under the premise it needs (an id kept, a fresh
;;                          id, no edge naming the deleted row)
;;   drop-cred-edges, nat-fold
;;                          composite edits: every edge of one creditor; an edit folded over ids
;;
;; Every later proof is built on the well-formed-<edit> lemmas: a part of the top invariant has one
;; lemma `<part>-<edit>` per lemma here (pres/part.clj).

;; ---------------------------------------------------------------------------
;; Row updates

(a/defn edge-set-marked [b :- Bool, e :- EdgeRow] EdgeRow
  (EdgeRow.mk (:id e) (:kind e) (:creditor e) (:debtor e) (:cont e) (:at e) (:phase e)
              b (:has-seen e) (:seen e) (:has-base e) (:base-value e) (:base-version e) (:send-code e)))

(a/defn edge-set-id [i :- Nat, e :- EdgeRow] EdgeRow
  (EdgeRow.mk i (:kind e) (:creditor e) (:debtor e) (:cont e) (:at e) (:phase e)
              (:marked e) (:has-seen e) (:seen e) (:has-base e) (:base-value e) (:base-version e) (:send-code e)))

(a/defn comp-set-pending [n :- Nat, c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c) (:epoch c) (:done-epoch c)
              n (:rank c) (:version c) (:result c) (:idle c) (:validity c) (:basis c)
              (:adopt-basis c) (:adopt-baselines c) (:handles c) (:tomb c) (:restart c)
              (:prefix-creations c) (:prefix-reads c) (:started c)))

(a/defn comp-inc-pending [c :- CompRow] CompRow (comp-set-pending (+ (:pending c) 1) c))
(a/defn comp-dec-pending [c :- CompRow] CompRow (comp-set-pending (- (:pending c) 1) c))

;; ---------------------------------------------------------------------------
;; Exact pending

;; edge e is a marked in-edge of c
(a/defn marks [c :- Nat, e :- EdgeRow] Bool (Bool.and (Nat.beq (:creditor e) c) (:marked e)))
(a/defn marked-in [c :- Nat, es :- (List EdgeRow)] Nat (tbl-count (marks c) es))
(a/defn comp-exact [es :- (List EdgeRow), c :- CompRow] Bool
  (Nat.beq (:pending c) (marked-in (:id c) es)))
(a/defn pending-exact-in [cs :- (List CompRow), es :- (List EdgeRow)] Bool
  (tbl-all (comp-exact es) cs))
(a/defn pending-exact [w :- World] Bool (pending-exact-in (:comps w) (:edges w)))

(a/defn edge-ids-nodup [w :- World] Bool (nat-nodup (tbl-ids edge-id (:edges w))))

;; Primitive edge edits. Each adjusts the creditor's pending in the same edit.
(a/defn mark-edge [w :- World, x :- Nat] World
  (match (edge-find w x)
    none w
    (some e) (if (:marked e) w
                 (comp-upd (edge-upd w x (edge-set-marked true)) (:creditor e) comp-inc-pending))))

(a/defn unmark-edge [w :- World, x :- Nat] World
  (match (edge-find w x)
    none w
    (some e) (if (:marked e)
                 (comp-upd (edge-upd w x (edge-set-marked false)) (:creditor e) comp-dec-pending)
                 w)))

(a/defn remove-edge [w :- World, x :- Nat] World
  (match (edge-find w x)
    none w
    (some e) (if (:marked e)
                 (comp-upd (edge-del w x) (:creditor e) comp-dec-pending)
                 (edge-del w x))))

;; inserted unmarked
(a/defn insert-edge [w :- World, e :- EdgeRow] World
  (edge-ins w (edge-set-marked false e)))

;; with a fresh id from the allocator
(a/defn insert-edge-fresh [w :- World, e :- EdgeRow] World
  (bump (insert-edge w (edge-set-id (:next-id w) e))))


;; ---------------------------------------------------------------------------
;; I2 sample: edge referential integrity

;; creditor: dep -> computation, observe -> host (no row), wait/savepoint -> activation;
;; a wait edge with creditor 0 is a host wait (T22, Z#27)
(a/defn cred-ok [cs :- (List CompRow), as :- (List ActRow), e :- EdgeRow] Bool
  (if (Nat.beq (:kind e) ek-dep) (tbl-has comp-id (:creditor e) cs)
      (if (host-cred e) true (tbl-has act-id (:creditor e) as))))
;; debtor: C | K | X, or Z for a wait edge (Z#6)
(a/defn deb-ok [cs :- (List CompRow), ts :- (List TaskRow), xs :- (List SourceRow), rs :- (List ResRow), e :- EdgeRow] Bool
  (Bool.or (tbl-has comp-id (:debtor e) cs)
           (Bool.or (tbl-has task-id (:debtor e) ts)
                    (Bool.or (tbl-has source-id (:debtor e) xs)
                             (Bool.and (Nat.beq (:kind e) ek-wait) (tbl-has resource-id (:debtor e) rs))))))
(a/defn edge-ok [cs :- (List CompRow), ts :- (List TaskRow), xs :- (List SourceRow),
                 as :- (List ActRow), rs :- (List ResRow), e :- EdgeRow] Bool
  (Bool.and (cred-ok cs as e) (deb-ok cs ts xs rs e)))
(a/defn edges-ref-ok-in [cs :- (List CompRow), ts :- (List TaskRow), xs :- (List SourceRow),
                         as :- (List ActRow), rs :- (List ResRow), es :- (List EdgeRow)] Bool
  (tbl-all (edge-ok cs ts xs as rs) es))
(a/defn edges-ref-ok [w :- World] Bool
  (edges-ref-ok-in (:comps w) (:tasks w) (:sources w) (:acts w) (:res w) (:edges w)))
;; the precondition for inserting e into w
(a/defn edge-ok-in [w :- World, e :- EdgeRow] Bool
  (edge-ok (:comps w) (:tasks w) (:sources w) (:acts w) (:res w) e))
;; no edge names id x as creditor or debtor
(a/defn edge-avoids [x :- Nat, e :- EdgeRow] Bool
  (Bool.and (Bool.not (Nat.beq (:creditor e) x)) (Bool.not (Nat.beq (:debtor e) x))))
(a/defn unreferenced [w :- World, x :- Nat] Bool (tbl-all (edge-avoids x) (:edges w)))


;; ---------------------------------------------------------------------------
;; Id uniqueness over the global id space

(a/defn ids-unique [w :- World] Bool (nat-nodup (all-ids w)))
;; allocator >= 1 and every id in 1 .. next-id - 1
(a/defn ids-below [w :- World] Bool
  (Bool.and (Nat.blt 0 (:next-id w)) (tbl-all (id-in-range (:next-id w)) (all-ids w))))
(a/defn ids-ok [w :- World] Bool (Bool.and (ids-unique w) (ids-below w)))

;; The sample bundle and the edge edits.
(a/defn well-formed [w :- World] Bool
  (Bool.and (pending-exact w) (Bool.and (edges-ref-ok w) (ids-ok w))))


;; ===========================================================================
;; Appended for spindel.step: more primitive edits and their lemmas
;;
;; - `tbl-filter` (filter rows), `nat-del`; `tbl-del` is a `tbl-filter` (`tbl-del-filter`).
;; - ids-ok: keeping a subset of / deleting rows of one id table (`<p>-filter-ids-ok`,
;;   `<p>-del-ids-ok`, all id tables but forks), id-preserving updates (`<p>-upd-ids-ok`),
;;   rfl frames for cleanup and pins, `remove-edge-ids-ok`.
;; - edges-ref-ok: id-preserving updates of sources/tasks/acts, `source-ins` (monotone).
;; - `drop-cred-edges w a` removes every edge whose creditor is a (and zeroes a's pending);
;;   `drop-act w a` then removes activation a.
;; - well-formed (pending-exact ∧ edges-ref-ok ∧ ids-ok), one lemma per edit: `inv-<p>-upd`,
;;   `well-formed-edge-upd` (keeps id/kind/creditor/debtor/marked), `well-formed-comp-upd` (keeps id/pending),
;;   `well-formed-run-del`, `well-formed-resource-del`, `inv-cleanup-*`, `well-formed-set-pins`, `well-formed-source-ins-fresh`,
;;   `well-formed-resource-ins-fresh`, `well-formed-remove-edge`, `well-formed-drop-cred-edges`, `well-formed-drop-act`.
;; - `nat-fold f w ids` (an edit over a list of ids) and `well-formed-nat-fold`; `tbl-find-has`.
;; ===========================================================================

(a/defn tbl-filter [A :- Type :implicit, p :- (=> A Bool), xs :- (List A)] (List A)
  (match xs nil (List.nil A)
         (cons h t) (if (p h) (List.cons A h (tbl-filter p t)) (tbl-filter p t))))

(a/defn nat-del [x :- Nat, xs :- (List Nat)] (List Nat)
  (match xs nil (List.nil Nat)
         (cons h t) (if (Nat.beq h x) (nat-del x t) (List.cons Nat h (nat-del x t)))))

(a/defn id-ne [A :- Type :implicit, idf :- (=> A Nat), x :- Nat, r :- A] Bool
  (Bool.not (Nat.beq (idf r) x)))

;; no edge has z as its debtor (the Z#6 acknowledgement precondition)
(a/defn no-debtor [z :- Nat, e :- EdgeRow] Bool (Bool.not (Nat.beq (:debtor e) z)))

;; ---- drop-cred-edges: remove every edge whose creditor is a, and zero a's pending
;; (a is an activation in every use, so no computation has that id; zeroing keeps the edit
;; exact without that fact).

(a/defn cred-ne [a :- Nat, e :- EdgeRow] Bool (Bool.not (Nat.beq (:creditor e) a)))

(a/defn drop-cred-edges [w :- World, a :- Nat] World
  (comp-upd (set-edges w (tbl-filter (cred-ne a) (:edges w))) a (comp-set-pending 0)))

;; removing an activation together with every edge it is the creditor of
(a/defn drop-act [w :- World, a :- Nat] World (act-del (drop-cred-edges w a) a))

;; ---- folds of an edit over a list of ids

(a/defn nat-fold [f :- (=> World Nat World), w :- World, xs :- (List Nat)] World
  (match xs nil w (cons h t) (nat-fold f (f w h) t)))

;; ---------------------------------------------------------------------------
;; C0 async sequences (§4.3 link/stream): rows and row updates (each keeps the row id)

;; a new link: version 0 (unrealized), open, handles 1 (the creator's position); `tail` is its
;; stream for a push link, 0 for a pull link (spindel.state docstring)
(a/defn new-link [id :- Nat, owner :- Nat, tail :- Nat] SourceRow
  (SourceRow.mk id owner sk-link 0 0 true 1 (List.nil Nat) 0 0 tail false 0))
;; a new stream: its first tail link is the next id (allocated right after it, in the same item)
(a/defn new-stream [id :- Nat, owner :- Nat, v :- Nat] SourceRow
  (SourceRow.mk id owner sk-stream v 0 true 1 (List.nil Nat) 0 0 (+ id 1) false 0))
;; demand starts the realizer task k
(a/defn link-set-rtask [k :- Nat, s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (:version s) (:open s) (:handles s) (:queue s)
                k (:next s) (:tail s) (:fail s) (:max s)))
;; a realization's row part (value and version are deliver's `source-write`): no realizer, the
;; next link n (0: the end or an error), the error flag
(a/defn link-done-row [fl :- Bool, n :- Nat, s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (:version s) (:open s) (:handles s) (:queue s)
                0 n (:tail s) fl (:max s)))
;; append: the stream's new tail t, version + 1 (as the engine)
(a/defn stream-set-tail [t :- Nat, s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (+ (:version s) 1) (:open s) (:handles s) (:queue s)
                (:rtask s) (:next s) t (:fail s) (:max s)))
