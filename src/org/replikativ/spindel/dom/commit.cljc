(ns org.replikativ.spindel.dom.commit
  "Commit-time reconciliation — the diff runs where the DOM is written.

   Why this namespace exists. Under compute-time reconciliation
   (`build-element` diffing against the committed caches and attaching
   `:deltas` to the vnode) there is an unclosable window: when a body slice
   re-executes N times before the first render pass commits — measured live:
   six builds of one container during a single settled expand, driven by the
   parent's `:await-reactive` cont re-firing per child re-completion — all N
   builds diff against the SAME baseline, each carries the same `:add`, and
   more than one distinct vnode object can reach the DOM in separate passes.
   Every dedup guard is keyed on something (object identity, address, pass)
   that some legitimate case must be allowed to pass. Worse, the staging that
   R3 introduced is last-write-wins per address, so the committed baseline can
   advance PAST what the DOM holds (silent lost updates), or aside of it.

   The correction is structural, not another guard: compute the diff AT the
   commit point, against the committed caches, and advance those caches in
   the same step as the DOM write. A stale build arriving later then diffs
   against the already-advanced baseline and collapses to its genuine
   residual — usually nothing, and when it does carry a fresh change (the
   last staggered update in a burst), exactly that change.

   This is option D/E of `.internal/effect-state-design.md`, anticipated by
   `repeat_execution_test.clj`'s unit property: \"against an ADVANCED
   baseline, the second execution is a no-op\".

   What this walk needs from a build that compute-time reconciliation did
   not: the vnode must carry its SLOT STRUCTURE (`:slots` — the classified
   `{:type :value}` vector), because `flatten-slots` destroys the `:nil`-slot
   information the reconciler needs for stable slot indices. And the diff
   must run against the ARRIVED TREE — never against staging, whose
   last-write-wins-per-address semantics are exactly the desync this
   namespace exists to remove.

   Reuses the existing machinery relocated: `cache/reconcile-attrs`,
   `cache/reconcile-children`, `sa/keyed-seq-diff` compute; `discharge`'s
   `apply-child-delta!` / `apply-seq-diff!` / `render-initial!` apply.

   Two behaviours differ deliberately from the compute-time path:

   1. Addr-equal children produce NO delta (reconcile-slot's [:single
      :single] unchanged case) — under compute-time semantics \"the child
      handles its own deltas via discharge-vnode!\"; here there are no child
      deltas, so the walk RECURSES into addr-equal children and diffs them
      against their own per-address caches.

   2. [:keyed :keyed] slot pairs are not answered from fragment build-time
      deltas (there are none); the walk computes `keyed-seq-diff` itself,
      from the committed keyed cache to the fragment's items.

   Fresh subtrees (created here via `render-initial!` inside an applied
   `:add`/`:update`/fragment delta) get their caches SEEDED from their
   vnodes, not diffed — diffing a just-created subtree against its nil cache
   would re-emit its whole mount."
  (:require [clojure.set]
            [org.replikativ.spindel.dom.core :as core]
            [org.replikativ.spindel.dom.cache :as cache]
            [org.replikativ.spindel.dom.fragment :as frag]
            [org.replikativ.spindel.dom.discharge :as disch]
            [org.replikativ.spindel.dom.foreach :as foreach]
            [org.replikativ.spindel.incremental.sequence-algebra :as sa]
            [org.replikativ.spindel.incremental.deltaable :as d]
            [org.replikativ.spindel.engine.core :as ec]
            [replikativ.logging :as log]))

;; =============================================================================
;; Mount refs as a commit effect (R5)
;; =============================================================================
;;
;; Inside a commit, `render-initial!` creates a subtree DETACHED — its
;; parent's `append-child!` / `insert-child!` / `replace-child!` runs only
;; after it returns — so a ref fired from inside it saw a node with no parent.
;; While a commit is in progress mount refs are therefore QUEUED, through the
;; discharge's `*mount-hooks*`, and `with-mount-effects` fires them once every
;; DOM write of the commit has landed (and the caches have advanced).
;;
;; Order: each created subtree contributes its refs in POST-ORDER (descendants
;; before their ancestor, siblings left to right); subtrees contribute in the
;; order the commit created them. Unmount refs (nil) are NOT queued: they fire
;; during the walk, while the departing element is still attached.
;;
;; Attachment is tracked, so a commit that throws partway still fires the refs
;; of the subtrees it DID attach, and none of the subtree that was built but
;; never attached. The queue is two vectors: `:pending` (the subtree under
;; construction) and `:attached`; every attach of a `render-initial!` result
;; calls `subtree-attached!` (the discharge through the `:attached` hook),
;; which moves `:pending` over.

(def ^:dynamic *mount-effects*
  "A volatile of `{:attached [[vnode el] ...] :pending [[vnode el] ...]}` —
   the mount refs pending for the current commit — or nil outside a commit."
  nil)

(defn- call-ref! [vnode el]
  (when-let [ref-fn (:ref vnode)]
    (try
      (ref-fn el)
      (catch #?(:clj Throwable :cljs :default) e
        (log/error ::ref-callback-error {:tag (:tag vnode) :el el :error e})))))

(defn subtree-attached!
  "Record that the subtree(s) `render-initial!` just built have been attached
   to the committed tree (or the render container). Their queued mount refs
   now fire even if the rest of the commit throws. A no-op outside
   `with-mount-effects`."
  []
  (when-let [q *mount-effects*]
    (vswap! q (fn [{:keys [attached pending]}]
                {:attached (into attached pending) :pending []}))))

(def ^:private mount-effect-hooks
  {:created (fn [vnode el]
              (when (:ref vnode)
                (vswap! *mount-effects* update :pending conj [vnode el])))
   ;; unmount refs fire inline, during the walk
   :removed (fn [vnode]
              (binding [disch/*mount-hooks* nil]
                (disch/call-refs-on-unmount! vnode)))
   :attached subtree-attached!})

(defn with-mount-effects
  "Run `(f)` as one commit step: every mount ref `render-initial!` produces
   inside it is deferred until `f` returns, then fired in queue order (see
   `*mount-effects*`). Returns `f`'s value.

   If `f` throws, the refs of the subtrees it had already attached
   (`subtree-attached!`) fire, in queue order, and the exception is rethrown;
   refs of a subtree built but never attached are dropped.

   Nested calls get their own queue — a commit triggered synchronously from
   inside another commit's ref flushes on its own completion."
  [f]
  (let [q (volatile! {:attached [] :pending []})
        result (try
                 (binding [*mount-effects* q
                           disch/*mount-hooks* mount-effect-hooks]
                   (f))
                 (catch #?(:clj Throwable :cljs :default) e
                   (doseq [[vnode el] (:attached @q)]
                     (call-ref! vnode el))
                   (throw e)))
        {:keys [attached pending]} @q]
    ;; on completion everything queued is in the tree: a `render-initial!`
    ;; result the commit attaches without calling `subtree-attached!` is
    ;; still `:pending` here, and it fires in creation order all the same
    (doseq [[vnode el] (into attached pending)]
      (call-ref! vnode el))
    result))

;; =============================================================================
;; Helpers
;; =============================================================================

(defn- plain-attrs [vnode]
  (let [a (:attrs vnode)]
    (cond (nil? a) {}
          (d/deltaable? a) @a
          :else a)))

(defn- plain-children [vnode]
  (let [c (:children vnode)]
    (cond (nil? c) []
          (d/deltaable? c) @c
          :else c)))

(defn vnode-slots
  "The slot-entry vector for a vnode in the commit walk.

   Prefers the `:slots` the build attached (pre-flatten, `:nil` slots
   preserved). Falls back to classifying the flattened children — correct
   only when no conditional slot is currently nil, which is why builds must
   carry `:slots`; the fallback keeps hand-constructed test vnodes and
   legacy paths walkable."
  [vnode]
  (or (:slots vnode)
      (mapv cache/make-slot (plain-children vnode))))

(defn- fragment-order+by-key
  "[order by-key items] for a KeyedFragment's current items."
  [fragment]
  (let [items (frag/fragment-items fragment)
        order (mapv :key items)]
    [order (zipmap order items) items]))

(defn- fragment-cache-value
  "The committed keyed-cache entry for a fragment: vnodes by key + order,
   plus `:items-by-key`/`:was-sync?` carried FROM the fragment (for-each*
   attaches them) — they are what the per-key memoisation reads on the
   next build. Absent on hand-built fragments -> memo simply misses."
  [fragment order by-key]
  {:by-key by-key
   :items-by-key (or (:items-by-key fragment) {})
   :order order
   :was-sync? (boolean (:was-sync? fragment))})

;; =============================================================================
;; Cache seeding for fresh subtrees
;; =============================================================================

(defn seed-subtree-caches!
  "Write the per-address caches for a subtree that was just CREATED by
   `render-initial!` — attrs, slots, and keyed caches derived from the
   vnodes themselves. The subtree's DOM is exactly its tree, so its caches
   must say so; without this, the next commit walk diffs the subtree
   against nil and re-emits its whole mount (the very bug this namespace
   removes, reintroduced one level down)."
  [vnode]
  (cond
    (frag/keyed-fragment? vnode)
    (let [[order by-key items] (fragment-order+by-key vnode)]
      (when-let [fa (:addr vnode)]
        (cache/set-keyed-cache! fa (fragment-cache-value vnode order by-key)))
      (doseq [item items] (seed-subtree-caches! item)))

    (and (core/vnode? vnode) (not (core/text-node? vnode)))
    (let [addr (:addr vnode)
          slots (vnode-slots vnode)]
      (when addr
        (cache/set-attr-cache! addr (dissoc (plain-attrs vnode) :key :ref))
        (cache/set-slot-cache! addr slots))
      (doseq [slot slots
              child (cache/flatten-slot slot)]
        (seed-subtree-caches! child))
      ;; a :keyed slot's fragment addr also needs its keyed cache
      (doseq [slot slots
              :when (= :keyed (:type slot))
              :let [v (:value slot)]
              :when (frag/keyed-fragment? v)]
        (let [[order by-key _] (fragment-order+by-key v)]
          (when-let [fa (:addr v)]
            (cache/set-keyed-cache! fa (fragment-cache-value v order by-key))))))

    :else nil))

;; =============================================================================
;; The commit walk
;; =============================================================================

(declare commit-reconcile!)
(declare commit-reconcile*)

;; One warn per unbound address per process — the condition persists across
;; passes (the stranded subtree is recommitted on every parent re-emission),
;; so unthrottled it floods the console: measured 89 identical lines for one
;; defect. Same policy as discharge's logged-collisions.
(defonce ^:private logged-unbound (atom #{}))

(defn- created-value-addrs
  "Addresses of subtrees a set of just-applied child deltas CREATED (as
   opposed to reconciled in place). These get seeded caches and are excluded
   from the diff recursion."
  [deltas]
  (into #{}
        (mapcat (fn [{:keys [delta value old-value]}]
                  (case delta
                    (:add :replace-fragment-with-single)
                    (when-let [a (:addr value)] [a])
                    ;; :update creates fresh only when NOT reconcilable —
                    ;; mirror apply-child-delta!'s own decision
                    :update
                    (when (and (not (disch/reconcilable? old-value value))
                               (:addr value))
                      [(:addr value)])
                    (:add-fragment :replace-with-fragment)
                    (keep :addr (frag/fragment-items value))
                    nil)))
        deltas))

(defn- commit-keyed-slot!
  "Commit one [:keyed :keyed] slot: diff the fragment's items against the
   COMMITTED keyed cache, apply, advance the cache, and return the item
   addresses that were newly created (grown keys) so the caller can seed
   them. Items surviving by key are recursed into by the caller."
  [discharge parent-el fragment]
  (let [fa (:addr fragment)
        [order by-key items] (fragment-order+by-key fragment)
        committed (when fa (cache/get-keyed-cache fa))
        prev-order (or (:order committed) [])
        prev-by-key (or (:by-key committed) {})
        diff (sa/keyed-seq-diff order prev-order by-key prev-by-key
                                foreach/vnode-value-equal?)
        prev-items (mapv #(get prev-by-key %) prev-order)
        grown-keys (remove (set prev-order) order)]
    (when diff
      (disch/apply-seq-diff! discharge parent-el diff prev-items))
    ;; advance the keyed baseline in the same step as the DOM write
    (when fa
      (cache/set-keyed-cache! fa (fragment-cache-value fragment order by-key)))
    ;; grown keys were created by apply-seq-diff!'s render-initial!
    (doseq [k grown-keys]
      (seed-subtree-caches! (get by-key k)))
    ;; surviving items may have changed internally OR been replaced by the
    ;; diff's :change (render-initial! for incompatible ones is handled by
    ;; apply-seq-diff! itself; compatible ones were reconciled). Recurse to
    ;; bring their attrs/slots current against their own caches.
    (doseq [k (filter (set prev-order) order)]
      (commit-reconcile* discharge (get by-key k)))
    nil))

(defn tree-addrs
  "Every address a committed tree claims MOUNTED: element addrs, `ifor-each`
   call-site addrs (which appear on no flattened child — they ride `:keyed`
   slot values), and keyed item addrs, recursively. `:nil` slots contribute
   nothing. This is the mounted model of a tree; the difference between two
   successive committed trees is exactly what unmounted."
  [vnode]
  (cond
    (frag/keyed-fragment? vnode)
    (transduce (map tree-addrs) into
               (if-let [a (:addr vnode)] #{a} #{})
               (frag/fragment-items vnode))

    (and (core/vnode? vnode) (not (core/text-node? vnode)))
    (transduce (comp (mapcat (fn [slot]
                               (case (:type slot)
                                 :nil []
                                 [(:value slot)])))
                     (map tree-addrs))
               into
               (if-let [a (:addr vnode)] #{a} #{})
               (vnode-slots vnode))

    :else #{}))

(defn retire-dead!
  "Reconcile the MOUNTED MODEL after a commit: every address the previous
   committed tree claimed that the new one does not is dead — drop its
   per-address caches and its element-registry entry.

   This is the single derivation that replaces the deferred-eviction
   choreography (*pending-evictions* / flush / the keyed-cache cascade and
   its liveness closure). Those existed because unmount decisions were made
   MID-WALK, where an address can sit in both a dying subtree and a live one
   (A->B->A). Between two committed trees there is no such ambiguity: an
   address is in the new tree or it is not. Fragment call sites need no
   cascade — `tree-addrs` reads them off `:slots` directly.

   Ref unmount callbacks are NOT fired here: the commit walk's own removal
   paths fire them when the element leaves the DOM (and the root-replace
   path cycles the whole old tree explicitly). This retires STATE, exactly
   once, from one place."
  [discharge prev-vdom new-vdom]
  (when prev-vdom
    (let [dead (clojure.set/difference (tree-addrs prev-vdom)
                                       (tree-addrs new-vdom))]
      (doseq [a dead]
        (cache/evict-cache! a)
        (disch/remove-element! discharge a))))
  nil)

(defn commit-update!
  "The full commit step for an update pass: reconcile the arrived tree
   against the committed caches (`commit-reconcile!`), then retire the
   addresses the previous committed tree held that this one does not
   (`retire-dead!`). `prev-vdom` is the tree the LAST commit installed —
   the render effect's `:current-vdom`.

   Mount refs of subtrees the walk creates fire after BOTH steps, on
   attached elements (R5, `with-mount-effects`)."
  [discharge prev-vdom new-vdom]
  (with-mount-effects
    (fn []
      (binding [disch/*rendered-addrs* (atom {})]
        (commit-reconcile* discharge new-vdom))
      (retire-dead! discharge prev-vdom new-vdom))))

(defn commit-reconcile!
  "Diff `vnode` against the committed per-address caches, apply the
   difference through `discharge`, and advance the caches — one step.

   Precondition: an element for `(:addr vnode)` exists in the discharge
   (the initial mount goes through `render-initial!` + `seed-subtree-caches!`,
   not through here). Safe to call repeatedly with stale builds: a build
   older than the committed baseline diffs to its residual against the
   CURRENT state, which is exactly what should be applied.

   One commit step: mount refs of created subtrees fire after the walk,
   on attached elements (R5, `with-mount-effects`).

   Returns nil."
  [discharge vnode]
  (with-mount-effects #(commit-reconcile* discharge vnode)))

(defn- commit-reconcile*
  [discharge vnode]
  (when (and (core/vnode? vnode)
             (not (core/text-node? vnode))
             (:addr vnode))
    (let [addr (:addr vnode)
          el (disch/get-element discharge addr)]
      (if-not el
        ;; No element for a claimed-committed address: loud, not silent —
        ;; this is the commit-walk analogue of ::deltas-dropped-unbound-addr.
        ;; Known producer: an ::addr-collision earlier (two vnodes, one addr —
        ;; e.g. an unkeyed component instantiated per scope); the collision
        ;; winner's unmount strands the loser here, frozen.
        (do
          (disch/record-violation! ::commit-unbound-addr
                                   {:addr addr :tag (:tag vnode)
                                    :class (:class (plain-attrs vnode))})
          (when-not (contains? @logged-unbound addr)
            (swap! logged-unbound conj addr)
            (log/warn ::commit-unbound-addr {:addr addr :tag (:tag vnode)
                                             :class (:class (plain-attrs vnode))
                                             :children (count (plain-children vnode))})))
        (let [;; --- attrs: committed -> arrived ---
              new-attrs (dissoc (plain-attrs vnode) :key :ref)
              prev-attrs (cache/get-attr-cache addr)
              attr-deltas (cache/reconcile-attrs prev-attrs new-attrs)
              ;; --- slots: committed -> arrived ---
              new-slots (vnode-slots vnode)
              prev-slots (cache/get-slot-cache addr)
              new-children (mapv :value new-slots)
              {:keys [slots deltas]} (cache/reconcile-children prev-slots new-children)
              ;; [:keyed :keyed] pairs are OURS to diff (behaviour 2 in the
              ;; ns docstring); reconcile-slot's :fragment-update reads
              ;; build-time fragment deltas that no longer exist. Drop any
              ;; it produced and remember the pairs for commit-keyed-slot!.
              keyed-pairs (into []
                                (keep-indexed
                                 (fn [i slot]
                                   (when (and (= :keyed (:type slot))
                                              (= :keyed (:type (get prev-slots i)))
                                              (frag/keyed-fragment? (:value slot)))
                                     (:value slot))))
                                slots)
              structural-deltas (into [] (remove #(= :fragment-update (:delta %))) deltas)
              adjusted (when (seq structural-deltas)
                         (cache/adjust-delta-paths slots structural-deltas))]
          ;; 1. attrs
          (doseq [{:keys [delta path value]} attr-deltas]
            (let [k (first path)]
              (case delta
                (:add :update) (disch/set-attribute! discharge el k value)
                :remove (disch/remove-attribute! discharge el k)
                nil)))
          (cache/set-attr-cache! addr new-attrs)
          ;; 2. structural child deltas (type transitions, adds, removes)
          (doseq [dlt adjusted]
            (disch/apply-child-delta! discharge el dlt))
          (cache/set-slot-cache! addr slots)
          ;; 3. fresh subtrees created in step 2 get seeded caches
          (doseq [a (created-value-addrs structural-deltas)
                  :let [child (some #(when (= a (:addr %)) %)
                                    (map :value structural-deltas))]]
            (when child (seed-subtree-caches! child)))
          ;; fragments made visible in step 2 seed their keyed caches too
          (doseq [{:keys [delta value]} structural-deltas
                  :when (#{:add-fragment :replace-with-fragment} delta)
                  :when (frag/keyed-fragment? value)]
            (let [[order by-key _] (fragment-order+by-key value)]
              (when-let [fa (:addr value)]
                (cache/set-keyed-cache! fa (fragment-cache-value value order by-key))))
            (doseq [item (frag/fragment-items value)]
              (seed-subtree-caches! item)))
          ;; 4. keyed-keyed slots: our own diff + recursion into survivors
          (doseq [fragment keyed-pairs]
            (commit-keyed-slot! discharge el fragment))
          ;; 5. recurse into addr-equal children (behaviour 1 in the ns
          ;; docstring). Freshly created subtrees were seeded above, so
          ;; recursing into them diffs to nothing — the recursion is uniform.
          (let [created (created-value-addrs structural-deltas)]
            (doseq [slot slots
                    :when (= :single (:type slot))
                    :let [child (:value slot)]
                    :when (and (core/vnode? child)
                               (not (core/text-node? child))
                               (:addr child)
                               (not (contains? created (:addr child))))]
              (commit-reconcile* discharge child))))))
    nil))
