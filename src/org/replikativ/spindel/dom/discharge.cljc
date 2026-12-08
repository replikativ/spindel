(ns ^:no-doc org.replikativ.spindel.dom.discharge
  "The discharge protocol: how a commit applies vdom changes to a target.

  Adapters implement `PDischarge` (the browser adapter `dom.browser` and
  the headless test adapter `testing.dom`); SSR renders vnodes directly
  (`dom.ssr`). The commit walk (`impl.dom.commit`) drives the rest of this
  namespace: `render-initial!` builds a detached subtree, `apply-seq-diff!`
  applies a keyed list's sequence-algebra diff
  `{:degree :grow :shrink :permutation :change :freeze}` (grow →
  permutation → shrink → change → freeze), and `apply-child-delta!` applies
  one slot change: `:add`, `:remove`, `:update` (in-place reconcile or
  destroy and create), `:add-fragment`, `:remove-fragment`,
  `:replace-with-fragment` and `:replace-fragment-with-single`.

  Lifecycle calls of a commit belong to its mount, through `*mount-hooks*`;
  outside a mount the functions make no lifecycle calls."
  (:require [org.replikativ.spindel.impl.dom.vnode :as vnode]
            [org.replikativ.spindel.impl.dom.fragment :as frag]
            [org.replikativ.spindel.incremental.permutation :as perm]
            [replikativ.logging :as log]))

;; =============================================================================
;; Discharge Protocol
;; =============================================================================

(defprotocol ^:no-doc PDischarge
  "Protocol for discharging vdom changes to an external target."

  (^:no-doc create-element! [this vnode]
    "Create a new element from vnode. Returns target-specific element reference.")

  (^:no-doc create-text! [this text-content]
    "Create a new text node. Returns target-specific reference.")

  (^:no-doc set-attribute! [this el attr-name attr-value]
    "Set an attribute on element.")

  (^:no-doc remove-attribute! [this el attr-name]
    "Remove an attribute from element.")

  (^:no-doc append-child! [this parent child]
    "Append child element to parent.")

  (^:no-doc insert-child! [this parent child index]
    "Insert child element at index in parent.")

  (^:no-doc remove-child! [this parent index]
    "Remove child at index from parent.")

  (^:no-doc replace-child! [this parent new-child index]
    "Replace child at index with new-child.")

  (^:no-doc move-child! [this parent from-idx to-idx]
    "Move child from one index to another within parent.
     Efficiently repositions DOM node without remove+add.")

  (^:no-doc child-index-of [this parent child]
    "Return the position of `child` in `parent`'s child list, or nil
     when `child` is not a direct child. Used by apply-seq-diff! to
     compute fragment offsets within a parent that also carries
     sibling elements.")

  (^:no-doc set-text-content! [this el text]
    "Set text content of a text node.")

  (^:no-doc get-element [this addr]
    "Get the target element by address keyword (from element map).")

  (^:no-doc set-element! [this addr el]
    "Store element reference by address keyword.")

  (^:no-doc remove-element! [this addr]
    "Drop the element reference for an address keyword. Called when an
     address is unmounted, so the discharge's addr→element registry does
     not retain detached DOM nodes for the lifetime of the tree.")

  (^:no-doc remove-children-range! [this parent start-idx count]
    "Remove multiple children starting at index. Default: call remove-child! in loop.")

  (^:no-doc insert-children! [this parent children start-idx]
    "Insert multiple children starting at index. Default: call insert-child! in loop."))

;; =============================================================================
;; Default implementations for batch operations
;; =============================================================================

(defn ^:no-doc default-remove-children-range!
  "Default implementation: remove children one by one from end to start."
  [discharge parent start-idx n]
  ;; Remove from end to preserve indices
  (doseq [i (reverse (range start-idx (+ start-idx n)))]
    (remove-child! discharge parent i)))

(defn ^:no-doc default-insert-children!
  "Default implementation: insert children one by one."
  [discharge parent children start-idx]
  (doseq [[offset child] (map-indexed vector children)]
    (insert-child! discharge parent child (+ start-idx offset))))

;; =============================================================================
;; Forward declarations
;; =============================================================================

(declare render-initial!)
(declare call-refs-on-unmount!)
(declare attached!)

;; Track addresses claimed during the current render pass. If two different
;; vnodes try to claim the same :addr we have an addressing collision —
;; classic symptom is a sequence the element macros cannot place by position
;; (a lazy `(map card xs)` realized after its call, elements of one call site
;; built repeatedly outside any component call) instead of `ifor-each`,
;; where siblings share source-loc + parent-addr + slot-index. The collision
;; silently corrupts the DOM (later child deltas resolve to whichever vnode
;; won set-element! last), so we error loudly when it happens.
(def ^:no-doc ^:dynamic *rendered-addrs* nil)

(defn- vnode-fingerprint
  "Return a small, log-friendly summary of a vnode to help locate collisions."
  [vnode]
  (let [attrs (:attrs vnode)
        children (:children vnode)
        text-content (some (fn [c]
                             (when (and (map? c) (= :text (:tag c)))
                               (:content c)))
                           children)]
    (cond-> {:tag (:tag vnode) :key (:key vnode)}
      (:class attrs)        (assoc :class (:class attrs))
      (:id attrs)           (assoc :id (:id attrs))
      (:data-type attrs)    (assoc :data-type (:data-type attrs))
      text-content          (assoc :text (subs text-content 0 (min 60 (count text-content)))))))

;; =============================================================================
;; Integrity violations — loud in production, FATAL in tests
;; =============================================================================
;;
;; ::addr-collision and ::commit-unbound-addr are the detectors for the two
;; rendering integrity invariants: identity-is-the-address (R1, an app keying
;; obligation) and mounted-model consistency (caches / element registry /
;; tree agree — structural since the committed-tree difference became the one
;; unmount derivation). In production they log once per address. Under test,
;; a fixture enables COLLECTION and each test asserts it drained empty — so a
;; regression in either invariant fails the suite instead of scrolling by.

(defonce ^:no-doc integrity-violations
  ;; nil = collection off (production); a vector = collecting (tests).
  (atom nil))

(defn ^:no-doc record-violation!
  "Record an integrity violation when collection is enabled. Returns nil."
  [kind data]
  (swap! integrity-violations #(when % (conj % {:kind kind :data data})))
  nil)

(defn ^:no-doc collect-violations!
  "Enable collection (call from a test fixture's :before)."
  []
  (reset! integrity-violations []))

(defn ^:no-doc drain-violations!
  "Return everything collected and reset the collector (still enabled).
   Tests assert this is empty as their final check."
  []
  (let [[old _] (swap-vals! integrity-violations #(when % []))]
    (or old [])))

(defonce ^:private logged-collisions (atom #{}))

(def ^:no-doc log-throttle-cap
  "How many distinct addresses a once-per-address log throttle remembers.
   Past the cap, logging stops for new addresses; violation collection in
   tests is unaffected."
  1024)

(defn ^:no-doc first-log?
  "Whether `addr` is logged now under the once-per-address throttle
   `logged` (an atom of a set): it was not logged before and the set is
   under the cap. Records it when so."
  [logged addr]
  (let [s @logged]
    (when (and (not (contains? s addr)) (< (count s) log-throttle-cap))
      (swap! logged conj addr)
      true)))

(defn ^:no-doc register-addr!
  "Register an address as claimed during this render pass.
  Logs an error the first time we see a given collision address (across the
  process lifetime); thereafter the same colliding address is silent so the
  console isn't flooded by per-render repeats."
  [vnode]
  (when (and *rendered-addrs* (:addr vnode))
    (let [addr (:addr vnode)
          seen (get @*rendered-addrs* addr)]
      (if seen
        (when (not (identical? seen vnode))
          ;; collection sees EVERY occurrence — tests must fail on the
          ;; second collision at an addr too; only the LOG is throttled
          (record-violation! ::addr-collision
                             {:addr addr
                              :prior (vnode-fingerprint seen)
                              :new (vnode-fingerprint vnode)})
          (when (first-log? logged-collisions addr)
            (log/error ::addr-collision
                       {:addr addr
                        :prior (vnode-fingerprint seen)
                        :new (vnode-fingerprint vnode)
                        :hint "Two vnodes claim the same :addr in one render pass. Place a list with a for in a child position, an eager form (mapv) or ifor-each, put a :key on each item, or split the call site so each sibling has a distinct source-loc. (Logged once per process — see logged-collisions atom.)"})))
        (swap! *rendered-addrs* assoc addr vnode)))))

;; =============================================================================
;; Key-aware reconciliation
;;
;; When an `:update` child delta arrives, the old DOM element is reused in
;; place if old-vnode and new-vnode are compatible: same `:tag`, `:key` and
;; `:addr`. Only the attributes that differ are written and the element's
;; identity is preserved, so anything hooked to it on mount (rich-text
;; editors, IME state, focus, video players) survives the re-render. The
;; commit walk recurses into address-equal children itself.
;; =============================================================================

(defn ^:no-doc reconcilable?
  "True if old-vnode and new-vnode can be reconciled into the same DOM
   element — same shape, same address, same key, same tag.

   Text vnodes are explicitly excluded: they share `{:tag :text}` with
   no `:addr` and no `:key`, so two text nodes with different
   `:content` would trivially satisfy tag/key/addr equality and route
   through `reconcile-vnode!`, where `(get-element discharge nil)`
   returns nil and the update silently no-ops. Forcing text nodes to
   the destroy+create fallback ensures text-content updates actually
   reach the DOM."
  [old-vnode new-vnode]
  (and (vnode/vnode? old-vnode)
       (vnode/vnode? new-vnode)
       (not (vnode/text-node? old-vnode))
       (not (vnode/text-node? new-vnode))
       (= (:tag old-vnode) (:tag new-vnode))
       (= (:key old-vnode) (:key new-vnode))
       (= (:addr old-vnode) (:addr new-vnode))))

(defn- vnode-attrs [vnode]
  (or (:attrs vnode) {}))

(defn- reconcile-attrs!
  "Apply attribute diff between old-vnode and new-vnode to the existing
   `el`. Only attributes that changed are set; attributes that were
   removed are explicitly removed."
  [discharge el old-vnode new-vnode]
  (let [old-attrs (dissoc (vnode-attrs old-vnode) :key :ref)
        new-attrs (dissoc (vnode-attrs new-vnode) :key :ref)]
    ;; Set attributes that are new or changed.
    (doseq [[k v] new-attrs]
      (when (not= v (get old-attrs k))
        (set-attribute! discharge el k v)))
    ;; Remove attributes that were on the old vnode but not on the new.
    (doseq [k (keys old-attrs)]
      (when-not (contains? new-attrs k)
        (remove-attribute! discharge el k)))))

(declare reconcile-vnode!)

;; =============================================================================
;; SequenceAlgebra-native delta application
;;
;; The commit walk applies a keyed list's change as one diff of the
;; algebra's five-field record:
;;
;;     {:degree :grow :shrink :permutation :change :freeze}
;;
;; `apply-seq-diff!` realises this onto DOM children. It honours the
;; algebra's application semantics (grow → permutation → shrink →
;; change → freeze) but merges them into a single forward walk over
;; the new positions:
;;
;;  1. Remove the prev elements whose `π(i) ≥ size-after` (doomed by
;;     the impending shrink). Tail-to-head so DOM indices stay stable.
;;
;;  2. Walk new-positions k = 0..size-after-1 in order. For each:
;;     - If the source inverse-permutes to a prev-position < size-before
;;       AND that prev-position survives: move the existing DOM element
;;       there. If `:change[k]` is present *and* compatible with the
;;       prev vnode, reconcile in place; if incompatible, destroy +
;;       render-initial + replace.
;;     - Otherwise the source is a grown slot: render `:change[k]` and
;;       insert at k.
;;
;;  3. `:freeze` is metadata — no DOM op (consumers may use the set
;;     for downstream optimisation; the discharge layer itself does
;;     not).
;;
;; The pos tracking maintains a {prev-i → current-DOM-index} map that
;; gets updated after each move/insert; this is O(n) per op, O(n²)
;; in total for the worst case (full reverse permutation), which is
;; fine for the lists spindel typically renders. A future
;; optimisation can replace the linear-update with an indexed
;; structure if profiling demands it.
;; =============================================================================

(declare ^:no-doc reconcilable?)

(defn- doomed-prev?
  "Prev-position i is doomed iff π(i) ≥ size-after."
  [permutation i size-after]
  (>= (perm/apply-perm permutation i) size-after))

(defn- shift-positions!
  "Update tracker map for a single DOM operation that moves an element from
   `from-pos` to `to-pos`. Elements between them shift in the opposite
   direction."
  [tracker from-pos to-pos]
  (cond
    (< from-pos to-pos)
    (doseq [[i p] @tracker
            :when (and (> p from-pos) (<= p to-pos))]
      (swap! tracker assoc i (dec p)))

    (> from-pos to-pos)
    (doseq [[i p] @tracker
            :when (and (>= p to-pos) (< p from-pos))]
      (swap! tracker assoc i (inc p)))))

(defn- shift-positions-on-insert!
  "Update tracker map after inserting a new element at position `at-pos`.
   All existing elements at positions >= at-pos shift right by 1."
  [tracker at-pos]
  (doseq [[i p] @tracker
          :when (>= p at-pos)]
    (swap! tracker assoc i (inc p))))

(defn- fragment-offset
  "Compute the index in `parent-el`'s child list at which this
   fragment's children start. Derived from the first prev-vnode's
   DOM element via `child-index-of` — that element's position IS
   the fragment's start.

   Returns 0 when there's no first prev-vnode (the fragment is
   empty) or when the discharge can't answer `child-index-of`: the
   fragment is then taken to start the parent, which is correct when
   the fragment IS the whole parent. The commit walk always passes its
   tracked offset instead."
  [discharge parent-el prev-vnodes]
  (or (when-let [first-vnode (first prev-vnodes)]
        (when-let [first-el (get-element discharge (:addr first-vnode))]
          (child-index-of discharge parent-el first-el)))
      0))

(defn ^:no-doc apply-seq-diff!
  "Apply a SequenceAlgebra diff to the DOM children of `parent-el`.

   `prev-vnodes` is the ordered vector of vnodes that produced the
   current DOM children — the discharge layer doesn't know them
   otherwise, so the producer (or the caller of this function) must
   pass them in. `prev-vnodes`'s length must equal `degree - grow`
   (the size-before).

   Diff fields (all optional except `:degree`):
     :degree      Long — size after grow, before shrink
     :grow        Long — slots added at the tail
     :shrink      Long — slots removed from the tail
     :permutation sparse map {i j} of position moves
     :change      map of post-shrink position → new vnode
     :freeze      set of post-shrink positions (metadata only)

   Fragment offset
   ---------------
   The diff's positions are relative to the fragment's children. When
   the fragment is rendered alongside sibling elements (a heading
   above, a footer below), the fragment's index 0 is at
   parent.childNodes[OFFSET] — not at index 0 of the parent. The
   offset is derived once at entry from the first prev-vnode's DOM
   element position, and added to every index op so the diff lands
   on the fragment's rows, not on siblings.

   Returns nil. Mutates the DOM under `parent-el` and the
   discharge's element registry (`set-element!`).

   With `offset`, the caller knows where the fragment starts (the
   commit walk tracks every slot's physical base, also an empty
   fragment's); without, it is derived as above."
  ([discharge parent-el diff prev-vnodes]
   (apply-seq-diff! discharge parent-el diff prev-vnodes nil))
  ([discharge parent-el
    {:keys [degree grow shrink permutation change]
     :or {grow 0 shrink 0 permutation {} change {}}}
    prev-vnodes offset]
   (let [size-before (- degree grow)
         size-after  (- degree shrink)
         inv-π       (perm/inverse permutation)
        ;; Offset of this fragment's first child in parent.childNodes.
        ;; Defaults to 0 when there's no first prev-vnode (initial
        ;; render of an empty fragment — the producer's pure-grow diff
        ;; assumes index 0) or when the discharge has no DOM model
        ;; (mock/SSR — they don't track offsets the same way).
         offset      (or offset (fragment-offset discharge parent-el prev-vnodes))
        ;; Compute doomed prev-positions (those permuted past size-after).
         doomed (into #{} (filter #(doomed-prev? permutation % size-after))
                      (range size-before))
        ;; Tracker: prev-position → current DOM index *after* the doomed
        ;; positions have been removed. Removing tail-to-head leaves each
        ;; survivor at (original-i - count of doomed indices < i), so
        ;; pre-compute that here in one pass. Indices are FRAGMENT-RELATIVE;
        ;; `offset` is added at every protocol call site.
         tracker (atom (loop [i 0 removed 0 acc {}]
                         (if (= i size-before)
                           acc
                           (if (doomed i)
                             (recur (inc i) (inc removed) acc)
                             (recur (inc i) removed (assoc acc i (- i removed)))))))]
    ;; (1) Remove doomed prev elements, tail-to-head.
     (doseq [i (sort > doomed)]
       (call-refs-on-unmount! (nth prev-vnodes i))
       (remove-child! discharge parent-el (+ offset i)))
    ;; (2) Walk new-positions in order.
     (doseq [k (range size-after)]
       (let [src (perm/apply-perm inv-π k)
             new-vnode (get change k)]
         (cond
          ;; Grown source — must be in :change.
           (>= src size-before)
           (when new-vnode
             (let [new-el (render-initial! discharge new-vnode)]
               (when new-el
                 (insert-child! discharge parent-el new-el (+ offset k))
                 (attached!)
                 (shift-positions-on-insert! tracker k))))

          ;; Prev source, survives.
           (not (doomed src))
           (let [current (get @tracker src)
                 old-vnode (nth prev-vnodes src)]
            ;; Move into position if needed.
             (when (not= current k)
               (move-child! discharge parent-el (+ offset current) (+ offset k))
               (shift-positions! tracker current k)
               (swap! tracker assoc src k))
            ;; Apply :change at this position if present.
             (when new-vnode
               (if (reconcilable? old-vnode new-vnode)
                 (when-let [el (get-element discharge (:addr new-vnode))]
                   (reconcile-vnode! discharge el old-vnode new-vnode)
                   (set-element! discharge (:addr new-vnode) el))
                 (do
                   (call-refs-on-unmount! old-vnode)
                   (when-let [new-el (render-initial! discharge new-vnode)]
                     (replace-child! discharge parent-el new-el (+ offset k))
                     (attached!))))))

          ;; Source is doomed — this position must be a grown slot or
          ;; the diff is malformed. Skip silently; producer error
          ;; would surface in tests.
           :else nil))))))

(defn- reconcile-vnode!
  "Reconcile new-vnode into the DOM element backing old-vnode. Does NOT
   call `:ref`. Preserves DOM identity. Caller must have verified
   `(reconcilable? old-vnode new-vnode)`.

   Two sources of changes are propagated to the reused element:

   Only the attribute diff between old-vnode and new-vnode, computed by
   `reconcile-attrs!`. Child-level changes are NOT applied here — under
   commit-time reconciliation (dom/commit) the walk recurses into
   addr-equal children and diffs them against their own per-address
   caches; builds attach no deltas of their own."
  [discharge el old-vnode new-vnode]
  (reconcile-attrs! discharge el old-vnode new-vnode))

;; =============================================================================
;; Child Delta Application
;; =============================================================================

(defn ^:no-doc apply-child-delta!
  "Apply a single child delta of the commit walk's slot reconciliation."
  [discharge el delta]
  (case (:delta delta)
    ;; Simple add: render and insert. The caller (the commit walk) seeds
    ;; the created subtree's caches afterwards — see dom/commit.
    :add
    (let [{:keys [path value]} delta
          index (first path)
          child-el (render-initial! discharge value)]
      (when child-el
        (insert-child! discharge el child-el index)
        (attached!)))

    ;; Simple remove
    :remove
    (let [{:keys [path old-value]} delta
          index (first path)]
      ;; Call ref callbacks with nil before removing
      (call-refs-on-unmount! old-value)
      (remove-child! discharge el index))

    ;; Update: in-place reconciliation when old and new are compatible
    ;; (same tag, key, addr). Otherwise fall back to destroy+create.
    ;;
    ;; In-place reconciliation preserves DOM identity, which is what makes
    ;; rich-text editors / focus / IME state survive across re-renders
    ;; whose only "change" is a fresh `:on-mount` / `:on-unmount` closure
    ;; capture on the vnode.
    :update
    (let [{:keys [path value old-value]} delta
          index (first path)]
      (if (reconcilable? old-value value)
        (when-let [child-el (get-element discharge (:addr value))]
          (reconcile-vnode! discharge child-el old-value value)
          ;; Refresh the address → element mapping so any subsequent
          ;; lookups by addr return the same (reused) element.
          (set-element! discharge (:addr value) child-el))
        ;; Incompatible — fall back to the old destroy-and-recreate path.
        (do
          (call-refs-on-unmount! old-value)
          (let [child-el (render-initial! discharge value)]
            (when child-el
              (replace-child! discharge el child-el index)
              (attached!))))))

    ;; Fragment becoming visible: render and insert all items
    :add-fragment
    (let [{:keys [path value]} delta
          start-idx (first path)
          items (if (frag/keyed-fragment? value)
                  (frag/fragment-items value)
                  value)]
      (doseq [[offset item] (map-indexed vector items)]
        (let [child-el (render-initial! discharge item)]
          (when child-el
            (insert-child! discharge el child-el (+ start-idx offset))
            (attached!)))))

    ;; Fragment becoming nil: remove all items
    :remove-fragment
    (let [{:keys [path old-value]} delta
          start-idx (first path)
          items (if (frag/keyed-fragment? old-value)
                  (frag/fragment-items old-value)
                  old-value)
          n (count items)]
      ;; Call ref callbacks with nil before removing
      (doseq [item items]
        (call-refs-on-unmount! item))
      ;; Remove from end to preserve indices
      (doseq [i (reverse (range start-idx (+ start-idx n)))]
        (remove-child! discharge el i)))

    ;; Single → Fragment: remove single, add all items
    :replace-with-fragment
    (let [{:keys [path value old-value]} delta
          index (first path)
          items (if (frag/keyed-fragment? value)
                  (frag/fragment-items value)
                  value)]
      ;; Call ref callback with nil on old element before removing
      (call-refs-on-unmount! old-value)
      ;; Remove the single element first
      (remove-child! discharge el index)
      ;; Insert all fragment items
      (doseq [[offset item] (map-indexed vector items)]
        (let [child-el (render-initial! discharge item)]
          (when child-el
            (insert-child! discharge el child-el (+ index offset))
            (attached!)))))

    ;; Fragment → Single: remove all items, insert single
    :replace-fragment-with-single
    (let [{:keys [path old-value value]} delta
          index (first path)
          old-items (if (frag/keyed-fragment? old-value)
                      (frag/fragment-items old-value)
                      old-value)
          n (count old-items)]
      ;; Call ref callbacks with nil before removing
      (doseq [item old-items]
        (call-refs-on-unmount! item))
      ;; Remove all fragment items from end
      (doseq [i (reverse (range index (+ index n)))]
        (remove-child! discharge el i))
      ;; Insert the single element
      (let [child-el (render-initial! discharge value)]
        (when child-el
          (insert-child! discharge el child-el index)
          (attached!))))

    ;; Unknown delta type - ignore
    nil))

;; =============================================================================
;; Lifecycle hooks
;; =============================================================================

;; Lifecycle calls during a commit are the mount's: it binds `*mount-hooks*`
;; around the commit and hears every element `render-initial!` creates, every
;; subtree a removal detaches and every created subtree attached to the tree.
;; Unbound, the functions below make no lifecycle calls.
(def ^:dynamic ^:no-doc *mount-hooks*
  "The commit hooks of a mount (`dom.render`), or nil. When bound to
   `{:created (fn [vnode el]) :removed (fn [vnode]) :attached (fn [])}`,
   `render-initial!` reports each element it creates to `:created`
   (post-order, whether or not it has a `:ref`), a removal reports the
   departing subtree to `:removed` before it is detached, and each attach
   of a `render-initial!` result to the parent calls the optional
   `:attached`."
  nil)

(defn- mount-ref!
  [vnode el]
  (when-let [h *mount-hooks*]
    ((:created h) vnode el)))

(defn- attached!
  "The subtree(s) `render-initial!` just built were attached to the parent."
  []
  (when-let [f (:attached *mount-hooks*)]
    (f)))

(defn ^:no-doc call-refs-on-unmount!
  "Report a departing subtree to the mount's `:removed` hook. REFS ONLY —
  state retirement (caches, element registry) is derived once, from the
  difference between successive committed trees (`commit/retire-dead!`),
  not accumulated from unmount walks."
  [vnode]
  (when-let [h *mount-hooks*]
    (when vnode
      ((:removed h) vnode))))

;; =============================================================================
;; Initial Render (create all elements)
;; =============================================================================

(defn ^:no-doc render-initial!
  "Render entire vdom tree to target for initial mount.

  Creates all elements and stores references. Returns the subtree's root
  element DETACHED — attaching it is the caller's job. Under
  `*mount-hooks*` each created element is reported to `:created`."
  [discharge vnode]
  (cond
    (nil? vnode)
    nil

    (vnode/text-node? vnode)
    (let [el (create-text! discharge (:content vnode))]
      ;; Text nodes don't have :addr — skip storing ref since they're
      ;; always replaced wholesale and never looked up by address
      el)

    (vnode/fragment? vnode)
    ;; Fragments don't create an element, just render children
    (mapv #(render-initial! discharge %) (:children vnode))

    (frag/keyed-fragment? vnode)
    ;; KeyedFragment: render all items
    (do
      (mapv #(render-initial! discharge %) (frag/fragment-items vnode)))

    (vnode/vnode? vnode)
    (let [el (create-element! discharge vnode)
          children (:children vnode)]
      ;; Store element reference by stable address
      (set-element! discharge (:addr vnode) el)
      ;; Detect duplicate :addr claims (e.g., siblings from `for` instead of ifor-each)
      (register-addr! vnode)

      ;; Set all attributes (defer :value until after children for <select>)
      (let [raw-attrs (:attrs vnode)
            deferred-value (get raw-attrs :value)]
        (doseq [[k v] raw-attrs]
          (when (not= k :value)
            (set-attribute! discharge el k v)))

        ;; Render and append children
        (doseq [child children]
          (let [child-el (render-initial! discharge child)]
            (when child-el
              (if (vector? child-el)
                ;; Fragment or KeyedFragment children
                (doseq [c child-el]
                  (append-child! discharge el c))
                (append-child! discharge el child-el)))))

        ;; Set :value after children are in DOM (required for <select>)
        (when deferred-value
          (set-attribute! discharge el :value deferred-value)))

      ;; the fully rendered element, to the mount's hook
      (mount-ref! vnode el)

      el)

    :else
    nil))
