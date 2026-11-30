(ns org.replikativ.spindel.dom.render
  "Reactive rendering - connects spindel's signal system to DOM.

  **Commit-time reconciliation:**

  1. Elements are macros that capture source location
  2. Each element has a stable address (source-loc + parent + slot)
  3. Builds are PURE VALUES - no cache reads, no deltas, no staging
  4. At the commit point the arrived tree is diffed against the
     committed per-address caches (dom/commit) and the caches advance
     in the same step as the DOM write
  5. A stale build committed later diffs against the already-advanced
     baseline and collapses to its genuine residual

  Usage:
    (render! container
      (spin
        (let [{:keys [new]} (track todos)]
          (el/ul
            (ifor-each :id new
              (fn [todo] (el/li (:text todo))))))))

  The spin re-runs whenever tracked signals change; each completion's
  tree is committed through dom/commit."
  (:require [org.replikativ.spindel.dom.discharge :as disch]
            [org.replikativ.spindel.dom.cache :as cache]
            [org.replikativ.spindel.dom.commit :as commit]
            [org.replikativ.spindel.spin.core :as spin-core]
            [org.replikativ.spindel.engine.core :as ec]
            [replikativ.logging :as log]))

;; =============================================================================
;; Render State
;; =============================================================================

(defrecord RenderState
           [container       ; DOM container element
            discharge       ; Discharge implementation
            current-vdom    ; Current vdom tree (with deltas cleared)
            mounted?])      ; Whether initial mount has happened

;; =============================================================================
;; Render Cycle
;; =============================================================================

(defn ^:no-doc root-identity-changed?
  "True when the mounted root and the new root are not the same DOM node.

  Deltas are discharged against DOM elements bound by `:addr`, and the mounted
  root is the one node no parent slot can address. When a spin's body returns a
  different root element — a conditional at the TOP of a spin, e.g.
  `(if loading? (el/div …) (el/div …))` — the new root's addr has no element
  bound to it, so every delta beneath it targets a node that was never created
  and the whole render silently vanishes. Detect that and re-mount.

  Only element vnodes carry an `:addr`. Compare addrs when both have them,
  otherwise fall back to `:tag` so element↔text transitions also re-mount. A
  first render (no `current-vdom`) is not a change — `initial-mount!` owns it."
  [current-vdom new-vdom]
  (boolean
   (when (and current-vdom new-vdom)
     (let [ca (:addr current-vdom)
           na (:addr new-vdom)]
       (if (and ca na)
         (not= ca na)
         (not= (:tag current-vdom) (:tag new-vdom)))))))

(defn initial-mount!
  "Perform initial mount of vdom to container.

  Mount refs fire after the root is appended to `container` and the caches
  are seeded (R5, `commit/with-mount-effects`)."
  [render-state vdom]
  (let [{:keys [container discharge]} render-state]
    (commit/with-mount-effects
      (fn []
        ;; Clear any existing content
        (when container
          (set! (.-innerHTML container) ""))
        (let [root-el (binding [disch/*rendered-addrs* (atom {})]
                        (disch/render-initial! discharge vdom))]
          ;; Append to container
          (when (and container root-el)
            (.appendChild container root-el)
            (commit/subtree-attached!)))
        ;; The whole tree just reached the DOM: SEED the caches from the tree
        ;; itself. This replaces promoting the build's staging — staging is
        ;; last-write-wins per address, so when several builds raced before
        ;; this mount, the staged value could describe a build the DOM never
        ;; received. The tree the DOM holds is the only sound source. (Commit
        ;; point ordering unchanged; this is still the commit point that
        ;; matters most — a spin with no tracks runs its body exactly once,
        ;; here.)
        (commit/seed-subtree-caches! vdom)))
    ;; builds are pure values — nothing to clear
    (assoc render-state
           :current-vdom vdom
           :mounted? true)))

(defn update-render!
  "Apply an arrived vdom tree to the DOM via commit-time reconciliation
  (dom/commit): diff against the committed per-address caches, apply,
  advance the caches in the same step. DOM refs are stored by stable
  address (:addr on vnodes), so no transfer is needed between old and
  new vdom objects."
  [render-state new-vdom]
  (let [{:keys [container discharge current-vdom]} render-state]
    (cond
      ;; No new vdom. The root spin produced nothing this cycle: keep the last
      ;; frame rather than tearing the app down. A root that legitimately wants
      ;; to render nothing should return an empty element, not nil.
      (nil? new-vdom) render-state

      ;; The root element itself changed. Tear the old tree down properly, then
      ;; mount the new one — all inside ONE eviction pass, so that an address
      ;; the new tree re-claims (A→B→A) is spared by `(pending - live)`.
      (root-identity-changed? current-vdom new-vdom)
      (do
        (log/debug :render/root-replace {:old (:addr current-vdom)
                                         :new (:addr new-vdom)})
        (commit/with-mount-effects
          (fn []
            (binding [disch/*rendered-addrs* (atom {})]
              ;; Refs cycle for the WHOLE old tree — every element is physically
              ;; destroyed by the innerHTML wipe, so even an address the new tree
              ;; re-claims gets nil then its fresh element (render-initial! calls
              ;; the ref again). Foreign nodes (TipTap et al.) rely on this to
              ;; release resources.
              (disch/call-refs-on-unmount! current-vdom)
              (let [root-el (disch/render-initial! discharge new-vdom)]
                (when container
                  (set! (.-innerHTML container) "")
                  (when root-el
                    (.appendChild container root-el)
                    (commit/subtree-attached!))))
              ;; The new tree is in the DOM: seed its caches from the tree, then
              ;; retire everything the old tree held that the new one does not —
              ;; the mounted model is the difference between the two committed
              ;; trees, nothing else. Seed BEFORE retire so a re-claimed address's
              ;; fresh cache is never touched (it is in the new tree, hence never
              ;; in the dead set).
              (commit/seed-subtree-caches! new-vdom)
              (commit/retire-dead! discharge current-vdom new-vdom))))
        (assoc render-state :current-vdom new-vdom))

      :else
      (do
        ;; Discharge deltas directly - no diffing needed
        ;; DOM refs found by address, no transfer needed
        ;; COMMIT-TIME RECONCILIATION (dom/commit): diff the arrived tree
        ;; against the committed caches, apply, advance the caches in the
        ;; same step — then retire the addresses the PREVIOUS committed
        ;; tree held that this one does not (caches + element registry,
        ;; one derivation). Unmount REFS fire from the walk's own removal
        ;; paths, at the moment the element leaves the DOM; mount refs of
        ;; created subtrees fire once the whole walk has landed (R5).
        (commit/commit-update! discharge current-vdom new-vdom)
        (assoc render-state :current-vdom new-vdom)))))

;; =============================================================================
;; Render! API
;; =============================================================================

#?(:cljs
   (defn make-render-state
     "Create render state for a container element."
     [container discharge-or-nil]
     (let [discharge (or discharge-or-nil
                         ;; Lazy require to avoid circular deps
                         (let [browser-ns (js/require "org.replikativ.spindel.dom.browser")]
                           ((.-make-dom-discharge browser-ns)
                            (.-ownerDocument container))))]
       (->RenderState container discharge nil false))))

(defn render-once!
  "Render vdom to container once (non-reactive).

  This is useful for static content or testing."
  [container vdom discharge]
  (let [state (->RenderState container discharge nil false)]
    (initial-mount! state vdom)))

(defn create-render-effect
  "Create a render effect function for use with spin completion callbacks.

  Returns a function that:
  - On first call: mounts vdom to container
  - On subsequent calls: discharges deltas to DOM (no diffing)

  The returned function should be called with the vdom result.

  Builds are pure values, so cached spin results embedded by a
  re-emitting parent are safe by construction: committing the same
  state twice diffs to nothing. No per-object applied tracking is
  needed."
  [container discharge]
  (let [state-atom (atom (->RenderState container discharge nil false))]
    (fn [vdom]
      (when vdom
        (let [state @state-atom]
          (log/debug ::render-effect-callback {:mounted? (:mounted? state)
                                               :vdom-tag (:tag vdom)})
          (if (:mounted? state)
            ;; Commit-time reconciliation (dom/commit) — diff the arrived
            ;; tree against the committed caches at the point of writing
            (swap! state-atom update-render! vdom)
            ;; Initial mount
            (reset! state-atom (initial-mount! state vdom))))))))

;; =============================================================================
;; Integration with Spin System
;; =============================================================================

#?(:cljs
   (defn- clear-render-error-overlay! [container]
     (when-let [el (.querySelector container "[data-spindel-render-error]")]
       (.remove el))))

#?(:cljs
   (defn- show-render-error-overlay!
     "Dev-only (goog.DEBUG) visible surface for a REJECTED render spin.
      Without it, a body exception cascades monadically to the root and
      the UI freezes at the last resolved frame with a single log line —
      practically invisible. Updated in place on repeated rejects;
      removed on the next successful resolve."
     [container spin-id error]
     (when ^boolean js/goog.DEBUG
       (let [existing (.querySelector container "[data-spindel-render-error]")
             el (or existing (.createElement js/document "div"))
             msg (str (or (some-> error .-message) error))
             stack (or (some-> error .-stack) "")]
         (set! (.-cssText (.-style el))
               (str "position:fixed;left:8px;right:8px;bottom:8px;z-index:99999;"
                    "background:#3b0d0d;color:#ffb4b4;border:1px solid #a33;"
                    "border-radius:6px;padding:10px 14px;font:12px/1.5 monospace;"
                    "max-height:40vh;overflow:auto;white-space:pre-wrap;"))
         (.setAttribute el "data-spindel-render-error" "true")
         (set! (.-textContent el)
               (str "spindel render REJECTED — UI frozen at last resolved frame\n"
                    "spin: " spin-id "\n" msg
                    (when (seq stack) (str "\n\n" stack))))
         (when-not existing (.appendChild container el))))))

(defn render-spin!
  "Execute a spin and render its vdom result.

  The spin should return vdom with deltas (from element macros).
  When tracked signals change, the spin re-executes and the
  deltas are discharged directly to the DOM.

  Returns a map with:
    :stop!    - Function to stop reactive updates
    :state    - Atom containing render state

  Example:
    (render-spin! container
      (spin
        (let [{:keys [new]} (track items)]
          (el/ul
            (ifor-each :id new
              (fn [todo] (el/li (:text todo))))))))
  "
  [container the-spin discharge]
  (let [render-effect (create-render-effect container discharge)
        spin-id (spin-core/spin-id the-spin)
        ;; Capture the context so `:stop!` can cancel against it later, even
        ;; if the caller invokes it with no *execution-context* bound.
        ctx (try (ec/current-execution-context)
                 (catch #?(:clj Throwable :cljs :default) _ nil))]

    (log/debug :render/start {:spin-id spin-id})

    ;; Execute the spin - it will re-run when signals change
    ;; The completion callback renders the vdom
    (the-spin
      ;; resolve callback
     (fn [vdom]
       (log/trace :render/vdom-received {:spin-id spin-id :has-vdom (some? vdom)})
       #?(:cljs (clear-render-error-overlay! container))
       (render-effect vdom))
      ;; reject callback — a rejected render produces NO vdom: the whole
      ;; tree silently freezes at the last resolved frame (correct Result-
      ;; monad semantics, terrible observability — the sharp-edges 'silent
      ;; wrong behavior' pattern). In dev builds, surface it visibly.
     (fn [error]
       (log/error :render/error {:spin-id spin-id :error error})
       #?(:cljs (show-render-error-overlay! container spin-id error))))

    ;; Return control map
    {:spin-id spin-id
     :stop! (fn []
              (log/debug :render/stop {:spin-id spin-id})
              ;; Cancel the render spin: tears down its reactive continuations
              ;; and signal/spin dependency subscriptions so it stops
              ;; re-executing on signal changes, and lets the engine reclaim
              ;; its node + conts. Without this, a stopped render keeps its
              ;; reactive machinery (and the render-effect closure it resumes
              ;; into) alive for the lifetime of the context.
              (when ctx
                (binding [ec/*execution-context* ctx]
                  (spin-core/cancel-spin! the-spin)))
              nil)}))
