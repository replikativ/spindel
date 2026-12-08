(ns org.replikativ.spindel.dom.render
  "Rendering (phase-d design §3.5, §5; addendum §3.8).

  `render!` observes a root handle and commits its deliveries to a
  container through a discharge. The observe callback does not commit: it
  stores the delivery and posts one flush item to the root's world
  (`send-world!`), and the flush commits the newest delivery the mount
  holds when it runs. So a mount commits at most once per flush, every
  delivery is committed or superseded, and after exhaustion the committed
  tree is the newest delivery.

  The flush, the commit and the deferred flush run under the world's
  gate. Each transition is claimed by one swap of the mount's state, and
  its user code runs after the claim with no lock held: a commit or
  deferred flush claims :busy and ends in one unconditional epilogue that
  ends it. A stop is the obligation W (withdraw the observation), an
  unmount W and T (the teardown, after W). A claim creates them (one swap;
  a second request of the same kind is a duplicate), parked while the
  mount is :busy and made runnable by the epilogue. Each runs once,
  outside any gate (`engine/after-gate!`), inside engine dispatch. A
  mount's host state, never world state:

  - :anchor   the world's anchor: it reaches the world until the world
              completes, so a retained mount keeps no completed world
  - :root     the alias the mount observes, nil once the observation is
              withdrawn
  - :phase    :pending :committing :mounted :failed :stopped
              :tearing-down :unmounted
  - :obs      {:W {:st} :T {:st :tk}}: the claimed obligations, each
              :parked :after-W (T) :queued :running or :done; :tk is the
              ticket of the caller waiting for T's outcome
  - :ledger   addr -> {kind {:cleanup c :seq n}}: the successful setups
              whose cleanup has not yet been claimed. A claim dissocs the
              entry, then calls the cleanup, so none runs twice
  - :store    the commit caches (impl.dom.cache), and the discharge with its
              element registry
  - :current  addr -> {kind f}: the :on-commit and :on-commit-deferred
              fns of the committed tree, whether their setup ran, threw or
              is still queued
  - :deferred the queued deferred setups [{:addr :f :el}], in enqueue order
  - :next :posted?  the stored delivery and whether a flush is posted
  - :w-done :t-done  (JVM) promises delivered once W and T are done, also
              when they throw; nil on CLJS
  - :rev      an atom {:revision n :deferred n :waiters [...]}: the
              committed render revision, bumped once per commit, the count
              of deferred flushes, and their waiters

  Commit effects (addendum §3.8.2-§3.8.6), each (fn [el]) that may return
  a cleanup:
  - `:ref` is the lifetime hook: it runs when its element is created, once
    the commit's DOM writes have landed, post-order; it is read only then.
    If it returns no cleanup, its cleanup is `(f nil)` with the `f` that ran.
  - `:on-commit` runs after the commit's refs, in the walk's post-order. It
    re-runs when the fn committed at its address is not identical to the
    last one: identity, not deps.
  - `:on-commit-deferred` is the same in a later macrotask (the
    discharge's `defer!`), in enqueue order; a replaced entry moves to the
    end. It yields the task first; it promises no paint.
  Cleanups run in passes, each newest first by setup history: one pass per
  removed subtree, in walk order, while it is still attached; then one for
  the hooks that re-run. All cleanups of a commit run before any setup of
  it. A setup or cleanup that throws is reported (:dom/effect-error) and the
  commit goes on; a throwing setup registers no cleanup and is retried only
  for a new fn. Effects run with `core/with-world` of the mount's world and
  may write its sources; the writes propagate after the item.

  Event handlers (addendum §3.8.9-§3.8.10): the mount registers every
  :on-* handler wrapped so that it runs under `core/with-world` of the
  mount's world (what `batch` captures); the attr cache keeps the raw fn
  for diffing. After a handler on a controlled element (committed :value or
  :checked) returns, the wrapper restores the element's DOM property to the
  committed attr, but only when the root has settled and the mount has
  committed its newest delivery before the wrapper returns (an inline world
  within the budget); otherwise an expiry token makes the late paths do
  nothing.

  A commit that fails in the walk (a DOM or cache failure) runs no new
  setup, claims the ledger, clears the container and leaves the mount
  :failed; the next delivery mounts from scratch.

  `render!` returns an opaque `Mount`. The public names are `render!`,
  `batch` and the mount operations `stop!`, `unmount!`, `phase`, `error`,
  `revision` and `on-revision`. The `Mount` factory, `PMountHost`, the
  `MountDischarge` type and its factory are not API."
  (:require [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.dom.discharge :as disch]
            [org.replikativ.spindel.impl.dom.cache :as cache]
            [org.replikativ.spindel.impl.dom.commit :as commit]
            [org.replikativ.spindel.impl.rows :as rw]
            [clojure.string :as str]
            [replikativ.logging :as log])
  #?(:cljs (:require-macros [org.replikativ.spindel.dom.render])))

;; ---------------------------------------------------------------------------
;; What a mount needs of its discharge besides PDischarge

(defprotocol ^:no-doc PMountHost
  (^:no-doc defer! [d f]
    "Runs `f` later, in a macrotask of its own (JVM: on the host executor,
     or once on a fresh thread if it refuses `f`).")
  (^:no-doc clear-container! [d container]
    "Removes every child of `container`.")
  (^:no-doc dom-prop [d el k]
    "The live DOM property `k` (:value, :checked) of `el`.")
  (^:no-doc set-dom-prop! [d el k v]
    "Writes the DOM property `k` of `el`."))

(extend-protocol PMountHost
  #?(:clj Object :cljs default)
  (defer! [_ f]
    #?(:clj (hs/execute-surely! (hs/executor) f)
       :cljs (hs/macrotask! f))
    nil)
  (clear-container! [_ container]
    #?(:clj nil
       :cljs (when container (set! (.-innerHTML container) "")))
    nil)
  (dom-prop [_ el k]
    #?(:clj nil
       :cljs (case k :value (.-value el) :checked (.-checked el))))
  (set-dom-prop! [_ el k v]
    #?(:clj nil
       :cljs (case k :value (set! (.-value el) v) :checked (set! (.-checked el) v)))
    nil))

;; ---------------------------------------------------------------------------
;; The render revision (§5.3): register-or-return and bump-and-take are
;; each one swap on one atom, so no wakeup is lost

(defn- new-rev [] (atom {:revision 0 :deferred 0 :waiters []}))

(defn- on-rev!
  "Calls `(f :ok)` once `(kind @rev)` reaches `n`, at once when it has;
   `(f ::unmounted)` when the mount is torn down first. Every delivery
   path, the immediate ones too, claims the registration's flag first
   (§4.3), so `f` runs at most once. Returns the withdrawal: it takes the
   flag, so no claim succeeds after it returns, and drops the waiter."
  [rev kind n f]
  (let [claim (atom false)
        g (fn [x] (when (compare-and-set! claim false true) (f x)))
        [old _] (swap-vals! rev (fn [r]
                                  (if (or (::closed r) (>= (get r kind 0) n))
                                    r
                                    (update r :waiters conj [kind n g claim]))))]
    (cond (::closed old) (g ::unmounted)
          (>= (get old kind 0) n) (g :ok))
    (fn []
      (reset! claim true)
      (swap! rev update :waiters (fn [ws] (filterv #(not (identical? claim (nth % 3))) ws)))
      nil)))

(defn- ack!
  "Calls waiter `f` with `x`, isolated: a waiter is acknowledgement code,
   and its throw must not cut short the commit or teardown that calls it,
   nor the other waiters."
  [f x]
  (try (f x)
       (catch #?(:clj Throwable :cljs :default) t
         (log/error :render/waiter-error {:error t})))
  nil)

(defn- bump-rev! [rev kind]
  (let [due? (fn [r [k n _]] (and (= k kind) (<= n (get r kind))))
        [old new] (swap-vals! rev (fn [r]
                                    (let [r (update r kind (fnil inc 0))]
                                      (assoc r :waiters (filterv #(not (due? r %)) (:waiters r))))))]
    (doseq [[_ _ f :as w] (:waiters old) :when (due? new w)]
      (ack! f :ok))))

(defn- close-rev! [rev]
  (let [[old _] (swap-vals! rev assoc ::closed true :waiters [])]
    (doseq [[_ _ f] (:waiters old)] (ack! f ::unmounted))))

;; ---------------------------------------------------------------------------
;; Reading a mount (tests, tooling)

(defn- mount-tag
  "A mount's printed form: its phase only, never its root, world or state."
  [state]
  (str "#mount[" (name (:phase @state)) "]"))

(deftype Mount [state]
  #?@(:cljs [IPrintWithWriter
             (-pr-writer [_ w _] (-write w (mount-tag state)))]))
#?(:clj (alter-meta! #'->Mount assoc :no-doc true))
#?(:clj (defmethod print-method Mount [^Mount m ^java.io.Writer w] (.write w ^String (mount-tag (.-state m)))))

(defn- state-of [mount] (.-state ^Mount mount))

(defn phase
  "The mount's lifecycle phase: :pending :committing :mounted :failed
   :stopped :tearing-down or :unmounted."
  [mount]
  (:phase @(state-of mount)))
(defn ^:no-doc committed "The committed vdom, nil before a commit and after teardown." [mount] (:current-vdom @(state-of mount)))
(defn ^:no-doc ledger "The ledger: addr -> {kind {:cleanup :seq}}." [mount] (:ledger @(state-of mount)))
(defn error "The last error delivery shown, nil after a successful commit." [mount] (:error @(state-of mount)))
(defn ^:no-doc store "The mount's commit store." [mount] (:store @(state-of mount)))
(defn revision "The committed render revision." [mount] (:revision @(:rev @(state-of mount))))
(defn ^:no-doc deferred-revision "How many deferred-effect flushes have ended." [mount] (:deferred @(:rev @(state-of mount))))

(defn ^:no-doc clean?
  "Whether the mount holds no committed tree, caches or effects."
  [mount]
  (let [s @(state-of mount)]
    (and (nil? (:current-vdom s))
         (empty? (:ledger s))
         (empty? (:current s))
         (empty? (:deferred s))
         (cache/store-empty? (:store s)))))

(defn on-revision
  "Calls `(cb :ok)` once the mount's render revision is at least `n`, or
   `(cb ::unmounted)` when it is torn down first: exactly once unless
   withdrawn (§4.3: one claim). When the revision is already reached or
   the mount already torn down, `cb` runs at once on the calling thread,
   before this returns; otherwise on the thread that commits the revision
   (under the world's gate) or runs the teardown. Returns a withdrawal, a fn of
   no arguments: after it returns no delivery starts (one already started
   may finish), and the mount no longer holds `cb`. Withdrawing again does
   nothing."
  [mount n cb]
  (on-rev! (:rev @(state-of mount)) :revision n cb))

(defn ^:no-doc on-deferred
  "As `on-revision`, for the count of ended deferred-effect flushes (the
   completion barrier of `:on-commit-deferred`)."
  [mount n cb]
  (on-rev! (:rev @(state-of mount)) :deferred n cb))

#?(:clj
   (defn ^:no-doc await-revision
     "Blocks until the render revision is at least `n`: :ok, ::unmounted, or
      ::timeout after `timeout-ms`."
     [mount n timeout-ms]
     (let [p (promise)]
       (on-revision mount n #(deliver p %))
       (deref p timeout-ms ::timeout))))

#?(:clj
   (defn ^:no-doc await-deferred
     "Blocks until `n` deferred-effect flushes have ended: :ok, ::unmounted,
      or ::timeout after `timeout-ms`."
     [mount n timeout-ms]
     (let [p (promise)]
       (on-deferred mount n #(deliver p %))
       (deref p timeout-ms ::timeout))))

;; ---------------------------------------------------------------------------
;; Running user code

(defn- released? [x] (hs/condition? x :released))

(defn- world
  "The mount's world, nil once it completed (its anchor is cleared)."
  [m]
  (aget ^objects (:anchor @m) 0))

(defn- run-user!
  "Calls `(f)`, user code of the mount, under `core/with-world` of `w`
   (the mount's world by default). A throw is reported (:dom/effect-error)
   and recorded under test collection. Returns [true value] or [false nil]."
  ([m addr kind f] (run-user! m addr kind f (world m)))
  ([_m addr kind f w]
   (try [true (engine/with-world w (f))]
        (catch #?(:clj Throwable :cljs :default) t
          (log/error :dom/effect-error {:addr addr :kind kind :error t})
          (disch/record-violation! :effect-error {:addr addr :kind kind :error t})
          [false nil]))))

;; ---------------------------------------------------------------------------
;; The ledger

(defn- register! [m addr kind cleanup]
  (swap! m (fn [s] (let [n (inc (:seq s))]
                     (-> s (assoc :seq n) (assoc-in [:ledger addr kind] {:cleanup cleanup :seq n}))))))

(defn- claim!
  "Claims the ledger entry of `addr` `kind`, if it is still there: dissocs
   it, then calls its cleanup in world `w`."
  [m addr kind w]
  (let [[old _] (swap-vals! m (fn [s]
                                (let [es (dissoc (get-in s [:ledger addr]) kind)]
                                  (if (empty? es)
                                    (update s :ledger dissoc addr)
                                    (assoc-in s [:ledger addr] es)))))]
    (when-let [{:keys [cleanup]} (get-in old [:ledger addr kind])]
      (when cleanup (run-user! m addr kind cleanup w)))))

(defn- cleanup-pass!
  "One cleanup pass: claims the ledger entries of `addrs` (all when nil),
   newest first, each cleanup run in world `w` (the mount's by default)."
  ([m addrs] (cleanup-pass! m addrs (world m)))
  ([m addrs w]
   (let [l (:ledger @m)
         es (for [[a kinds] (if addrs (select-keys l addrs) l)
                  [k {:keys [seq]}] kinds]
              [a k seq])]
     (doseq [[a k] (sort-by #(nth % 2) > es)]
       (claim! m a k w)))))

(defn- setup!
  "Runs setup `f` of `addr` `kind` on `el` and registers its cleanup if it
   succeeds."
  [m addr kind f el]
  (let [[ok? c] (run-user! m addr kind #(f el))]
    (when ok?
      (register! m addr kind (cond (fn? c) c
                                   (= kind :ref) #(f nil)
                                   :else nil)))))

(defn- unmount-requested?
  "Whether an unmount is claimed (T exists, maybe parked): the setups after
   the running one are skipped."
  [m]
  (some? (get-in @m [:obs :T])))

(defn- removal-pass!
  "The cleanup pass of a removed subtree with addresses `addrs`, run while
   it is still attached: its queued deferred setups are dropped and its
   committed hooks forgotten, then its entries are claimed newest first."
  [m addrs]
  (let [as (set addrs)]
    (swap! m (fn [s] (-> s
                         (update :deferred (fn [q] (filterv #(not (as (:addr %))) q)))
                         (update :current #(apply dissoc % as)))))
    (cleanup-pass! m as)))

;; ---------------------------------------------------------------------------
;; Mount, update, teardown

(defn- root-replaced?
  "Whether the new root cannot be reconciled with the mounted one, so the
   whole tree is replaced: another tag, address or key, or a root without
   an address (a fragment or text root has no element to reconcile in
   place, so it is replaced on every commit)."
  [current-vdom new-vdom]
  (boolean (and current-vdom new-vdom
                (or (nil? (:addr new-vdom))
                    (not (disch/reconcilable? current-vdom new-vdom))))))

(defn- attach! [d container root]
  (when (and container root)
    (if (vector? root)
      (doseq [r root] (disch/append-child! d container r))
      (disch/append-child! d container root))))

(defn- mount-initial! [m v]
  (let [{:keys [discharge container store]} @m]
    (clear-container! discharge container)
    (attach! discharge container (disch/render-initial! discharge v))
    (commit/seed-subtree-caches! store v)))

(defn- mount-update! [m v]
  (let [{:keys [discharge container store current-vdom]} @m]
    (if (root-replaced? current-vdom v)
      (do (disch/call-refs-on-unmount! current-vdom)
          (let [root (disch/render-initial! discharge v)]
            (clear-container! discharge container)
            (attach! discharge container root))
          (commit/seed-subtree-caches! store v)
          (commit/retire-dead! discharge store current-vdom v))
      (commit/commit-update! discharge store current-vdom v))))

(defn- unobserve!
  "Withdraws the mount's observation, exactly once (render! may store the
   unobserve fn after a first commit already stopped the mount), and drops
   the root: the mount no longer holds the root's alias."
  [m]
  (let [[old _] (swap-vals! m assoc :unobserved? true :unobserve nil :root nil)]
    (when-not (:unobserved? old)
      (when-let [u (:unobserve old)] (u)))))

;; A stop or unmount is one or two obligations of the mount (:obs): W, the
;; withdrawal of the observation, and T, the teardown, which runs after W.
;; Each is :parked (claimed while the mount is :busy), :after-W (T only),
;; :queued, :running or :done. Whoever makes one :queued dispatches it
;; through `engine/after-gate!`: as an after-gate action under a gate, at
;; once elsewhere. A run is a CAS :queued -> :running, so each runs once.

(defn- slot-of [kind] (if (= kind :unmount) :T :W))

(defn- t-state
  "The state of a T that may run: :queued once W is done, else :after-W."
  [s]
  (if (= :done (get-in s [:obs :W :st])) :queued :after-W))

(defn- obligation-phase
  "The phase the obligations of mount state `s` give, nil without any."
  [s]
  (cond (get-in s [:obs :T]) :tearing-down
        (get-in s [:obs :W]) :stopped))

(defn- ended?
  "Whether the mount takes no more deliveries: a stop or unmount is claimed."
  [s]
  (some? (get-in s [:obs :W])))

(declare run-obligation!)

(defn- dispatch! [m slot] (engine/after-gate! #(run-obligation! m slot)))

(defn- claim-step
  "R1, the claim of a stop or unmount in mount state `s`: [s' runnable].
   A duplicate (its obligation exists) changes nothing. An unmount also
   claims W when it is absent. While the mount is :busy the new
   obligations are :parked; otherwise W is :queued and T is `t-state`.
   `tk` is the claimant's ticket (T's outcome), nil for a caller that does
   not wait."
  [s kind tk]
  (if (get-in s [:obs (slot-of kind)])
    [s nil]
    (let [busy (:busy s)
          t? (= kind :unmount)
          new-w? (nil? (get-in s [:obs :W]))
          s (cond-> s new-w? (assoc-in [:obs :W] {:st (if busy :parked :queued)}))
          s (cond-> s t? (assoc-in [:obs :T] {:st (if busy :parked (t-state s)) :tk tk}))
          s (cond-> (assoc s :next nil)
              t? (assoc :deferred [] :restore-pending [])
              (not busy) (assoc :phase (obligation-phase s)))]
      [s (cond-> []
           (and new-w? (= :queued (get-in s [:obs :W :st]))) (conj :W)
           (and t? (= :queued (get-in s [:obs :T :st]))) (conj :T))])))

(defn- claim-obligation!
  "Claims a stop or unmount (`claim-step`) and dispatches what it made
   runnable."
  [m kind tk]
  (let [[old _] (swap-vals! m #(first (claim-step % kind tk)))]
    (doseq [slot (second (claim-step old kind tk))] (dispatch! m slot))))

(defn- end-busy-step
  "The end of the mount's user code: clears :busy and makes its parked
   obligations runnable; without any the phase becomes `phase` (when
   given). [s' runnable]."
  [s phase]
  (let [s (assoc s :busy false)
        w? (= :parked (get-in s [:obs :W :st]))
        t? (= :parked (get-in s [:obs :T :st]))
        s (cond-> s w? (assoc-in [:obs :W :st] :queued))
        s (cond-> s t? (assoc-in [:obs :T :st] (t-state s)))
        op (obligation-phase s)
        s (cond op (assoc s :phase op) phase (assoc s :phase phase) :else s)]
    [s (cond-> []
         w? (conj :W)
         (and t? (= :queued (get-in s [:obs :T :st]))) (conj :T))]))

(defn- end-busy!
  "The busy epilogue, run in `finally`: dispatches the parked obligations."
  [m phase]
  (let [[old _] (swap-vals! m #(first (end-busy-step % phase)))]
    (doseq [slot (second (end-busy-step old phase))] (dispatch! m slot))))

(defn- finish!
  "The end of a commit: the busy epilogue."
  [m ok?]
  (end-busy! m (if ok? :mounted :failed)))

(defn- run-w!
  "W: withdraws the observation. Its `finally` marks W done, then makes an
   :after-W T runnable, exactly once."
  [m]
  (try (unobserve! m)
       (finally
         (let [[old _] (swap-vals! m (fn [s]
                                       (cond-> (assoc-in s [:obs :W :st] :done)
                                         (= :after-W (get-in s [:obs :T :st]))
                                         (assoc-in [:obs :T :st] :queued))))]
           #?(:clj (deliver (:w-done old) true))
           (when (= :after-W (get-in old [:obs :T :st])) (dispatch! m :T))))))

(defn- report-teardown!
  "Reports a teardown's throw that no caller receives. Never throws, as
   the engine's reporter: a throwing logging backend can neither cut T
   short nor replace a caller's own throw."
  [ex]
  (try (log/error :render/teardown-failed {:error ex})
       (catch #?(:clj Throwable :cljs :default) _ nil))
  nil)

(defn- publish!
  "R5: T's outcome, ::ok or {::failed thrown} (whatever was thrown, nil
   and false too). A failure goes to its claimant while the claimant still
   waits (its ticket :waiting -> [::handed thrown]), else it is reported."
  [m outcome]
  (when (map? outcome)
    (let [ex (::failed outcome)
          tk (get-in @m [:obs :T :tk])]
      (when-not (and tk (compare-and-set! tk :waiting [::handed ex]))
        (report-teardown! ex)))))

(defn- run-t!
  "T, the teardown (§3.5): the cleanups, all in the world captured once at
   its start (also when the world completes meanwhile), then the
   discharge. A discharge that throws may leave the DOM attached. Its
   outcome is published first; then the waiters are settled with
   ::unmounted, the phase is :unmounted and T is done."
  [m]
  (let [w (world m)
        outcome (volatile! ::ok)]
    (try
      (let [addrs (keys (:ledger @m))]
        (cleanup-pass! m nil w)
        (try
          (let [{:keys [discharge container store current-vdom]} @m]
            (doseq [a (into (commit/tree-addrs current-vdom) addrs)]
              (disch/remove-element! discharge a))
            (clear-container! discharge container)
            (cache/reset-store! store))
          (catch #?(:clj Throwable :cljs :default) t (vreset! outcome {::failed t}))))
      (finally
        (swap! m assoc :ledger {} :current {} :current-vdom nil :deferred [] :restore-pending [])
        (try (publish! m @outcome)
             (finally
               (try (close-rev! (:rev @m))
                    (finally
                      (swap! m (fn [s] (-> s (assoc :phase :unmounted) (assoc-in [:obs :T :st] :done))))
                      #?(:clj (deliver (:t-done @m) true))))))))))

(defn- run-obligation!
  "R3: runs obligation `slot` if it is :queued, claimed by one CAS to
   :running, inside engine dispatch."
  [m slot]
  (engine/dispatching
   (fn []
     (let [queued? #(= :queued (get-in % [:obs slot :st]))
           [old _] (swap-vals! m #(if (queued? %) (assoc-in % [:obs slot :st] :running) %))]
       (when (queued? old)
         (if (= slot :W) (run-w! m) (run-t! m)))))))

#?(:cljs
   (defn- show-overlay!
     "Dev builds (goog.DEBUG): a visible surface for an error delivery, which
      otherwise freezes the UI at the last frame with one log line."
     [container error]
     (when (and ^boolean js/goog.DEBUG container (.-querySelector container))
       (let [existing (.querySelector container "[data-spindel-render-error]")
             el (or existing (.createElement (.-ownerDocument container) "div"))]
         (set! (.-cssText (.-style el))
               (str "position:fixed;left:8px;right:8px;bottom:8px;z-index:99999;"
                    "background:#3b0d0d;color:#ffb4b4;border:1px solid #a33;"
                    "border-radius:6px;padding:10px 14px;font:12px/1.5 monospace;"
                    "max-height:40vh;overflow:auto;white-space:pre-wrap;"))
         (.setAttribute el "data-spindel-render-error" "true")
         (set! (.-textContent el)
               (str "spindel render error: the UI shows the last committed frame\n"
                    (or (some-> error .-message) error)
                    (when-let [st (some-> error .-stack)] (str "\n\n" st))))
         (when-not existing (.appendChild container el))))))

#?(:cljs
   (defn- clear-overlay! [container]
     (when-let [el (and container (.-querySelector container)
                        (.querySelector container "[data-spindel-render-error]"))]
       (.remove el))))

(defn- show-error! [m e]
  (log/error :render/error {:error e})
  (swap! m assoc :error e)
  #?(:cljs (show-overlay! (:container @m) e)))

(defn- fail!
  "Failure cleanup (§3.5): the walk threw. No new setup has run. The phase
   is still :committing, so a request a cleanup makes is held."
  [m e rendered]
  (log/error :render/commit-failed {:error e})
  (try
    (let [addrs (keys (:ledger @m))]
      (cleanup-pass! m nil)
      (let [{:keys [discharge container store current-vdom]} @m]
        (doseq [a (concat (commit/tree-addrs current-vdom) (keys @rendered) addrs)]
          (disch/remove-element! discharge a))
        (clear-container! discharge container)
        (cache/reset-store! store)))
    (finally
      (swap! m assoc :ledger {} :current {} :deferred [] :current-vdom nil :error e))))

(defn- walk-hooks
  "The discharge hooks of one commit: a created element is collected for
   its setups after the walk; a removed subtree gets its cleanup pass now,
   while it is still attached."
  [m ctx]
  {:created (fn [vnode el] (vswap! ctx (fn [c] (-> c
                                                   (update :created conj [vnode el])
                                                   (update :visits conj [vnode el true])))))
   :removed (fn [vnode] (removal-pass! m (commit/tree-addrs vnode)))})

(defn- leave-hook
  "commit/*leave* for one commit: an element reconciled in place is visited
   when the walk leaves it."
  [m ctx]
  (fn [vnode]
    (vswap! ctx update :visits conj
            [vnode (disch/get-element (:discharge @m) (:addr vnode)) false])))

(def ^:private commit-kinds [:on-commit :on-commit-deferred])

(defn- hooks-of [vnode] (into {} (keep (fn [k] (when-let [f (get vnode k)] [k f]))) commit-kinds))

(declare flush-deferred!)

(defn- defer-flush!
  "Schedules the mount's deferred flush, once while one is pending."
  [m]
  (let [[old _] (swap-vals! m assoc :defer-posted? true)]
    (when-not (:defer-posted? old)
      (let [{:keys [discharge]} old]
        (defer! discharge
                (fn []
                  (try (some-> (world m) (engine/host! #(flush-deferred! m)))
                       (catch #?(:clj Throwable :cljs :default) t
                         (when-not (released? t) (log/error :render/deferred-refused {:error t}))))))))))

(defn- run-effects!
  "Steps 2-5 of a commit that succeeded (addendum §3.8.3): the re-run pass,
   the refs of the created elements, the on-commit setups, and the deferred
   queue. An unmount requested by a cleanup lets the pass finish and stops
   every later setup."
  [m {:keys [created visits]}]
  (let [created-addrs (into #{} (keep (comp :addr first)) created)
        visits (filterv (fn [[vn _ new?]] (and (:addr vn) (or new? (not (created-addrs (:addr vn)))))) visits)
        cur (:current @m)
        rerun (for [[vn _ new?] visits :when (not new?)
                    k commit-kinds
                    :when (not (identical? (get vn k) (get-in cur [(:addr vn) k])))]
                [(:addr vn) k])
        rerun-set (set rerun)
        runs? (fn [[vn _ new?] k] (and (get vn k) (or new? (rerun-set [(:addr vn) k]))))]
    ;; every committed hook is recorded, whether its setup runs, throws or waits
    (swap! m update :current
           (fn [c] (reduce (fn [c [vn]] (let [hs (hooks-of vn)]
                                          (if (seq hs) (assoc c (:addr vn) hs) (dissoc c (:addr vn)))))
                           c visits)))
    ;; 2. the re-run pass: queued deferred setups that never ran are dropped
    (swap! m update :deferred (fn [q] (filterv #(not (rerun-set [(:addr %) :on-commit-deferred])) q)))
    (let [l (:ledger @m)]
      (doseq [[a k] (sort-by #(get-in l (conj % :seq)) > (filter #(get-in l %) rerun))]
        (claim! m a k (world m))))
    ;; 3. the refs of the created elements, in creation order
    (doseq [[vnode el] created
            :let [f (:ref vnode)]
            :when f
            :while (not (unmount-requested? m))]
      (setup! m (:addr vnode) :ref f el))
    ;; 4. on-commit, post-order of the walk
    (doseq [[vn el :as v] visits
            :when (runs? v :on-commit)
            :while (not (unmount-requested? m))]
      (setup! m (:addr vn) :on-commit (:on-commit vn) el))
    ;; 5. on-commit-deferred: queued, a replaced entry at the end
    (when-not (unmount-requested? m)
      (let [es (for [[vn el :as v] visits :when (runs? v :on-commit-deferred)]
                 {:addr (:addr vn) :f (:on-commit-deferred vn) :el el})]
        (when (seq es)
          (let [as (set (map :addr es))]
            (swap! m update :deferred (fn [q] (into (filterv #(not (as (:addr %))) q) es))))
          (defer-flush! m))))))

(defn- commit!
  "Commits `v`, after `flush-step` claimed :busy (and :committing). The
   whole claimed step, failure recovery and overlay work included, ends in
   one unconditional epilogue (`finish!`) that ends the claim and takes the
   request slot, also when the recovery or the effects throw."
  [m v initial?]
  (let [rendered (atom {})
        ctx (volatile! {:created [] :visits []})
        ok? (volatile! false)]
    (try
      (if (try
            (binding [disch/*rendered-addrs* rendered
                      disch/*mount-hooks* (walk-hooks m ctx)
                      commit/*leave* (leave-hook m ctx)]
              (when-let [dead (if initial? (mount-initial! m v) (mount-update! m v))]
                (swap! m update :current #(apply dissoc % dead))))
            true
            (catch #?(:clj Throwable :cljs :default) e
              (fail! m e rendered)
              false))
        (do (vreset! ok? true)
            (swap! m assoc :current-vdom v :error nil)
            #?(:cljs (clear-overlay! (:container @m)))
            (run-effects! m @ctx)
            (bump-rev! (:rev @m) :revision))
        #?(:cljs (show-overlay! (:container @m) (:error @m))))
      (finally (finish! m @ok?)))))

;; ---------------------------------------------------------------------------
;; Controlled-input restore, the synchronous subset (addendum §3.8.10)

(defn- calling-thread [] #?(:clj (Thread/currentThread) :cljs true))
(defn- on-thread? [t] #?(:clj (identical? t (Thread/currentThread)) :cljs true))

(defn- live? [[_ _ _ token owner]]
  (and (= :live @token) (on-thread? owner)))

(defn- restorable?
  "Whether entry [a el k token owner] may still restore: the token is live
   (its wrapper has not returned), the mount is :mounted and the registry
   still maps `a` to the identical `el`."
  [m [a el :as entry]]
  (let [{:keys [phase discharge]} @m]
    (and (live? entry) (= :mounted phase) (identical? el (disch/get-element discharge a)))))

(defn- restore!
  "Restores the DOM property of entry [a el k token owner] to the committed
   attr, when it is still restorable."
  [m [a el k token :as entry]]
  (let [{:keys [discharge store]} @m]
    (when (restorable? m entry)
      (let [v (get (cache/get-attr-cache store a) k)
            want (if (= k :value) (str (if (nil? v) "" v)) (boolean v))]
        (when (not= want (dom-prop discharge el k))
          (set-dom-prop! discharge el k want))
        (reset! token :done)))))

(defn- restore-pending!
  "After a flush: the restores the wait's callback left for it."
  [m]
  (let [[old _] (swap-vals! m assoc :restore-pending [])]
    (doseq [entry (:restore-pending old)] (restore! m entry))))

(defn- settled-cb
  "The wait's callback, under the gate: restores at once, or after the
   flush of the delivery the mount still holds."
  [m entry]
  (fn [_ _]
    (when (restorable? m entry)
      (if (some? (:next @m))
        (swap! m update :restore-pending conj entry)
        (restore! m entry)))))

(defn- event-target [e el]
  #?(:clj (if (map? e) (get e :target el) el)
     :cljs (or (some-> e .-target) el)))

(defn- restore-controlled!
  "After a handler returned: if its event targeted a controlled element of
   the mount, waits for the root and restores the element, synchronously
   only (token :live -> :done); a wait not done before this returns is
   expired and withdrawn."
  [m e el]
  (let [{:keys [phase discharge store root]} @m
        target (event-target e el)
        a (some-> (:el->addr discharge) (hs/mget target))
        attrs (when a (cache/get-attr-cache store a))
        k (cond (contains? attrs :value) :value (contains? attrs :checked) :checked)]
    (when (and k root (= :mounted phase))
      (let [token (atom :live)
            withdraw (engine/value-async root (settled-cb m [a target k token (calling-thread)]))]
        (when (compare-and-set! token :live :expired)
          (withdraw))))))

(defn- handler? [k v]
  (and (fn? v) (keyword? k) (str/starts-with? (name k) "on")))

(defn- wrap-handler
  "A handler as the mount registers it: run with the mount's world bound,
   then the controlled-input restore."
  [m el f]
  (fn [e]
    (let [r (engine/with-world (world m) (f e))]
      (restore-controlled! m e el)
      r)))

(deftype ^:no-doc MountDischarge [d m el->addr]
  disch/PDischarge
  (create-element! [_ vnode] (disch/create-element! d vnode))
  (create-text! [_ text] (disch/create-text! d text))
  (set-attribute! [_ el k v] (disch/set-attribute! d el k (if (handler? k v) (wrap-handler m el v) v)))
  (remove-attribute! [_ el k] (disch/remove-attribute! d el k))
  (append-child! [_ p c] (disch/append-child! d p c))
  (insert-child! [_ p c i] (disch/insert-child! d p c i))
  (remove-child! [_ p i] (disch/remove-child! d p i))
  (replace-child! [_ p c i] (disch/replace-child! d p c i))
  (move-child! [_ p from to] (disch/move-child! d p from to))
  (child-index-of [_ p c] (disch/child-index-of d p c))
  (set-text-content! [_ el text] (disch/set-text-content! d el text))
  (get-element [_ addr] (disch/get-element d addr))
  (set-element! [_ addr el]
    (when-let [old (disch/get-element d addr)] (hs/mdel! el->addr old))
    (hs/mput! el->addr el addr)
    (disch/set-element! d addr el))
  (remove-element! [_ addr]
    (when-let [old (disch/get-element d addr)] (hs/mdel! el->addr old))
    (disch/remove-element! d addr))
  (remove-children-range! [_ p start n] (disch/remove-children-range! d p start n))
  (insert-children! [_ p cs start] (disch/insert-children! d p cs start))

  PMountHost
  (defer! [_ f] (defer! d f))
  (clear-container! [_ container] (clear-container! d container))
  (dom-prop [_ el k] (dom-prop d el k))
  (set-dom-prop! [_ el k v] (set-dom-prop! d el k v))

  #?(:clj clojure.lang.ILookup :cljs ILookup)
  (#?(:clj valAt :cljs -lookup) [_ k] (when (= k :el->addr) el->addr))
  (#?(:clj valAt :cljs -lookup) [_ k nf] (if (= k :el->addr) el->addr nf)))
#?(:clj (doseq [v [#'->MountDischarge]] (alter-meta! v assoc :no-doc true)))

(defn- mount-discharge
  "The mount's view of `d`: handlers wrapped, and an element -> address
   index next to the registry."
  [d m]
  (->MountDischarge d m #?(:clj (java.util.Collections/synchronizedMap (java.util.IdentityHashMap.))
                           :cljs (js/Map.))))

;; ---------------------------------------------------------------------------
;; The deferred flush (addendum §3.8.2-§3.8.4)

(defn- finish-deferred!
  "The deferred flush's epilogue, run unconditionally: the busy epilogue,
   so no parked stop or unmount is left behind."
  [m]
  (end-busy! m nil))

(defn- flush-deferred!
  "The mount's deferred flush, a host item of its world: runs the queued
   deferred setups in enqueue order. After :stop! it still runs (its frame
   is on screen); after a teardown the queue is empty. A stop or unmount a
   setup asks for is parked until the flush ends; an unmount stops the
   rest."
  [m]
  (let [runs? (fn [s] (and (not (:busy s)) (contains? #{:mounted :stopped} (:phase s))))
        [old _] (swap-vals! m (fn [s] (cond-> (assoc s :defer-posted? false) (runs? s) (assoc :busy true))))]
    (cond
      ;; a commit's effect ran the deferred work synchronously: after it
      (:busy old) (when (seq (:deferred old)) (defer-flush! m))
      (runs? old)
      (try
        (loop []
          (when-not (unmount-requested? m)
            (let [[old _] (swap-vals! m update :deferred #(if (seq %) (subvec % 1) %))]
              (when-let [{:keys [addr f el]} (first (:deferred old))]
                (setup! m addr :on-commit-deferred f el)
                (recur)))))
        (finally (finish-deferred! m)))))
  (bump-rev! (:rev @m) :deferred))

;; ---------------------------------------------------------------------------
;; Deliveries and the flush (addendum §3.8.8)

(defn- ignores? [phase] (contains? #{:stopped :tearing-down :unmounted} phase))

(defn- flush-step
  "Takes the stored delivery; a value to commit claims :busy and
   :committing unless the mount ignores deliveries."
  [s]
  (let [[v err?] (:next s)
        s' (assoc s :posted? false :next nil)]
    (if (and (not err?) (some? v) (not (ignores? (:phase s))) (not (ended? s)))
      [(assoc s' :phase :committing :busy true) :commit]
      [s' nil])))

(defn- flush!
  "The mount's flush, a host item of its world: commits the newest stored
   delivery, or shows an error delivery."
  [m]
  (let [[old _] (swap-vals! m (comp first flush-step))
        [v err?] (:next old)]
    (cond
      (second (flush-step old))
      (engine/with-world (world m) (commit! m v (contains? #{:pending :failed} (:phase old))))
      (and err? (not (ignores? (:phase old))) (not (ended? old)))
      (engine/with-world (world m) (show-error! m v)))
    (restore-pending! m)))

(defn- revoked?
  "Whether observe callback error `e` ends the observation: the world's
   release or seal revoked it, or refused it before any edge was made."
  [e]
  (or (released? e) (hs/condition? e :sealed)))

(defn- deliver!
  "The observe callback, under the gate: stores the delivery and posts one
   flush unless one is posted. A revocation stops the mount, which drops
   its root."
  [m v err?]
  (cond
    (and err? (revoked? v)) (do (swap! m assoc :next nil) (claim-obligation! m :stop nil))
    (let [s @m] (or (ignores? (:phase s)) (ended? s))) nil
    :else
    (let [[old _] (swap-vals! m assoc :next [v err?] :posted? true)]
      (when-not (:posted? old)
        (try (engine/send-world! (world m) #(flush! m))
             (catch #?(:clj Throwable :cljs :default) t
               (when-not (released? t) (log/error :render/flush-refused {:error t}))
               (swap! m assoc :next nil :posted? false)
               (claim-obligation! m :stop nil)))))))

(defn- admission-refused?
  "Whether `t` is a world's refusal to admit a host item: released, or a
   frozen savepoint basis."
  [t]
  (or (released? t) (hs/condition? t :frozen)))

(defn- await-done!
  "JVM: waits until obligation `slot` is done. CLJS never waits."
  [m slot]
  #?(:clj (deref (if (= slot :T) (:t-done @m) (:w-done @m)))
     :cljs nil))

(defn- interrupt? [t] #?(:clj (instance? InterruptedException t) :cljs false))

(defn- retire!
  "R5: a free caller leaves with throw `t` before its request completed:
   its ticket becomes :gone, so T reports a later throw. A throw T already
   handed it is consumed: an interrupted caller rethrows it (the interrupt
   status set again); otherwise the caller's own throw (a handoff error)
   wins and the handed one is reported."
  [tk t]
  (let [[old _] (reset-vals! tk :gone)]
    (if (vector? old)
      (if (interrupt? t)
        (do #?(:clj (.interrupt (Thread/currentThread)))
            (throw (second old)))
        (do (report-teardown! (second old))
            (throw t)))
      (throw t))))

(defn- call-claim!
  "R4.4, a free caller (no gate, not in engine dispatch): claims in a host
   item of `w` (`host-call!`), then waits until its obligation is done and
   rethrows a throw T handed it. A world that admits no item (released,
   complete: `w` nil) has the caller claim directly, so the runs happen on
   its own stack (`after-gate!` at once); admission is checked before
   CLJS refuses a world that cannot answer at once (:not-synchronous)."
  [m w kind]
  (let [tk (atom :waiting)
        slot (slot-of kind)]
    (try
      (if (or (nil? w) (engine/released? w))
        (claim-obligation! m kind tk)
        (try (engine/host-call! w #(claim-obligation! m kind tk))
             (catch #?(:clj Throwable :cljs :default) t
               (if (admission-refused? t) (claim-obligation! m kind tk) (throw t)))))
      (await-done! m slot)
      (catch #?(:clj Throwable :cljs :default) t (retire! tk t)))
    (let [o @tk]
      (when (vector? o) (reset! tk :taken) (throw (second o))))))

(defn- send-claim!
  "R4.3, a caller in engine dispatch: claims in an item sent to `w`
   (`send-world!`) and returns at once. A world that admits no item
   (released, complete: `w` nil) has it claim directly, its runs after
   the gate it holds. Any other throw (a handoff after the enqueue)
   propagates; the admitted item keeps the claim."
  [m w kind]
  (if (nil? w)
    (claim-obligation! m kind nil)
    (try (engine/send-world! w #(claim-obligation! m kind nil))
         (catch #?(:clj Throwable :cljs :default) t
           (if (admission-refused? t) (claim-obligation! m kind nil) (throw t))))))

(defn- request-from-host!
  "A stop or unmount from `stop!`/`unmount!`, routed by the innermost
   world this thread processes (R4)."
  [m kind]
  (let [w (world m)]
    (if (and w (identical? w (engine/processing-world)))
      ;; 1. inside the mount's world (its finalizer too): claim here, the
      ;; runs follow its gate
      (claim-obligation! m kind nil)
      (do
        ;; 2. a finalizer of another world: refused before any claim
        (engine/refuse-in-finalizer!)
        (cond
          ;; a duplicate: its obligation exists
          (get-in @m [:obs (slot-of kind)])
          (when-not (engine/in-dispatch?) (await-done! m (slot-of kind)))
          ;; 3. in engine dispatch: never waits
          (engine/in-dispatch?) (send-claim! m w kind)
          ;; 4. a free caller
          :else (call-claim! m w kind)))))
  nil)

(defn stop!
  "Ends the mount's updates and keeps its DOM: withdraws its observation,
   outside any gate. Asked for while the mount runs user code (a ref, a
   cleanup), it runs when that code returns. Returns nil.

   A caller that is not in engine dispatch, also one with only `with-world`
   bound, returns once the withdrawal has run, also when another caller's
   stop or unmount ran it: the JVM caller waits; on CLJS a world that
   cannot run the request at once refuses with
   :org.replikativ.spindel.core/invalid :not-synchronous. A caller in
   engine dispatch (inside a world, a callback, a cleanup, an op start)
   returns at once; the stop runs later. A finalizer of another world's
   run is refused with :org.replikativ.spindel.core/invalid :finalizer."
  [mount]
  (request-from-host! (state-of mount) :stop))

(defn unmount!
  "Tears the mount down: withdraws its observation, then runs its cleanups
   and clears the container, once, outside any gate. Asked for while the
   mount runs user code, it runs when that code returns. Returns nil.

   A caller that is not in engine dispatch, also one with only `with-world`
   bound, returns once the teardown is complete, also when another caller
   asked for it, and the discharge's throw reaches the caller whose request
   started the teardown while it waits (otherwise it is logged). The JVM
   caller waits; on CLJS a world that cannot run the request at once
   refuses with :org.replikativ.spindel.core/invalid :not-synchronous. A
   caller in engine dispatch (inside a world, a callback, a cleanup of
   the teardown itself, an op start) returns at once; the teardown runs
   later. A finalizer of another world's run is refused with
   :org.replikativ.spindel.core/invalid :finalizer."
  [mount]
  (request-from-host! (state-of mount) :unmount))

(defn- stream-refusal []
  (engine/invalid-ex :render! "render! renders a computation or source: a stream is read through its positions"
                     {:kind :stream}))

(defn- known-kind
  "The kind of root handle `h` as world `w` sees it, when the caller can
   address `w` (outside a run, or in `w`'s own run); nil when unknown (an
   alias of a pending reference, or a run of another world)."
  [w h]
  (cond
    (not (engine/in-run?)) (engine/with-world w (engine/handle-kind h))
    (identical? (engine/current-world) w) (engine/handle-kind h)))

(defn- in-frame?
  "Whether the thread running a registration is `render!`'s caller, still
   in the call that marked `frame`."
  [frame]
  #?(:clj (identical? @frame (Thread/currentThread)) :cljs (true? @frame)))

(defn- register-root!
  "The mount's registration, a host item of `w`: the one point where the
   observation's edge is installed or its refusal handled. Observes alias
   `a` and keeps the withdrawal unless the mount already withdrew (then it
   is used at once). A registration `w` refuses (a stream root, a released
   row, a released or sealed world) stops the mount, which drops the
   alias. A release refusal while `render!`'s caller is still in the call
   (`frame`: the registration ran in its own turn) is left in `frame` for
   that caller (§5.0, the calling-frame rule)."
  [m w a frame]
  (when-not (:unobserved? @m)
    (try
      (when (= :stream (engine/handle-kind a)) (throw (stream-refusal)))
      (let [u (engine/with-world w (engine/observe! a (fn [v err?] (deliver! m v err?))))
            ;; the fn holds the root's row (through its edge) and the world:
            ;; dropped on every end (stop, teardown, revocation)
            [old _] (swap-vals! m #(if (:unobserved? %) % (assoc % :unobserve u)))]
        (when (:unobserved? old) (u)))
      (catch #?(:clj Throwable :cljs :default) t
        (let [caller? (and (released? t) (in-frame? frame))]
          (when-not (or caller? (revoked? t)) (log/error :render/observe-refused {:error t}))
          (claim-obligation! m :stop nil)
          (when caller? (vreset! frame t)))))))

(defn render!
  "Renders root handle `h` (a computation or source whose value is a vnode)
   into `container` through `discharge`, in the world `(:world opts)` or
   `(sp/current-world)`, and returns the mount, an opaque `Mount`.

   The mount observes `h`'s alias in that world (`in-world`; a handle of
   another family is refused with :lineage) and holds the alias until its
   observation is withdrawn: by `stop!`, `unmount!`, or its revocation
   (the world's release or seal). The observation is registered by a host
   item of the render world (at once when the world runs it at once); a
   registration the world refuses (a released row, a released or sealed
   world) stops the mount, except a release refused while this call itself
   runs the registration, which is thrown to the caller
   (:org.replikativ.spindel.core/released). A stream root is refused with
   :org.replikativ.spindel.core/invalid: before anything is mounted when
   its kind is known, at registration (stopping the mount) for an alias of a
   pending reference. The mount reaches its world only until the world
   completes.

   The root's value is an element vnode, kept across commits while its
   tag, address and key stay the same and replaced as a whole otherwise. A
   root without an address (`el/fragment`, text) is replaced on every
   commit. A nil value keeps the last frame and commits nothing.

   `stop!` ends the updates and keeps the DOM; `unmount!` tears the mount
   down. The one option is `:world`; an unknown key is refused before
   anything is mounted, a key given as nil is omitted."
  ([container h discharge] (render! container h discharge {}))
  ([container h discharge opts]
   (let [{w-opt :world} (engine/options :render! #{:world} opts)
         w (or w-opt (engine/current-world)
               (throw (ex-info "render!: no world (use sp/with-world or pass :world)" {})))
         ;; §5.0: the root against the requested world, and that world's
         ;; admission for an observation, before anything is allocated
         _ (engine/admit-observation! :render! w h)
         _ (when (= :stream (known-kind w h)) (throw (stream-refusal)))
         a (engine/in-world w h)
         m (atom {:anchor (aget ^objects w rw/W-ANCHOR)
                  :w-done #?(:clj (promise) :cljs nil) :t-done #?(:clj (promise) :cljs nil)
                  :root a :container container
                  :phase :pending :obs nil :busy false
                  :current-vdom nil :store (cache/new-store)
                  :ledger {} :current {} :deferred [] :seq 0
                  :next nil :posted? false :restore-pending []
                  :rev (new-rev)})
         pw (engine/processing-world)]
     (swap! m assoc :discharge (mount-discharge discharge m))
     ;; a caller processing another world registers in `w`'s own host lane:
     ;; a host operation inside that world's run would act on that world
     (let [frame (volatile! #?(:clj (Thread/currentThread) :cljs true))]
       (try
         (if (and pw (not (identical? pw w)))
           (engine/send-world! w #(register-root! m w a frame))
           (engine/host! w #(register-root! m w a frame)))
         (finally
           (when (in-frame? frame) (vreset! frame nil))))
       ;; a release refusal the registration left while this call ran it
       (when-let [e @frame] (throw e)))
     (->Mount m))))

#?(:clj
   (defmacro batch
     "Runs `body` as one host item of the world current at the call, with
      that world bound inside: its writes nest, so nothing propagates between
      them; observation and rendering follow through normal processing. Not
      one turn or one commit: on an inline world within the budget, with no
      asynchronous dependency, two writes give one commit before `batch`
      returns. Inside a world's item (an effect, another batch) it runs at
      once. On a world that is not inline it returns nil at once and the body
      runs later: do event-object work (preventDefault, reading .-value)
      before it. If the body throws, its earlier writes stay."
     [& body]
     `(let [w# (engine/current-world)]
        (engine/host! w# (fn [] (engine/with-world w# ~@body))))))
