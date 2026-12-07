(ns org.replikativ.spindel.tests.sched-explore-test
  "Controlled-scheduling exploration of the JVM host boundary (engine-spec
   §5.0) with `testing.sched`: small scenarios over the engine API, two or
   three host threads, explored exhaustively up to a preemption or delay
   bound and with PCT. Every scenario must be clean and reach a choice
   point at each racing site it declares (:requires); each injected defect
   must be found.

   Depth (system properties): spindel.sched.bound (DFS bound, default 1),
   spindel.sched.pct (PCT runs, default 200), spindel.sched.seed,
   spindel.sched.minutes (deadline per scenario, default 10). The release
   gate runs bound 2, 5000 PCT runs and 40 minutes, in a JVM of its own."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.sched :as sched]))

(def ^:private bound (Long/getLong "spindel.sched.bound" 1))
(def ^:private pct-runs (Long/getLong "spindel.sched.pct" 200))
(def ^:private seed (Long/getLong "spindel.sched.seed" 1))
(def ^:private minutes (Long/getLong "spindel.sched.minutes" 10))

;; ---------------------------------------------------------------------------
;; Helpers

(defn- world
  "A world on a managed executor: unbounded (nil), `n` workers, or :reject."
  [workers]
  (engine/world {:executor (sched/executor workers)}))

(defn- released-ex? [t] (hs/condition? t :released))

(defn- settled-or
  "`(f)`, or ::refused / ::cancelled for the engine's typed refusal or
   cancellation."
  [f]
  (try (f) (catch Throwable t
             (cond (released-ex? t) ::refused
                   (hs/condition? t :cancelled) ::cancelled
                   :else (throw t)))))

(defn- refused-or [f]
  (try (f) (catch Throwable t (if (released-ex? t) ::refused (throw t)))))

(defn- published?
  "Whether `w`'s terminal close report is out: the state `observe-close!`
   subscribes to (a close operation's close result) holds its outcome."
  [w]
  (some? (:outcome @(:result (aget ^objects w rw/W-CLOSE)))))

(defn- show [v]
  (cond (instance? Throwable v) (str (.getName (class v)) ": " (.getMessage ^Throwable v))
        (vector? v) (mapv show v)
        (map? v) (into {} (map (fn [[k x]] [k (show x)])) v)
        :else v))

(defn- report-str [k {:keys [violations] :as f}]
  (str (name k) ": " (pr-str (show violations))
       "\n  schedule " (sched/schedule-str f) " " (pr-str (:schedule f))
       (when-let [p (:pct f)] (str "\n  pct " (pr-str p)))
       "\n  trace tail " (pr-str (take-last 30 (:trace-tail f)))))

(declare scenarios)

(defn- scenario-key
  "The key of scenario `sc` in `scenarios` (it names an aborted run)."
  [sc]
  (some (fn [[k v]] (when (identical? v sc) k)) scenarios))

(defn explore
  "DFS up to `bound` preemptions (or deviations, for a scenario with
   `:mode :delay`), then `pct-runs` PCT runs, with a hard deadline.
   `redefs`: a fn returning an injected defect's redefinitions, called,
   installed and removed with the instrumentation, under its lock. Its own
   deadline and stop token: a run still going when either fires is
   abandoned; another exploration is unaffected. `max-steps`: a run past
   that many steps is a livelock. {:dfs r :pct r :failure f}."
  [sc {:keys [bound pct-runs seed minutes redefs max-steps] :or {minutes 10 max-steps 200000}}]
  (let [label (scenario-key sc)
        deadline (+ (System/currentTimeMillis) (long (* minutes 60000)))
        stop (volatile! false)
        work (future
               (sched/with-instrumentation
                 redefs
                 (fn []
                   (let [d (sched/dfs sc {:bound bound :mode (:mode sc :preemption) :deadline-ms deadline :stop stop :label label :max-steps max-steps})]
                     (if (:failure d)
                       {:dfs d :failure (:failure d)}
                       (let [p (sched/pct sc {:n pct-runs :d 3 :seed seed :deadline-ms deadline :stop stop :label label :max-steps max-steps})]
                         {:dfs d :pct p :failure (:failure p)}))))))]
    (or (deref work (+ (long (* minutes 60000)) 60000) nil)
        ;; this exploration only (it may still wait for the lock): its
        ;; current run is abandoned, and its redefinitions are gone before
        ;; this returns
        (do (vreset! stop true)
            (deref work)
            {:failure {:violations [[:explorer-timeout]]}}))))

(defn- clean!
  "Explores scenario `k` and asserts it clean and fully explored."
  [k sc]
  (let [t0 (System/currentTimeMillis)
        {:keys [dfs pct failure]} (explore sc {:bound bound :pct-runs pct-runs :seed seed :minutes minutes})]
    (println "sched" (name k) (name (:mode sc :preemption)) "bound" bound "dfs-runs" (:runs dfs) "exhausted" (boolean (:exhausted? dfs))
             "pct-runs" (:runs pct) "ms" (- (System/currentTimeMillis) t0) (if failure "FAILED" "clean"))
    (is (= nil (when failure k)) (when failure (report-str k failure)))
    (when-not failure
      (is (:exhausted? dfs) (str (name k) ": DFS cut short after " (:runs dfs) " runs"))
      (is (:complete? pct) (str (name k) ": PCT cut short after " (:runs pct) " runs"))
      ;; the racing sites the scenario is built for: a choice point (two
      ;; threads runnable, one of them here) explored at each
      (let [counts (merge-with + (:counts dfs) (:counts pct))
            missing (remove #(pos? (get counts [:choice %] 0))
                            (concat (:requires sc) (when (>= bound 2) (:gate-requires sc))))
            ;; outcomes the scenario is built to reach ([:event kind] counts)
            unreached (remove #(pos? (get counts % 0)) (:requires-counts sc))]
        (is (empty? missing) (str (name k) ": no choice point at " (vec missing)))
        (is (empty? unreached) (str (name k) ": never reached " (vec unreached)))))
    (merge-with + (:counts dfs) (:counts pct))))

;; ---------------------------------------------------------------------------
;; Scenarios: {:setup (fn [] ctx) :threads [(fn [ctx] v) ...] :check (fn [ctx results] violations)}

(defn own-scenario
  "(a) An owner with a born owned child: t1 releases the owner (F2 releases
   the child); t2 awaits the owner's completion, then the child must be
   complete (structured completion: an owner is announced after its owned
   worlds)."
  [workers]
  {:setup (fn [] (let [a (world workers) c (engine/fork! a)] {:a a :c c :seen (atom [])}))
   :threads [(fn [{:keys [a]}] (engine/release-world! a) nil)
             (fn [{:keys [a c seen]}] (engine/await-complete a) (swap! seen conj (engine/complete? c)))]
   ;; the child's debt under the owner's close lock, and the owner turn's count read
   :requires #{:kids-add! :kids-count :close-lock}
   :check (fn [{:keys [seen]} _]
            (when-not (= [true] @seen) [[:owner-announced-before-child @seen]]))})

(defn value-scenario
  "(b) H1: t1 is inside a blocking call on A (`value` or `host-call!`,
   which combine inline: t1 may run queued items of A and their after-gate
   actions before it returns); t2 registers on A a user callback (an
   after-gate action: `on-joined` of a completed task) that waits:
   - :latch, for t1 to return from its call: a contract violation (a
     callback must not wait for a host thread to progress past a
     submission to the callback's world). The explorer must find the
     deadlock (t1 runs the callback inside its call);
   - :reply-b, for a `host-call!` reply of another world B;
   - :complete-b, for B's completion after releasing it.
   The last two wait for engine progress only and must be clean. B has an
   executor of its own, so with one worker each the callback holding A's
   worker does not hold the worker B's drain needs (capacity contract)."
  [call wait workers]
  {:setup (fn [] (let [a (world workers) b (world workers) h (core/with-world a (core/task 1))]
                   (engine/await-joined h)
                   {:a a :b b :h h :latch (promise) :ran (atom 0)}))
   :threads [(fn [{:keys [a h latch]}]
               (let [v (case call
                         :value (engine/value h)
                         :host-call (engine/host-call! a (fn [] 1)))]
                 (deliver latch true)
                 v))
             (fn [{:keys [b h latch ran]}]
               (engine/on-joined h (fn []
                                     (case wait
                                       :latch (deref latch)
                                       :reply-b (engine/host-call! b (fn [] 2))
                                       :complete-b (do (engine/release-world! b) (engine/await-complete b)))
                                     (swap! ran inc)))
               nil)]
   :check (fn [{:keys [ran]} res]
            (cond-> []
              (not= 1 @ran) (conj [:callback-runs @ran])
              (not= [:ok 1] (res 0)) (conj [:call (res 0)])))})

(defn complete-scenario
  "(c) Completion registrations race the release: t1 releases A, t2 awaits
   its completion, t3 registers `on-complete`. Each is delivered exactly
   once, and whoever learns of the completion finds the report published."
  [workers]
  {:setup (fn [] {:a (world workers) :cb (atom []) :aw (atom [])})
   :threads [(fn [{:keys [a]}] (engine/release-world! a) nil)
             (fn [{:keys [a aw]}] (let [r (engine/await-complete a)] (swap! aw conj [r (published? a)])))
             (fn [{:keys [a cb]}] (engine/on-complete a (fn [] (swap! cb conj (published? a)))) nil)]
   :requires #{:complete-subs/deref :complete-subs/swap-vals :complete-subs/reset-vals}
   :check (fn [{:keys [cb aw]} _]
            (cond-> []
              (not= [true] @cb) (conj [:on-complete @cb])
              (not= [[true true]] @aw) (conj [:await-complete @aw])))})

(defn release-scenario
  "(d) Host operations race a release (T21, the finish reservation word).
   The setup submits an item through each op while A is live (ordered
   before the release: admitted, and it runs). t1 releases A, awaits its
   completion, then submits through each op again (ordered after T21:
   refused, never run).
   t2.. submit one item each, racing the release: an admitted item runs
   exactly once and never after A finished; a refused one gets ::released
   and never runs."
  [workers ops]
  (let [submit (fn [op a f]
                 (refused-or
                  #(case op
                     :host (do (engine/host! a f) :admitted)
                     :send (do (engine/send-world! a f) :admitted)
                     :no-inline (do (engine/without-inline-turns (fn [] (engine/host! a f))) :admitted)
                     :host-call (do (engine/host-call! a f) :admitted))))
        item (fn [{:keys [a runs late]} tag]
               (fn []
                 (swap! runs update tag (fnil inc 0))
                 (when (aget ^objects a rw/W-FINISHED) (swap! late conj tag))))
        n (count ops)]
    {:setup (fn [] (let [ctx {:a (world workers) :runs (atom {}) :late (atom [])}]
                     (assoc ctx :before (mapv #(submit % (:a ctx) (item ctx [:before %])) ops))))
     :threads (into [(fn [{:keys [a] :as ctx}]
                       (engine/release-world! a)
                       (let [done (engine/await-complete a)]
                         {:done done :after (mapv #(submit % a (item ctx [:after %])) ops)}))]
                    (map-indexed (fn [i op] (fn [ctx] (submit op (:a ctx) (item ctx [:race i])))))
                    ops)
     :requires #{:submit-enter!-after}
     :check (fn [{:keys [runs late before]} res]
              (let [{:keys [done after]} (second (res 0))]
                (-> (cond-> []
                      (seq @late) (conj [:ran-after-finish @late])
                      (not= true done) (conj [:t1 (res 0)])
                      (not= (repeat n :admitted) before) (conj [:live-submission-refused before])
                      (not= (repeat n ::refused) after) (conj [:post-release-submission-admitted after]))
                    (into (for [op ops :let [k (get @runs [:before op] 0)] :when (not= 1 k)]
                            [:live-item op :runs k]))
                    (into (for [op ops :let [k (get @runs [:after op] 0)] :when (not= 0 k)]
                            [:refused-item op :runs k]))
                    (into (for [i (range n)
                                :let [r (res (inc i))
                                      want ({[:ok :admitted] 1 [:ok ::refused] 0} r)
                                      k (get @runs [:race i] 0)]
                                :when (not= want k)]
                            [:racing-item (nth ops i) r :runs k])))))}))

(defn two-world-scenario
  "(e) A two-world call (merge, lo A, hi its fork B) races a host item of B
   that issues a host operation of A through the held path (a nested entry
   of A inside B's gate). No deadlock; the merge decides (true, or refused
   while B is not quiescent); B's item, once accepted, runs exactly once
   (refused: never), and the nested operation exactly as often. (A queued `host!` processed by another
   thread returns nil to its caller, Z#78.)"
  [workers]
  {:setup (fn [] (let [a (world workers)
                       s (core/with-world a (core/signal 0))
                       b (engine/fork! a {:mergeable? true})]
                   (core/write! (core/in-world b s) 7)
                   (engine/seal! b)
                   {:a a :b b :s s :outer (atom 0) :ran (atom 0)}))
   :threads [(fn [{:keys [a b s]}] (let [m (engine/merge! a b)] [m (engine/value s)]))
             (fn [{:keys [a b outer ran]}]
               (refused-or #(engine/host! b (fn [] (swap! outer inc) (engine/host! a (fn [] (swap! ran inc))) :outer))))]
   :check (fn [{:keys [outer ran]} res]
            (cond-> []
              (not (#{[:ok [true 7]] [:ok [false 0]]} (res 0))) (conj [:merge (res 0)])
              (not (#{[[:ok :outer] 1] [[:ok nil] 1] [[:ok ::refused] 0]} [(res 1) @outer]))
              (conj [:host (res 1) :runs @outer])
              (not= @outer @ran) (conj [:nested-runs @ran :outer @outer])))})

(defn late-registration-scenario
  "User callbacks delivered at once at registration (the event already
   happened), registered inside an item of a world X: each must run after
   X's gate, never under it, since each waits for an item it queues in X.
   - on-cancel!: an await-op start in A waits until it is cancelled (an
     early hook tells it), then registers a late hook from an item of B1
     (`host-call!` B1 from the start);
   - on-joined of a task whose world completed (its anchor cleared),
     registered from an item of B2;
   - observe-close! of a close whose report is published, registered from
     an item of B3.
   t1 releases A (cancelling the op) and awaits its completion; t2 and t3
   register the on-joined and observe-close! callbacks. No deadlock; each
   callback runs once, on the thread that ran the registering item (its
   unlock batch: recorded inside the item), with `holding-gate?` nil, and
   gets its item."
  [workers]
  {:mode :delay
   :setup (fn []
            (let [seen (atom [])
                  holding-gate? @#'engine/holding-gate?
                  late (fn [path x]
                         ;; called inside the registering item
                         (swap! seen conj [path :registering (Thread/currentThread)])
                         (fn [& _]
                           (swap! seen conj [path :ran (Thread/currentThread) (holding-gate?)])
                           (let [p (promise)]
                             (engine/send-world! x #(deliver p true))
                             (deref p))
                           (swap! seen conj [path :done])))
                  [b1 b2 b3] (repeatedly 3 #(world workers))
                  ;; a task of a world that completed: its anchor is cleared
                  w (world workers)
                  h (core/with-world w (core/task 1))
                  _ (engine/await-joined h)
                  _ (engine/release-world! w)
                  _ (engine/await-complete w)
                  ;; a close whose report is published
                  o (world workers)
                  c (engine/fork! o)
                  op (engine/close-world! o c)
                  _ (engine/await-complete c)
                  ;; an await-op whose start waits until cancelled, then
                  ;; registers a late hook from an item of B1
                  a (world workers)
                  t (core/with-world a
                      (core/task
                       (core/await-op
                        (fn [_resolve reject]
                          (let [cancelled (promise)]
                            (engine/on-cancel! #(deliver cancelled true))
                            (deref cancelled)
                            (engine/host-call! b1 (fn [] (engine/on-cancel! (late :on-cancel b1)) nil))
                            (reject (ex-info "cancelled" {})))))))]
              ;; everything is kept: a collected handle would change the run
              {:a a :t t :b1 b1 :b2 b2 :b3 b3 :w w :h h :o o :c c :op op :seen seen :late late}))
   :threads [(fn [{:keys [a]}] (engine/release-world! a) (engine/await-complete a))
             (fn [{:keys [b2 h late]}] (engine/host! b2 (fn [] (engine/on-joined h (late :on-joined b2)) nil)) nil)
             (fn [{:keys [b3 op late]}] (engine/host! b3 (fn [] (engine/observe-close! op (late :observe-close b3)) nil)) nil)]
   :check (fn [{:keys [seen]} res]
            (let [s @seen]
              (cond-> []
                (not= [:ok true] (res 0)) (conj [:await-complete (res 0)])
                :always
                (into (for [path [:on-cancel :on-joined :observe-close]
                            :let [mine (vec (filter #(= path (first %)) s))
                                  [[_ _ reg] [_ _ th gate] done] mine]
                            :when (not (and (= 3 (count mine))
                                            (= [:registering :ran :done] (mapv second mine))
                                            (identical? reg th) (nil? gate)))]
                        [:late-callback path (mapv (fn [e] (mapv #(if (instance? Thread %) (.getName ^Thread %) %) e)) mine)])))))})

(defn late-registration-merge-scenario
  "A late registration through merge's second-gate re-entry: during a merge
   (lo A, hi its fork B), A's watch calls `host!` on B (the held path, a
   nested entry of B), and that item registers `observe-close!` of a
   published report. The observer runs once, in the registering thread's
   unlock batch: on the thread that ran B's item (recorded inside it),
   after its gate (`holding-gate?` nil), not later on a drainer."
  [workers]
  {:mode :delay
   :setup (fn []
            (let [seen (atom [])
                  holding-gate? @#'engine/holding-gate?
                  o (world workers)
                  c (engine/fork! o)
                  op (engine/close-world! o c)
                  _ (engine/await-complete c)
                  a (world workers)
                  s (core/with-world a (core/signal 0))
                  b (engine/fork! a {:mergeable? true})]
              (core/write! (core/in-world b s) 7)
              (engine/seal! b)
              (add-watch s ::late
                         (fn [& _]
                           (engine/host! b (fn []
                                             ;; the registering thread: inside B's item
                                             (swap! seen conj [:registering (Thread/currentThread)])
                                             (engine/observe-close!
                                              op (fn [_] (swap! seen conj [:observer (Thread/currentThread) (holding-gate?)])))
                                             nil))))
              ;; everything is kept: a collected handle would change the run
              {:a a :b b :s s :o o :c c :op op :seen seen}))
   :threads [(fn [{:keys [a b]}] (engine/merge! a b))]
   :check (fn [{:keys [seen]} res]
            (let [s @seen
                  reg (some #(when (= :registering (first %)) (second %)) s)
                  obs (filter #(= :observer (first %)) s)]
              (cond-> []
                (not= [:ok true] (res 0)) (conj [:merge (res 0)])
                (not= 1 (count obs)) (conj [:observer-runs (count obs)])
                (and (= 1 (count obs)) (not (identical? reg (second (first obs)))))
                (conj [:observer-not-on-registering-thread (.getName ^Thread (second (first obs)))])
                (and (= 1 (count obs)) (some? (nth (first obs) 2)))
                (conj [:observer-under-gate]))))})

(defn close-admission-scenario
  "Admission between a close request and T21 (§5.0: bare items are still
   admitted). t1 runs an item of another world X that requests C's close
   (`close-world!` from its owner O: the release is queued in C and C is
   handed off only after X's gate, so T21 is held back while the item
   runs), sends an item to C, tells t2, and waits until t2 has sent one
   too. Both sends must be admitted and their items run exactly once (after
   the release, before T21); C then completes."
  [workers]
  {:mode :delay
   :setup (fn [] (let [o (world workers)]
                   {:o o :c (engine/fork! o) :x (world workers) :requested (promise) :sent (promise) :runs (atom {})
                    ;; the close op, kept: a collected handle would change the run
                    :kept (atom nil)}))
   :threads [(fn [{:keys [o c x requested sent runs kept]}]
               (let [r (engine/host! x (fn []
                                         (reset! kept (engine/close-world! o c))
                                         (let [in (refused-or #(do (engine/send-world! c (fn [] (swap! runs update :in-item (fnil inc 0)))) :admitted))]
                                           (deliver requested true)
                                           (deref sent)
                                           in)))]
                 [r (engine/await-complete c)]))
             (fn [{:keys [c requested sent runs]}]
               (deref requested)
               (let [r (refused-or #(do (engine/send-world! c (fn [] (swap! runs update :host (fnil inc 0)))) :admitted))]
                 (deliver sent true)
                 r))]
   :check (fn [{:keys [runs]} res]
            (cond-> []
              (not= [:ok [:admitted true]] (res 0)) (conj [:in-item-send (res 0)])
              (not= [:ok :admitted] (res 1)) (conj [:host-send (res 1)])
              (not= {:in-item 1 :host 1} @runs) (conj [:item-runs @runs])))})

(defn close-lane-scenario
  "The close observers' lane in an unlock batch: an action, after the engine
   lane. C holds an await-op that its start left unsettled; the setup closes
   C (release: it waits for the op) and registers a close observer. t1's
   item of X settles the op: C's terminal turn runs nested under X's gate,
   so its batch (the publication, then the observer action) joins X's; the
   item then sends to Y (Y's handoff: engine lane, later in that batch).
   The observer waits for Y's item, which runs only once the whole engine
   lane has. No deadlock; the observer runs once, after Y's item."
  [workers]
  {:mode :delay
   :setup (fn [] (let [o (world workers) c (engine/fork! o) x (world workers) y (world workers)
                       res (atom nil) started (promise) y-ran (promise) seen (atom [])]
                   ;; everything is kept: a collected handle would change the run
                   (let [t (core/with-world c (core/task (core/await-op (fn [resolve _] (reset! res resolve) (deliver started true)))))
                         _ (deref started)
                         op (engine/close-world! o c)]
                     (engine/observe-close! op (fn [_] (swap! seen conj [:observer (deref y-ran)])))
                     {:o o :c c :t t :op op :x x :y y :res res :y-ran y-ran :seen seen})))
   :threads [(fn [{:keys [x y res y-ran]}]
               (engine/host! x (fn [] (@res 1) (engine/send-world! y #(deliver y-ran true)) nil))
               nil)
             (fn [{:keys [c]}] (engine/await-complete c))]
   :check (fn [{:keys [seen]} res]
            (cond-> []
              (not= [:ok true] (res 1)) (conj [:await-complete (res 1)])
              (not= [[:observer true]] @seen) (conj [:observer @seen])))})

(defn lanes-scenario
  "After-gate lanes: an item of A queues a send to B (engine lane: B's
   handoff) and a user callback (action lane) that waits for B's item. The
   engine lane runs first, so the callback's wait ends."
  [workers]
  {:setup (fn [] (let [a (world workers) b (world workers) h (core/with-world a (core/task 1))]
                   (engine/await-joined h)
                   {:a a :b b :h h :p (promise) :done (atom 0)}))
   :threads [(fn [{:keys [a b h p done]}]
               (engine/host! a (fn []
                                 (engine/send-world! b #(deliver p true))
                                 (engine/on-joined h (fn [] (deref p) (swap! done inc))))))]
   :check (fn [{:keys [done]} _] (when-not (= 1 @done) [[:callback-runs @done]]))})

(defn timer-scenario
  "A timer of a task of A (managed: it fires on a thread of its own at any
   point once the main phase started) races A's release: t1 releases A
   and awaits its completion; t2 reads the task's value. No deadlock; A
   completes; the value is the result, or the release's refusal or
   cancellation; the continuation ran at most once."
  [workers]
  {:mode :delay
   :setup (fn [] (let [a (world workers) ran (atom 0)]
                   {:a a :ran ran :t (core/with-world a (core/task (core/sleep 5) (swap! ran inc) 42))}))
   :threads [(fn [{:keys [a]}] (engine/release-world! a) (engine/await-complete a))
             (fn [{:keys [t]}] (settled-or #(engine/value t)))]
   :requires #{:timer-fire}
   :check (fn [{:keys [ran]} res]
            (cond-> []
              (not= [:ok true] (res 0)) (conj [:await-complete (res 0)])
              (not (#{[:ok 42] [:ok ::refused] [:ok ::cancelled]} (res 1))) (conj [:value (res 1)])
              (< 1 @ran) (conj [:continuation-runs @ran])
              (and (= [:ok 42] (res 1)) (not= 1 @ran)) (conj [:value-without-run @ran])))})

(defn start-scenario
  "Release before and after a resource's physical start. t1 creates a task
   of A in the explored phase whose resource starts on A's executor (after
   the gate, `execute-or!`), then reads its value; t2 releases A (T14
   cancels the resource) and awaits its completion; with exit :go, t3
   delivers go.
   - :offload: the function records its start, then waits for go (:go) or
     for nothing (:interrupt: only the release's interrupt ends it);
   - :await-op: the start records itself and resolves after go (:go), or
     registers an `on-cancel!` hook that rejects (:hook: only cancellation
     ends it).
   No deadlock; A completes; a start refused by cancellation never invokes
   the function (:cancel-before-start: the cancel found the controller
   unstarted, read before it ran; some schedule must reach it); it runs at
   most once; the value is 42 only after a run."
  [workers kind exit]
  {:mode :delay
   :setup (fn [] {:a (world workers) :go (promise) :started (atom 0)})
   :threads (cond-> [(fn [{:keys [a go started]}]
                       (let [never (promise)
                             entered! (fn []
                                        (swap! started inc)
                                        ;; checked at once: a run after a refused start may crash the engine
                                        (when (some #(= :cancel-before-start (first %)) (sched/events))
                                          (sched/violation! [:refused-start-ran (sched/events)])))
                             body (fn []
                                    (entered!)
                                    (case exit :go (deref go) :interrupt (deref never))
                                    42)]
                         (settled-or
                          #(engine/value
                            (core/with-world a
                              (case kind
                                :offload (core/task (core/offload body))
                                :await-op (core/task
                                           (core/await-op
                                            (fn [resolve reject]
                                              (case exit
                                                :go (resolve (body))
                                                :hook (do (entered!)
                                                          (engine/on-cancel! (fn [] (reject (ex-info "cancelled" {})))))))))))))))
                     (fn [{:keys [a]}] (engine/release-world! a) (engine/await-complete a))]
              (= :go exit) (conj (fn [{:keys [go]}] (deliver go true) nil)))
   :requires (case kind :offload #{:ctl-start! :ctl-cancel!} :await-op #{:op-cancel!})
   ;; a cancellation that wins before the start (read from the controller
   ;; before the cancel, not from what the cancel writes) is explored
   :requires-counts #{[:event :cancel-before-start]}
   :check (fn [{:keys [started events]} res]
            (let [n @started]
              (cond-> []
                (not= [:ok true] (res 1)) (conj [:await-complete (res 1)])
                (not (#{[:ok 42] [:ok ::refused] [:ok ::cancelled]} (res 0))) (conj [:value (res 0)])
                (< 1 n) (conj [:function-runs n])
                (and (pos? n) (some #(= :cancel-before-start (first %)) events))
                (conj [:refused-start-ran n events])
                (and (= [:ok 42] (res 0)) (not= 1 n)) (conj [:value-without-run n]))))})

(defn- rejected?
  "Whether `t` (or a cause of it) is an executor's refusal."
  [t]
  (some #(instance? java.util.concurrent.RejectedExecutionException %) (take-while some? (iterate ex-cause t))))

(defn claim-race-scenario
  "The once-only claim of `execute-or!` (§4.3, #455 r9): A's executor
   queues a submission and then throws (:queue-then-throw), so the queued
   copy of a resource's start and the submitter's refusal path both reach
   the claim. t1 creates a task of A whose start (:offload or :await-op)
   records itself and waits for go, then reads its value; t2 delivers go.
   Exactly one side runs: each submission's sides are entered once in
   all (recorded by the harness at entry, before any guard of their own),
   and the outcome agrees: the start (the value is 42, the function ran
   once) or the refusal (the task fails with the executor's refusal, the
   function never ran). Both outcomes are reached."
  [kind]
  {:mode :delay
   :setup (fn [] {:a (world :queue-then-throw) :go (promise) :started (atom 0)})
   :threads [(fn [{:keys [a go started]}]
               (let [body (fn [] (swap! started inc) (deref go) 42)
                     r (try [:value (engine/value
                                     (core/with-world a
                                       (core/task
                                        (case kind
                                          :offload (core/offload body)
                                          :await-op (core/await-op (fn [resolve _] (resolve (body))))))))]
                            (catch Throwable t (if (rejected? t) [:rejected] (throw t))))]
                 (sched/event! [(first r)])
                 r))
             (fn [{:keys [go]}] (deliver go true) nil)]
   :requires-counts #{[:event :value] [:event :rejected]}
   :check (fn [{:keys [started events]} res]
            (let [n @started
                  entries (reduce (fn [m [k id side]]
                                    (case k
                                      :submit (update m id #(or % []))
                                      :entry (update m id (fnil conj []) side)
                                      m))
                                  (sorted-map) events)]
              (cond-> (vec (for [[id sides] entries :when (not= 1 (count sides))]
                             [:entries id sides]))
                (< 1 n) (conj [:function-runs n])
                (and (= [:ok [:rejected]] (res 0)) (pos? n)) (conj [:rejected-after-run n])
                (and (= [:ok [:value 42]] (res 0)) (not= 1 n)) (conj [:value-without-run n])
                (not (#{[:ok [:rejected]] [:ok [:value 42]]} (res 0))) (conj [:value (res 0)]))))})

(defn close-scenario
  "The close observer lane. A owns C; a task of C holds an offload whose
   function waits for go and ignores interrupts, so C's close is not
   published before go. t1 closes C (`close-world!`), registers a close
   observer (`observe-close!`) and a completion callback (`on-complete`),
   registers and withdraws a second observer, then delivers go; t2 awaits
   C's completion. Both registered before publication: the observer runs
   once, first, with the published report; the callback runs once, after
   it, and finds that report published; the withdrawn observer never runs."
  [workers]
  {:mode :delay
   :setup (fn [] (let [a (world workers) c (engine/fork! a) go (promise)
                       ;; kept, as everything the run creates: a collected
                       ;; handle would change the run
                       t (core/with-world c
                           (core/task (core/offload (fn []
                                                      (loop []
                                                        (when-not (try (deref go) (catch InterruptedException _ nil))
                                                          (recur)))))))]
                   {:a a :c c :t t :go go :seen (atom []) :kept (atom nil)}))
   :threads [(fn [{:keys [a c go seen kept]}]
               (let [report #(:outcome @(:result (aget ^objects c rw/W-CLOSE)))
                     op (reset! kept (engine/close-world! a c))]
                 (engine/observe-close! op (fn [r] (swap! seen conj [:observer r (report)])))
                 (engine/on-complete c (fn [] (swap! seen conj [:complete (report)])))
                 ((engine/observe-close! op (fn [_] (swap! seen conj [:withdrawn]))))
                 (deliver go true)
                 nil))
             (fn [{:keys [c]}] (engine/await-complete c))]
   :requires #{:close-result/swap-vals :close-result/reset-vals :close-result/swap}
   :check (fn [{:keys [seen]} res]
            (let [s @seen
                  [[_ r1 p1] [_ p2]] s]
              (cond-> []
                (not= [:ok true] (res 1)) (conj [:await-complete (res 1)])
                (not= [:observer :complete] (mapv first s)) (conj [:delivery (mapv first s)])
                (not (and (some? r1) (identical? r1 p1) (identical? r1 p2))) (conj [:reports (some? r1) (identical? r1 p1) (identical? r1 p2)]))))})

(defn transfer-scenario
  "transfer! (the counterpart of merge): R owns forks C and N; t1 moves C
   to N (a two-world item, lo R, hi C); t2 runs a host item of C that issues
   a host operation of R through the held path; t3 releases R (F2 releases
   C and N) and awaits its completion. No deadlock; R completes; C's item,
   once accepted, runs exactly once (refused: never), and its nested
   operation is either run once or refused (R released) for each run."
  [workers]
  {:mode :delay
   :setup (fn [] (let [r (world workers) c (engine/fork! r) n (engine/fork! r)]
                   {:r r :c c :n n :outer (atom 0) :ran (atom 0)}))
   :threads [(fn [{:keys [c n]}] (settled-or #(engine/transfer! c n)))
             (fn [{:keys [r c outer ran]}]
               (settled-or #(engine/host! c (fn [] (swap! outer inc)
                                              (when (= ::refused (refused-or (fn [] (engine/host! r (fn [] (swap! ran inc))))))
                                                (swap! ran inc))
                                              :outer))))
             (fn [{:keys [r]}] (engine/release-world! r) (engine/await-complete r))]
   :check (fn [{:keys [outer ran]} res]
            (cond-> []
              (not (#{[:ok true] [:ok false] [:ok ::refused]} (res 0))) (conj [:transfer (res 0)])
              (not (#{[[:ok :outer] 1] [[:ok nil] 1] [[:ok ::refused] 0]} [(res 1) @outer]))
              (conj [:host (res 1) :runs @outer])
              (not= @outer @ran) (conj [:nested-runs @ran :outer @outer])
              (not= [:ok true] (res 2)) (conj [:await-complete (res 2)])))})

(defn collected-scenario
  "The collection-triggered acknowledgement (kid-done! :collected), driven
   directly from a managed 'cleaner' thread (no GC): t1 acknowledges child
   C of owner A as collected; t2 releases A (F2 releases C); t3 awaits A's
   completion. The kid token arbitrates: C's obligation ends exactly once
   (A's child count ends at 0), A completes, no deadlock."
  [workers]
  {:mode :delay
   :setup (fn [] (let [a (world workers) c (engine/fork! a)] {:a a :c c :kc (aget ^objects c rw/W-KID-TOKEN)}))
   :threads [(fn [{:keys [kc]}] (@#'engine/kid-collected! kc) nil)
             (fn [{:keys [a]}] (engine/release-world! a) nil)
             (fn [{:keys [a]}] (engine/await-complete a))]
   :requires #{:kids-add! :kids-count :close-lock :kid-token}
   :check (fn [{:keys [a]} res]
            (let [debt (hs/kids-count (aget ^objects a rw/W-KIDS))]
              (cond-> []
                (not= [:ok true] (res 2)) (conj [:await-complete (res 2)])
                (not= 0 debt) (conj [:owner-debt debt]))))})

(def scenarios
  "name -> scenario. Scenarios with many short-lived executor threads
   (resources, transfer, collection) are searched with delay bounding: a
   preemption bound leaves the switches at every thread's end free, which
   does not finish for them even at bound 1. Bounded (one worker)
   variants where the capacity contract allows them: no scenario's
   after-gate work waits for a world whose drain needs the worker it
   holds. An offload that only a release's interrupt ends waits for its
   world's progress (the cancelling turn), so it has no one-worker variant:
   the drain is queued behind it. (b)'s latch variant, a contract violation, is not here
   (`a-callback-waiting-for-a-blocking-caller-is-found`)."
  {:own (own-scenario nil)
   :own-1w (own-scenario 1)
   :value-reply-b (value-scenario :value :reply-b nil)
   :value-reply-b-1w (value-scenario :value :reply-b 1)
   :value-complete-b (value-scenario :value :complete-b nil)
   :value-complete-b-1w (value-scenario :value :complete-b 1)
   :host-call-reply-b (value-scenario :host-call :reply-b nil)
   :host-call-reply-b-1w (value-scenario :host-call :reply-b 1)
   :host-call-complete-b (value-scenario :host-call :complete-b nil)
   :host-call-complete-b-1w (value-scenario :host-call :complete-b 1)
   :complete (complete-scenario nil)
   :complete-1w (complete-scenario 1)
   ;; at bound 2: a finish closing the word finds work enqueued meanwhile
   :release (assoc (release-scenario nil [:host :send]) :gate-requires #{:submit-reopen!})
   :release-1w (release-scenario 1 [:host :send])
   :release-no-inline (release-scenario nil [:no-inline :host-call])
   :release-rejecting (release-scenario :reject [:host :send])
   :two (two-world-scenario nil)
   :two-1w (two-world-scenario 1)
   :late-registration (late-registration-scenario nil)
   :close-admission (close-admission-scenario nil)
   :close-lane (close-lane-scenario nil)
   :late-registration-merge (late-registration-merge-scenario nil)
   :lanes (lanes-scenario nil)
   :lanes-1w (lanes-scenario 1)
   :release-queue-then-throw (assoc (release-scenario :queue-then-throw [:host :send]) :mode :delay)
   :claim-race-offload (claim-race-scenario :offload)
   :claim-race-await-op (claim-race-scenario :await-op)
   :offload (start-scenario nil :offload :go)
   :offload-1w (start-scenario 1 :offload :go)
   :offload-interrupt (start-scenario nil :offload :interrupt)
   :await-op (start-scenario nil :await-op :go)
   :await-op-1w (start-scenario 1 :await-op :go)
   :await-op-hook (start-scenario nil :await-op :hook)
   :await-op-hook-1w (start-scenario 1 :await-op :hook)
   :timer (timer-scenario nil)
   :timer-1w (timer-scenario 1)
   :close (close-scenario nil)
   :close-1w (close-scenario 1)
   :transfer (transfer-scenario nil)
   :transfer-1w (transfer-scenario 1)
   :collected (collected-scenario nil)
   :collected-1w (collected-scenario 1)})

;; ---------------------------------------------------------------------------
;; Tests

(defmacro ^:private defclean [k]
  `(deftest ~(symbol (str (name k) "-is-clean"))
     (clean! ~k (scenarios ~k))))

(defclean :own)
(defclean :own-1w)
(defclean :value-reply-b)
(defclean :value-reply-b-1w)
(defclean :value-complete-b)
(defclean :value-complete-b-1w)
(defclean :host-call-reply-b)
(defclean :host-call-reply-b-1w)
(defclean :host-call-complete-b)
(defclean :host-call-complete-b-1w)

(deftest a-callback-waiting-for-a-blocking-caller-is-found
  ;; the contract violation of (b): found as a deadlock, the callback run
  ;; by the blocking caller inside its call
  (doseq [call [:value :host-call]]
    (testing call
      (let [f (:failure (explore (value-scenario call :latch nil) {:bound 1 :pct-runs 0 :seed 1 :minutes 3}))
            {:keys [outcome blocked]} (first (:violations f))]
        (is (= :deadlock outcome) (pr-str (show (:violations f))))
        (is (some #(re-find #"run_after" %) (nth (first blocked) 2))
            "the blocked thread waits inside its own after-gate actions")))))
(defclean :complete)
(defclean :complete-1w)
(defclean :release)
(defclean :release-1w)
(defclean :release-no-inline)
(defclean :release-rejecting)
(defclean :two)
(defclean :two-1w)
(defclean :late-registration)
(defclean :close-admission)
(defclean :close-lane)
(defclean :late-registration-merge)
(defclean :lanes)
(defclean :lanes-1w)
(defclean :release-queue-then-throw)
(defclean :claim-race-offload)
(defclean :claim-race-await-op)
(defclean :offload)
(defclean :offload-1w)
(defclean :offload-interrupt)
(defclean :await-op)
(defclean :await-op-1w)
(defclean :await-op-hook)
(defclean :await-op-hook-1w)
(defclean :timer)
(defclean :timer-1w)
(defclean :close)
(defclean :close-1w)
(defclean :transfer)
(defclean :transfer-1w)
(defclean :collected)
(defclean :collected-1w)

(def ^:private expected-labels
  "Yield points the scenarios are built to reach (`hs/execute!` has no
   engine call site)."
  #{:try-lock! :unlock! :lock! :mpsc-add! :mpsc-poll! :mpsc-empty? :flag-cas! :flag-set! :flag?
    :kids-add! :kids-count :submit-enter! :submit-enter!-after :submit-hold! :submit-hold!-after
    :submit-leave! :submit-retry-due? :submit-consume! :submit-release! :submit-close!
    :kid-accept! :kid-move! :kid-token :kid-finish! :execute-surely! :execute-or! :fresh-thread!
    :deref :worker-take :timer-fire :unschedule!
    :complete-subs/deref :complete-subs/swap-vals :complete-subs/reset-vals
    :close-result/deref :close-result/swap-vals :close-result/reset-vals :close-result/swap
    :close-lock :close-unlock :ownership-lock :ownership-unlock
    :ctl-start! :ctl-finish! :ctl-cancel! :op-cancel! :op-settle! :op-finish!})

(deftest yield-points-are-reached
  ;; every scenario without deviations, the requeue of a two-world item
  ;; reached in a nested entry (`submit-hold!`) at one preemption, and 30
  ;; PCT runs each (a timer cancelled before it fires: `unschedule!`)
  (let [seen (sched/with-instrumentation
               (fn []
                 (reduce (fn [acc [k sc]]
                           (merge-with + acc
                                       (:counts (if (= :two k)
                                                  (sched/dfs sc {:bound 1 :max-runs 500})
                                                  (sched/dfs sc {:bound 0 :mode :delay})))
                                       (:counts (sched/pct sc {:n 30 :d 3 :seed 7}))))
                         {} scenarios)))
        missing (remove #(pos? (get seen % 0)) expected-labels)]
    (is (empty? missing) (str "yield points never reached: " (vec missing)))))

;; --- injected defects --------------------------------------------------------

(defn- actions-first-run-after
  "Defect: `run-after!` with the action lane before the engine lane."
  [^java.util.ArrayList cs]
  (when cs
    (if (@#'engine/holding-gate?)
      (let [^java.util.ArrayList l (aget ^objects (engine/processing-world) rw/W-AFTER)]
        (dotimes [i (.size cs)] (.add l (.get cs i))))
      (do (dotimes [i (.size cs)]
            (let [x (.get cs i)]
              (when (fn? x) (try (x) (catch Throwable t (engine/report! "after-gate action" t))))))
          (dotimes [i (.size cs)]
            (let [x (.get cs i)]
              (cond (fn? x) nil
                    (instance? org.replikativ.spindel.impl.engine.EngineAfter x)
                    (@#'engine/isolated! "after-gate requeue" (.-f ^org.replikativ.spindel.impl.engine.EngineAfter x))
                    :else (@#'engine/isolated! "handoff" #(@#'engine/handoff! x)))))))))

(defn- explore-with
  ([redefs sc] (explore-with redefs sc {}))
  ([redefs sc opts]
   (explore sc (merge {:bound 2 :pct-runs 0 :seed 1 :minutes 3 :redefs redefs} opts))))

(defmacro ^:private found-with
  "The first violation the exploration of `sc` finds under the
   redefinitions `redefs`, evaluated under the instrumentation lock (so the
   Var roots it reads are the ones it replaces)."
  [redefs sc]
  `(first (:violations (:failure (explore-with (fn [] ~redefs) ~sc)))))

(defn- split-announce
  "Defect (r12): the announcement as a read, then a plain write; a
   registration between the two is lost."
  [w]
  (let [a (aget ^objects w rw/W-COMPLETE-SUBS)
        marker @#'engine/completion-announced
        taken @a]
    (reset! a marker)
    (if (identical? taken marker) [] taken)))

(defn- cancel-without-claim
  "Defect: cancellation before start reports the start refused but leaves
   the controller startable."
  [{:keys [cell]}]
  (let [^objects c cell]
    (locking c
      (case (aget c 0)
        :new true
        :running (do (aset c 2 true) (.interrupt ^Thread (aget c 1)) false)
        false))))

(defn- cancel-without-interrupt
  "Defect: cancellation after start never interrupts the running function."
  [{:keys [cell]}]
  (let [^objects c cell]
    (locking c
      (case (aget c 0)
        :new (do (aset c 0 :cancelled) true)
        :running (do (aset c 2 true) false)
        false))))

(defn- cancel-op-without-never
  "Defect: op-cancel! accepts a cancellation before start without marking
   the controller :never, so the start still claims it."
  [^objects c]
  (let [[hooks joined?]
        (locking c
          (if (or (aget c 1) (aget c 6))
            [nil false]
            (do (aset c 1 true)
                (let [before? (= :new (aget c 0))
                      hooks (aget c 4)]
                  (aset c 4 [])
                  (aset c 5 (num (+ (long (aget c 5)) (count hooks))))
                  (if (or before? (aget c 7))
                    (do (aset c 6 true) (aset c 8 nil) (aset c 9 nil) [hooks true])
                    [hooks false])))))]
    (when (seq hooks)
      (let [ex (aget c 10) run-hook! @#'engine/op-run-hook!]
        (.add ^java.util.ArrayList (aget ^objects (engine/processing-world) rw/W-AFTER)
              #(doseq [f hooks] (hs/execute-or! ex (fn [_] (run-hook! c f)) (fn [] (run-hook! c f)))))))
    joined?))

(defn- observers-in-engine-lane
  "Defect: the close observers' and completion callbacks' action of a
   terminal turn (`maybe-complete!`) placed in the engine lane."
  [run-after0]
  (fn [^java.util.ArrayList cs]
    (when cs
      (dotimes [i (.size cs)]
        (let [e (.get cs i)]
          (when (and (fn? e) (re-find #"maybe_complete" (.getName (class e))))
            (.set cs i (org.replikativ.spindel.impl.engine.EngineAfter. e))))))
    (run-after0 cs)))

(defn- joined-on-executor
  "Defect: on-joined of a task whose world completed hands the callback to
   the registering world's executor instead of its unlock batch."
  [on-joined0]
  (fn [h cb]
    ;; the handle of a completed world (its anchor cleared), registered
    ;; inside a world's item
    (if-let [x (and (nil? (engine/anchor-world h)) (engine/processing-world))]
      (on-joined0 h (fn [] (.execute ^java.util.concurrent.Executor (aget ^objects x rw/W-EXEC) cb)))
      (on-joined0 h cb))))

;; ---------------------------------------------------------------------------
;; Abandoned runs

(deftest abort-refuses-late-registration
  ;; a thread is either registered before the abort (and woken by it) or
  ;; refused: none is left parked
  (let [new-run @#'sched/new-run spawn! @#'sched/spawn! abort! @#'sched/abort!]
    (dotimes [i 300]
      (let [run (new-run {} nil nil)
            spawner (future (loop [k 0] (when (and (< k 40) (spawn! run (str "reg-" k) (fn []) true)) (recur (inc k)))))]
        (dotimes [_ (mod i 7)] (Thread/onSpinWait))
        (abort! run)
        (deref spawner)
        (is (= [] @(:violations run)) (str "iteration " i))
        ;; the run's own registry: every thread it registered has ended
        (is (not-any? #(.isAlive ^Thread (:thread %)) @(:threads run)) (str "iteration " i))))))

(deftest abort-performs-releases
  ;; a run abandoned while it holds a gate and a managed mutex still
  ;; releases both on its way out
  (let [held (atom nil)
        r (sched/run-once
           {:setup (fn [] {:g (@#'sched/managed-lock) :o (Object.)})
            :threads [(fn [{:keys [^java.util.concurrent.locks.ReentrantLock g o]}]
                        (let [run (#'sched/run-of (#'sched/current))]
                          (reset! held [g run o])
                          (.lock g)
                          (try (@#'sched/with-mutex run o [:m-lock :m-unlock]
                                                    (fn [] (loop [] (sched/yield! :spin) (recur))))
                               (finally (.unlock g)))))]}
           (sched/replay-chooser []) {:max-steps 500})
        [^java.util.concurrent.locks.ReentrantLock g run o] @held]
    (is (= :livelock (:outcome r)))
    (is (not (.isLocked g)))
    (is (not (.isLocked ^java.util.concurrent.locks.ReentrantLock (.get ^java.util.IdentityHashMap (:mutexes run) o))))
    (is (not-any? #(.isAlive ^Thread (:thread %)) @(:threads run)))
    (is (= [:livelock] (mapv :outcome (:violations r))) (pr-str (:violations r)))))

(defn- abort-at-submit-leave
  "Runs an inline `host!` on a world, abandoning the run when the
   submitting thread stands at :submit-leave! (it holds the gate, its
   cleanup not yet in scope). The run's result, its gates and whether the
   JVM is tainted (never cleared: a taint stands for the JVM's life)."
  []
  (let [gates (atom nil)
        choose (fn [run en cur _k]
                 (when (and cur (= :submit-leave! (:label @(:st cur))))
                   (reset! gates (:gates run))
                   (vreset! (:aborted run) true))
                 (or cur (first en)))
        r (sched/with-instrumentation
            (fn []
              (sched/run-once {:setup (fn [] {:a (world nil)})
                               :threads [(fn [{:keys [a]}] (engine/host! a (fn [] 1)))
                                         (fn [_] (dotimes [_ 20] (sched/yield! :other)))]}
                              choose {:stall-ms 500 :label :abort-at-submit-leave})))
        tainted @@#'sched/tainted]
    {:r r :held (count (filter #(.isLocked ^java.util.concurrent.locks.ReentrantLock %) @@gates)) :tainted tainted}))

(deftest abort-defers-across-ingress-handoff
  ;; abandoned between the reservation's end and the queue check, the
  ;; submitting thread runs on to the gate's release: nothing is stranded
  (let [{:keys [r held tainted]} (abort-at-submit-leave)]
    (is (not= :explorer-tainted (:outcome r)))
    (is (some? (:counts r)))
    (is (= 0 held))
    (is (nil? tainted) (pr-str tainted))))

(deftest ^:taint abort-taints-only-when-something-survives
  ;; Taints its JVM for good: excluded from the default runs (`-e :taint`),
  ;; run on its own (`clojure -X:test :nses [<this ns>] :includes [:taint]`).
  (let [quick {:setup (fn [] nil) :threads [(fn [_] (sched/yield! :a) 1)]}]
    (testing "a livelock that unwinds completely: the next run runs"
      (let [r (sched/run-once {:setup (fn [] nil) :threads [(fn [_] (loop [] (sched/yield! :spin) (recur)))]}
                              (sched/replay-chooser []) {:max-steps 500 :label :livelock-clean})]
        (is (= [:livelock] (mapv :outcome (:violations r))))
        (is (= :complete (:outcome (sched/run-once quick (sched/replay-chooser []) {}))))))
    (testing "a run that leaves a thread alive: every later one is refused, naming it"
      (let [latch (java.util.concurrent.CountDownLatch. 1)
            r (sched/run-once {:setup (fn [] nil)
                               ;; an unmanaged wait: the thread never yields again
                               :threads [(fn [_] (.await latch) nil)]}
                              (sched/replay-chooser []) {:stall-ms 300 :label :stranded})
            later (sched/run-once quick (sched/replay-chooser []) {})]
        (is (= :stuck (:outcome r)))
        (is (some #(= :tainted (first %)) (filter vector? (:violations r))) (pr-str (:violations r)))
        (is (= :explorer-tainted (:outcome later)))
        (is (= :stranded (:scenario (second (first (:violations later))))) (pr-str (:violations later)))
        ;; the worker ends; the taint stays
        (.countDown latch)
        (is (= :explorer-tainted (:outcome (sched/run-once quick (sched/replay-chooser []) {}))))))))

(deftest injected-defects-are-found
  (testing "run-after! runs the action lane before the engine lane"
    (let [v (found-with {#'engine/run-after! actions-first-run-after} (scenarios :lanes))]
      (is (= :deadlock (:outcome v)) (pr-str (show v)))))
  (testing "await-complete's fast path reads the complete mark, not the announcement (r10)"
    (let [v (found-with (let [await0 engine/await-complete]
                          {#'engine/await-complete
                           (fn [w & more] (if (engine/complete-mark? w) true (apply await0 w more)))})
                        (scenarios :complete))]
      (is (= :await-complete (first v)) (pr-str (show v)))))
  (testing "the announcement split into a read and a reset! (r12)"
    (let [v (found-with {#'engine/announce-completion! split-announce} (scenarios :complete))]
      (is (or (= :deadlock (:outcome v)) (= :on-complete (first v))) (pr-str (show v)))))
  (testing "a cancellation before start that leaves the start possible"
    (let [v (found-with {#'hs/ctl-cancel! cancel-without-claim} (scenarios :offload))]
      (is (= :refused-start-ran (first v)) (pr-str (show v)))))
  (testing "an await-op cancellation before start that never marks the controller :never"
    (let [v (found-with {#'engine/op-cancel! cancel-op-without-never} (scenarios :await-op))]
      (is (= :refused-start-ran (first v)) (pr-str (show v)))))
  (testing "send-world! refusing between the close request and T21"
    (let [v (found-with (let [send0 engine/send-world!]
                          {#'engine/send-world!
                           (fn [w f] (when (aget ^objects w rw/W-CLOSE) (throw (engine/released-ex))) (send0 w f))})
                        (scenarios :close-admission))]
      (is (= :in-item-send (first v)) (pr-str (show v)))))
  (testing "close observers delivered in the engine lane"
    (let [v (found-with {#'engine/run-after! (observers-in-engine-lane @#'engine/run-after!)} (scenarios :close-lane))]
      (is (= :deadlock (:outcome v)) (pr-str (show v)))))
  (testing "a late on-joined handed to the registering world's executor"
    (let [v (found-with {#'engine/on-joined (joined-on-executor engine/on-joined)} (scenarios :late-registration))]
      (is (= :late-callback (first v)) (pr-str (show v)))
      (is (= :on-joined (second v)) (pr-str (show v)))))
  (testing "a release that never interrupts a running offload"
    (let [v (found-with {#'hs/ctl-cancel! cancel-without-interrupt} (scenarios :offload-interrupt))]
      (is (= :deadlock (:outcome v)) (pr-str (show v)))))
  (testing "send-world! refusing every submission off the gate"
    (let [v (found-with (let [send0 engine/send-world!]
                          {#'engine/send-world!
                           (fn [w f] (if (hs/held? (aget ^objects w rw/W-LOCK)) (send0 w f) (throw (engine/released-ex))))})
                        (scenarios :release))]
      (is (= :live-submission-refused (first v)) (pr-str (show v)))))
  (testing "a refused submission retrying its reservation forever (livelock): reported, not hung"
    (let [vs (:violations (:failure (explore-with
                                     (fn [] {#'engine/reserve!
                                             (fn [w]
                                               (loop [] (when-not (hs/submit-enter! (aget ^objects w rw/W-SUBMITTING)) (recur)))
                                               (@#'engine/admit-world! w))})
                                     (scenarios :release)
                                     ;; a cap far below the deadline's reach,
                                     ;; also on a slow host
                                     {:max-steps 20000})))]
      ;; the livelock alone: the run's own threads all unwound and were
      ;; joined (else :leaked-threads), its gates and mutexes released
      ;; (else :tainted)
      (is (= [:livelock] (mapv #(if (map? %) (:outcome %) (first %)) vs)) (pr-str (map show vs)))))
  (testing "execute-or!'s refusal path without the claim (#455 before r9)"
    (let [v (found-with {#'hs/execute-or!
                         (fn [ex on-reject f]
                           (let [claim (hs/flag false)
                                 run (fn [] (when (hs/flag-cas! claim false true) (f)))]
                             (try (.execute ^java.util.concurrent.Executor ex ^Runnable run)
                                  (catch Throwable t (on-reject t))))
                           nil)}
                        (scenarios :claim-race-await-op))]
      ;; the refusal first, then the queued copy enters as well
      (is (= [:entries 1 [:reject :run]] v) (pr-str (show v))))
    (let [v (found-with {#'hs/execute-or!
                         (fn [ex on-reject f]
                           (let [claim (hs/flag false)
                                 run (fn [] (when (hs/flag-cas! claim false true) (f)))]
                             (try (.execute ^java.util.concurrent.Executor ex ^Runnable run)
                                  (catch Throwable t (on-reject t))))
                           nil)}
                        (scenarios :claim-race-offload))]
      (is (= [:entries 1 [:reject :run]] v) (pr-str (show v)))))
  (testing "completion callbacks delivered before close observers"
    (let [v (found-with (let [publish0 @#'engine/publish-close-outcome!
                              notify-completion! @#'engine/notify-completion!]
                          {#'engine/publish-close-outcome!
                           (fn [& args] (let [[observers callbacks] (apply publish0 args)]
                                          (notify-completion! callbacks)
                                          [observers []]))})
                        (scenarios :close))]
      (is (= :delivery (first v)) (pr-str (show v))))))
