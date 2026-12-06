(ns org.replikativ.spindel.tests.sched-explore-test
  "Controlled-scheduling exploration of the JVM host boundary (engine-spec
   §5.0) with `testing.sched`: small scenarios over the engine API, two or
   three host threads, explored exhaustively up to a preemption bound and
   with PCT. Every scenario must be clean; injected defects must be found.

   Depth (system properties): spindel.sched.bound (DFS preemption bound,
   default 1), spindel.sched.pct (PCT runs, default 200), spindel.sched.seed.
   The release gate runs bound 2 and 5000 PCT runs."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.sched :as sched]))

(def ^:private bound (Long/getLong "spindel.sched.bound" 1))
(def ^:private pct-runs (Long/getLong "spindel.sched.pct" 200))
(def ^:private seed (Long/getLong "spindel.sched.seed" 1))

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

(defn explore
  "DFS up to `bound` preemptions (or deviations, for a scenario with
   `:mode :delay`), then `pct-runs` PCT runs, with a hard deadline.
   {:dfs r :pct r :failure f}."
  [sc {:keys [bound pct-runs seed minutes] :or {minutes 10}}]
  (let [deadline (+ (System/currentTimeMillis) (* minutes 60000))
        work (future
               (sched/with-instrumentation
                 (fn []
                   (let [d (sched/dfs sc {:bound bound :mode (:mode sc :preemption) :deadline-ms deadline})]
                     (if (:failure d)
                       {:dfs d :failure (:failure d)}
                       (let [p (sched/pct sc {:n pct-runs :d 3 :seed seed :deadline-ms deadline})]
                         {:dfs d :pct p :failure (:failure p)}))))))]
    (deref work (+ (* minutes 60000) 60000) {:failure {:violations [[:explorer-timeout]]}})))

(defn- clean!
  "Explores scenario `k` and asserts it clean and fully explored."
  [k sc]
  (let [t0 (System/currentTimeMillis)
        {:keys [dfs pct failure]} (explore sc {:bound bound :pct-runs pct-runs :seed seed})]
    (println "sched" (name k) (name (:mode sc :preemption)) "bound" bound "dfs-runs" (:runs dfs) "exhausted" (boolean (:exhausted? dfs))
             "pct-runs" (:runs pct) "ms" (- (System/currentTimeMillis) t0) (if failure "FAILED" "clean"))
    (is (= nil (when failure k)) (when failure (report-str k failure)))
    (when-not failure
      (is (:exhausted? dfs) (str (name k) ": DFS cut short after " (:runs dfs) " runs"))
      (is (:complete? pct) (str (name k) ": PCT cut short after " (:runs pct) " runs")))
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
   :check (fn [{:keys [cb aw]} _]
            (cond-> []
              (not= [true] @cb) (conj [:on-complete @cb])
              (not= [[true true]] @aw) (conj [:await-complete @aw])))})

(defn release-scenario
  "(d) Host operations race a release (T21, the finish reservation word):
   t1 releases A and awaits its completion; t2 and t3 submit items. An
   admitted item runs exactly once and never after A finished; a refused
   one gets ::released and never runs."
  [workers ops]
  (let [submit (fn [op a f]
                 (case op
                   :host (do (engine/host! a f) :admitted)
                   :send (do (engine/send-world! a f) :admitted)
                   :no-inline (do (engine/without-inline-turns #(engine/host! a f)) :admitted)
                   :host-call (do (engine/host-call! a f) :admitted)))]
    {:setup (fn [] {:a (world workers) :runs (atom {}) :late (atom [])})
     :threads (into [(fn [{:keys [a]}] (engine/release-world! a) (engine/await-complete a))]
                    (map-indexed
                     (fn [i op]
                       (fn [{:keys [a runs late]}]
                         (refused-or
                          #(submit op a (fn []
                                          (swap! runs update i (fnil inc 0))
                                          (when (aget ^objects a rw/W-FINISHED) (swap! late conj i))))))))
                    ops)
     :check (fn [{:keys [runs late]} res]
              (into (if (seq @late) [[:ran-after-finish @late]] [])
                    (for [i (range (count ops))
                          :let [r (res (inc i))
                                want ({[:ok :admitted] 1 [:ok ::refused] 0} r)
                                n (get @runs i 0)]
                          :when (not= want n)]
                      [:item (nth ops i) r :runs n])))}))

(defn two-world-scenario
  "(e) A two-world call (merge, lo A, hi its fork B) races a host item of B
   that issues a host operation of A through the held path (a nested entry
   of A inside B's gate). No deadlock; the merge decides (true, or refused
   while B is not quiescent); B's item runs at most once, and the nested
   operation exactly as often. (A queued `host!` processed by another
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
              (not (#{[[:ok :outer] 1] [[:ok nil] 1] [[:ok nil] 0] [[:ok ::refused] 0]} [(res 1) @outer]))
              (conj [:host (res 1) :runs @outer])
              (not= @outer @ran) (conj [:nested-runs @ran :outer @outer])))})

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

(defn resource-scenario
  "A resource of a task of A, left waiting by the setup, completes as an
   internal item while A is released: an offload or await-op start
   (`execute-or!` on A's executor) whose function waits for t1's go, or a
   timer (managed: it fires on a thread of its own at any point). t2
   releases A and awaits its completion; t3 reads the task's value. No
   deadlock; A completes; the value is the result, or the release's
   refusal or cancellation; the function ran at most once."
  [workers kind]
  {:mode :delay
   :setup (fn [] (let [a (world workers) go (promise) ran (atom 0)
                       body (fn [] (deref go) (swap! ran inc) 42)
                       t (core/with-world a
                           (case kind
                             :offload (core/task (core/offload body))
                             :await-op (core/task (core/await-op (fn [resolve _reject] (resolve (body)))))
                             :timer (core/task (core/sleep 5) (swap! ran inc) 42)))]
                   {:a a :t t :go go :ran ran}))
   :threads [(fn [{:keys [go]}] (deliver go true) nil)
             (fn [{:keys [a]}] (engine/release-world! a) (engine/await-complete a))
             (fn [{:keys [t]}] (settled-or #(engine/value t)))]
   :check (fn [{:keys [ran]} res]
            (cond-> []
              (not= [:ok true] (res 1)) (conj [:await-complete (res 1)])
              (not (#{[:ok 42] [:ok ::refused] [:ok ::cancelled]} (res 2))) (conj [:value (res 2)])
              (< 1 @ran) (conj [:function-runs @ran])
              (and (= [:ok 42] (res 2)) (not= 1 @ran)) (conj [:value-without-run @ran])))})

(defn transfer-scenario
  "transfer! (the counterpart of merge): R owns forks C and N; t1 moves C
   to N (a two-world item, lo R, hi C); t2 runs a host item of C that issues
   a host operation of R through the held path; t3 releases R (F2 releases
   C and N) and awaits its completion. No deadlock; R completes; C's item
   runs at most once, and its nested operation is either run once or
   refused (R released) for each run."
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
              (not (#{[[:ok :outer] 1] [[:ok nil] 1] [[:ok nil] 0] [[:ok ::refused] 0]} [(res 1) @outer]))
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
   holds. (b)'s latch variant, a contract violation, is not here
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
   :release (release-scenario nil [:host :send])
   :release-1w (release-scenario 1 [:host :send])
   :release-no-inline (release-scenario nil [:no-inline :host-call])
   :release-rejecting (release-scenario :reject [:host :send])
   :two (two-world-scenario nil)
   :two-1w (two-world-scenario 1)
   :lanes (lanes-scenario nil)
   :lanes-1w (lanes-scenario 1)
   :offload (resource-scenario nil :offload)
   :offload-1w (resource-scenario 1 :offload)
   :await-op (resource-scenario nil :await-op)
   :await-op-1w (resource-scenario 1 :await-op)
   :timer (resource-scenario nil :timer)
   :timer-1w (resource-scenario 1 :timer)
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
(defclean :lanes)
(defclean :lanes-1w)
(defclean :offload)
(defclean :offload-1w)
(defclean :await-op)
(defclean :await-op-1w)
(defclean :timer)
(defclean :timer-1w)
(defclean :transfer)
(defclean :transfer-1w)
(defclean :collected)
(defclean :collected-1w)

(def ^:private expected-labels
  "Yield points the scenarios are built to reach (`hs/execute!` has no
   engine call site)."
  #{:try-lock! :unlock! :lock! :mpsc-add! :mpsc-poll! :mpsc-empty? :flag-cas! :flag-set! :flag?
    :kids-add! :kids-count :submit-enter! :submit-hold! :submit-leave! :submit-retry-due?
    :submit-consume! :submit-release! :submit-close! :kid-accept! :kid-move! :kid-token
    :kid-finish! :execute-surely! :execute-or! :fresh-thread! :deref :worker-take :announced?
    :announce-completion! :swap-vals! :reset-vals! :timer-fire :unschedule!})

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

(defn- explore-with [redefs sc]
  (with-redefs-fn redefs #(explore sc {:bound 2 :pct-runs 0 :seed 1 :minutes 3})))

(deftest injected-defects-are-found
  (testing "run-after! runs the action lane before the engine lane"
    (let [f (:failure (explore-with {#'engine/run-after! actions-first-run-after} (scenarios :lanes)))]
      (is (= :deadlock (:outcome (first (:violations f)))) (pr-str (show (:violations f))))))
  (testing "await-complete's fast path reads the complete mark, not the announcement (r10)"
    (let [await0 engine/await-complete
          f (:failure (explore-with {#'engine/await-complete
                                     (fn [w & more] (if (engine/complete-mark? w) true (apply await0 w more)))}
                                    (scenarios :complete)))]
      (is (= :await-complete (first (first (:violations f)))) (pr-str (show (:violations f)))))))
