(ns org.replikativ.spindel.testing.sched
  "Controlled scheduling of spindel's real JVM host boundary (engine-spec
   §5.0: gates, ingress, handoff, executors, after-gate lanes, the finish
   reservation word, completion publication and announcement).

   Managed threads run one at a time. Each stops at yield points placed
   before the host primitives (`impl.host`, installed with `with-redefs`)
   and before the completion atom operations, and a strategy picks the
   thread that runs next. Blocking is managed: a thread waiting on an
   undelivered promise, a held gate (`hs/lock!`) or an idle executor worker
   is not runnable. No runnable thread while one is still waiting (and not
   an idle worker) is a deadlock.

   Strategies: exhaustive depth-first search with a preemption bound (CHESS;
   every schedule replays from scratch) and PCT (seeded random priorities).
   A failing run reports its schedule: the thread chosen at each choice
   point, replayable with `replay`.

   Scope: one exploration at a time per JVM (the redefinitions are global
   while it runs; unmanaged threads fall through to the originals). Work the
   engine hands to unmanaged machinery is cut: metadata jobs and collection
   actions are dropped while exploring (they create no runnable work, §5.0)."
  (:require [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.lifetime :as lt])
  (:import [java.util ArrayDeque Random]
           [java.util.concurrent ConcurrentLinkedQueue Executor RejectedExecutionException Semaphore TimeUnit]
           [java.util.concurrent.locks ReentrantLock]))

;; ---------------------------------------------------------------------------
;; Runs and managed threads

(defonce ^:private ^ThreadLocal tl (ThreadLocal.))

(def ^:private abort-error
  ;; thrown into a managed thread that waits once its run was abandoned
  (Error. "sched: run aborted"))

(defn- new-run [scenario choose labels]
  {:scenario scenario
   :choose choose                       ; (fn [run enabled cur k] -> thread)
   :labels labels                       ; active yield labels (nil: all)
   :threads (volatile! [])              ; managed threads in creation order
   :phase (volatile! :setup)
   :ctx (volatile! nil)
   :results (volatile! {})              ; main thread index -> [:ok v] | [:threw t]
   :choices (volatile! [])              ; choice points of the main phase
   :pre (volatile! 0)                   ; preemptions so far
   :steps (volatile! 0)
   :trace (volatile! [])                ; [thread-name label] per yield
   :counts (java.util.HashMap.)         ; label -> yields
   :monitors (volatile! [])             ; JVM monitors no yield may happen under
   :violations (volatile! [])
   :reports (volatile! [])
   :aborted (volatile! false)
   :outcome (promise)
   :next-name (volatile! {})
   :default-ex (volatile! nil)})

(defn- current [] (.get tl))
(defn- run-of [^objects m] (aget m 0))
(defn- me-of [^objects m] (aget m 1))

(defn- aborted? [run] @(:aborted run))

(defn managed?
  "Whether this thread is a managed thread of a live run."
  []
  (when-let [m (current)] (not (aborted? (run-of m)))))

(defn- fresh-name [run prefix]
  (let [n (inc (get @(:next-name run) prefix 0))]
    (vswap! (:next-name run) assoc prefix n)
    (str prefix n)))

(defn- st [t] @(:st t))

(defn- enabled? [t]
  (let [s (st t)]
    (and (not= :done (:status s))
         (let [b (:block s)] (or (nil? b) (boolean (b)))))))

(defn- idle? [t]
  (let [s (st t)] (or (= :done (:status s)) (:idle? s))))

(declare spawn! finish!)

(defn- start-main!
  "The setup is quiescent: the main threads start, in order."
  [run]
  (vreset! (:phase run) :main)
  (let [ctx @(:ctx run)]
    (doseq [[i f] (map-indexed vector (:threads (:scenario run)))]
      (spawn! run (str "t" (inc i))
              (fn []
                ;; the result first: vswap! reads the map before its arguments run
                (let [r (try [:ok (f ctx)]
                             (catch Throwable t
                               (when (identical? t abort-error) (throw t))
                               [:threw t]))]
                  (vswap! (:results run) assoc i r)))
              false))))

(defn- decide!
  "The thread to run next, called by the running thread `me` at a yield
   point (or as it ends); nil when none can run."
  [run me]
  (let [en (filterv enabled? @(:threads run))]
    ;; the setup ended and nothing of it can run on (work it left waiting,
    ;; such as an offload or a timer, races the main threads)
    (if (and (empty? en) (= :setup @(:phase run)) (= :done (:status (st (first @(:threads run))))))
      (do (start-main! run) (recur run me))
      (when (seq en)
        (vswap! (:steps run) inc)
        (let [cur (when me (some #(when (= (:idx %) (:idx me)) %) en))]
          (if (or (= 1 (count en)) (= :setup @(:phase run)))
            (or cur (first en))
            (let [k (count @(:choices run))
                  c ((:choose run) run en cur k)]
              (vswap! (:choices run) conj {:en (mapv :idx en) :c (:idx c)
                                           :cur (:idx cur) :pre @(:pre run)})
              (when (and cur (not= (:idx c) (:idx cur))) (vswap! (:pre run) inc))
              c)))))))

(defn- outcome-now [run]
  (let [ts @(:threads run)
        stuck (remove idle? ts)]
    (if (empty? stuck)
      {:outcome :complete}
      {:outcome (if (= :setup @(:phase run)) :setup-deadlock :deadlock)
       :blocked (mapv (fn [t] [(:name t) (:label (st t)) (:where (st t))]) stuck)})))

(defn- hand-to!
  "`me` stops; `nxt` runs. Returns once `me` is chosen again (or the run is
   aborted)."
  [run me nxt]
  (.release ^Semaphore (:sem nxt))
  (when me
    (.acquireUninterruptibly ^Semaphore (:sem me))))

(defn- switch!
  "Scheduling decision at a yield point of `me` (its state already set)."
  [run me]
  (let [nxt (decide! run me)]
    (cond
      (nil? nxt) (do (deliver (:outcome run) (outcome-now run))
                     (.acquireUninterruptibly ^Semaphore (:sem me)))
      (= (:idx nxt) (:idx me)) nil
      :else (hand-to! run me nxt))))

(defn- holding-monitor? [run]
  (let [ms @(:monitors run)]
    (loop [i 0]
      (cond (== i (count ms)) false
            (Thread/holdsLock (nth ms i)) true
            :else (recur (inc i))))))

(defn- where
  "The engine and scenario frames of this thread's stack (a blocked wait)."
  []
  (->> (.getStackTrace (Thread/currentThread))
       (map (fn [^StackTraceElement e] (str (.getClassName e) ":" (.getLineNumber e))))
       (filter #(re-find #"spindel" %))
       (remove #(re-find #"testing\.sched\$|testing.sched\$" %))
       (take 10)
       vec))

(defn yield!
  "A yield point labelled `label` of the calling thread (a no-op on an
   unmanaged thread). `block`: nil, or a fn that is true once this thread
   may continue (it is not runnable before). `idle?`: an idle worker's
   wait, which does not count as a deadlock."
  ([label] (yield! label nil false))
  ([label block idle?]
   (when-let [m (current)]
     (let [run (run-of m) me (me-of m)]
       (cond
         (aborted? run) (when block (throw abort-error))
         ;; never switch inside a JVM monitor another thread may enter
         (holding-monitor? run)
         (when (and block (not (block)))
           (vswap! (:violations run) conj [:blocked-in-monitor (:name me) label]))
         (and (nil? block) (some? (:labels run)) (not (contains? (:labels run) label))) nil
         :else
         (do (.merge ^java.util.HashMap (:counts run) label 1 +)
             (vswap! (:trace run) conj [(:name me) label])
             (vreset! (:st me) {:status :ready :label label :block block :idle? idle?
                                :where (when (and block (not idle?) (not (block))) (where))})
             (switch! run me)
             (vreset! (:st me) {:status :running :label label})
             (when (aborted? run) (when block (throw abort-error)))))))))

(defn- finish!
  "Thread `me` ends."
  [run me]
  (vreset! (:st me) {:status :done})
  (when-not (aborted? run)
    (if-let [nxt (decide! run me)]
      (hand-to! run nil nxt)
      (deliver (:outcome run) (outcome-now run)))))

(defn- spawn!
  "A managed thread running `(f)`, runnable from now on (it starts when the
   scheduler picks it). Returns it, or nil in an aborted run."
  [run nm f daemon?]
  (when-not (aborted? run)
    (let [t {:idx (count @(:threads run)) :name nm :sem (Semaphore. 0)
             :st (volatile! {:status :ready :label :start}) :daemon? daemon?}
          th (Thread. ^Runnable
                      (fn []
                        (.set tl (object-array [run t]))
                        (.acquireUninterruptibly ^Semaphore (:sem t))
                        (try
                          (when-not (aborted? run) (f))
                          (catch Throwable e
                            (when-not (or (identical? e abort-error) (aborted? run))
                              (vswap! (:violations run) conj [:thread-threw nm e])))
                          (finally (finish! run t))))
                      (str "sched-" nm))]
      (.setDaemon th true)
      (vswap! (:threads run) conj (assoc t :thread th))
      (.start th)
      t)))

;; ---------------------------------------------------------------------------
;; Managed primitives

(defn- block-until!
  "Blocks the calling managed thread until `(ok?)`."
  [label ok?]
  (when-not (ok?) (yield! label ok? false)))

(defn- managed-lock
  "A gate: a ReentrantLock whose operations go to an inner lock, with a
   yield point before unlock (`hs/unlock!` is inlined at its call sites, so
   only the object can intercept it). Its JVM monitor (the close lock) is
   the proxy's own."
  []
  (let [inner (ReentrantLock.)]
    (proxy [ReentrantLock] []
      (lock [] (.lock inner))
      (tryLock ([] (.tryLock inner)) ([n u] (.tryLock inner n u)))
      (unlock [] (yield! :unlock!) (.unlock inner))
      (isHeldByCurrentThread [] (.isHeldByCurrentThread inner))
      (isLocked [] (.isLocked inner))
      (getHoldCount [] (.getHoldCount inner))
      (toString [] (str "gate:" (.toString inner))))))

(defn- managed-queue
  "An ingress queue with yield points before add, poll and isEmpty
   (`mpsc-poll!`/`mpsc-empty?` are inlined)."
  []
  (let [inner (ConcurrentLinkedQueue.)]
    (proxy [ConcurrentLinkedQueue] []
      (add [x] (yield! :mpsc-add!) (.add inner x))
      (offer [x] (yield! :mpsc-add!) (.offer inner x))
      (poll [] (yield! :mpsc-poll!) (.poll inner))
      (isEmpty [] (yield! :mpsc-empty?) (.isEmpty inner))
      (peek [] (.peek inner))
      (size [] (.size inner))
      (iterator [] (.iterator inner))
      (toString [] (.toString inner)))))

(defn executor
  "A managed executor for the current run: each submission runs on a fresh
   managed thread (unbounded, the default JVM executor's capacity), or on
   one of `workers` managed workers taking from a FIFO queue. Asynchronous
   (never runs a submission inside `execute`). Call it on a managed thread
   (a scenario's setup)."
  ([] (executor nil))
  ([workers]
   (let [run (run-of (current))
         ;; :reject: refuses every submission (the fresh-thread fallback)
         reject? (= :reject workers)
         q (ArrayDeque.)
         live (volatile! 0)]
     (reify Executor
       (execute [_ r]
         (when (or reject? (aborted? run)) (throw (RejectedExecutionException. "sched: refused")))
         (if (nil? workers)
           (spawn! run (fresh-name run "w") #(.run ^Runnable r) false)
           (do (.addLast q r)
               (when (< (long @live) (long workers))
                 (vswap! live inc)
                 (spawn! run (fresh-name run "p")
                         (fn []
                           (loop []
                             (yield! :worker-take #(not (.isEmpty q)) true)
                             (when-let [r (.pollFirst q)]
                               (try (.run ^Runnable r)
                                    (catch Throwable e
                                      (when (identical? e abort-error) (throw e))
                                      (vswap! (:violations run) conj [:worker-threw e]))))
                             (recur)))
                         true)))))))))

(defn- default-executor [run]
  (or @(:default-ex run)
      (vreset! (:default-ex run)
               (reify Executor
                 (execute [_ r]
                   (when (aborted? run) (throw (RejectedExecutionException. "sched: aborted")))
                   (spawn! run (fresh-name run "v") #(.run ^Runnable r) false))))))

(defn violation!
  "Records a property violation of the current run."
  [v]
  (when-let [m (current)] (vswap! (:violations (run-of m)) conj v))
  nil)

;; ---------------------------------------------------------------------------
;; Instrumentation (installed for an exploration)

(def ^:private yielding-hs
  "Host primitives with a yield point before them."
  ['try-lock! 'flag-cas! 'flag-set! 'flag? 'kids-add! 'kids-count
   'submit-enter! 'submit-hold! 'submit-leave! 'submit-retry-due? 'submit-consume!
   'submit-release! 'submit-close! 'submit-reopen!
   'kid-accept! 'kid-move! 'kid-token 'kid-finish! 'unschedule!
   'execute-surely! 'execute-or! 'execute!])

(def yield-labels
  "Every label a yield point can carry."
  (into #{:unlock! :mpsc-add! :mpsc-poll! :mpsc-empty? :lock! :deref :worker-take :start
          :fresh-thread! :announced? :announce-completion! :swap-vals! :reset-vals! :timer-fire}
        (map keyword yielding-hs)))

(defn- promise? [x]
  (and (instance? clojure.lang.IPending x) (instance? clojure.lang.IBlockingDeref x)
       (not (instance? java.util.concurrent.Future x))))

(defn- instrumentation []
  (let [orig (fn [sym] @(ns-resolve 'org.replikativ.spindel.impl.host sym))
        deref0 clojure.core/deref
        swap-vals0 clojure.core/swap-vals!
        reset-vals0 clojure.core/reset-vals!
        lock!0 hs/lock!
        lock0 hs/lock
        mpsc0 hs/mpsc
        fresh0 hs/fresh-thread!
        schedule0 hs/schedule!
        executor0 hs/executor
        metadata0 hs/metadata-later!
        collect0 hs/on-collect!
        family0 lt/family
        report0 engine/report!
        announced0 @#'engine/announced?
        announce0 @#'engine/announce-completion!
        register! (fn [o] (when-let [m (current)] (vswap! (:monitors (run-of m)) conj o)) o)]
    (merge
     (into {} (for [s yielding-hs]
                (let [f (orig s) l (keyword s)]
                  [(ns-resolve 'org.replikativ.spindel.impl.host s)
                   (fn [& args] (yield! l) (apply f args))])))
     {#'hs/lock (fn [] (if (current) (register! (managed-lock)) (lock0)))
      #'hs/mpsc (fn [] (if (current) (managed-queue) (mpsc0)))
      #'hs/lock! (fn [^ReentrantLock lk]
                   (if (and (managed?) (not (.isHeldByCurrentThread lk)))
                     (loop []
                       (yield! :lock! #(not (.isLocked lk)) false)
                       (when-not (.tryLock lk) (recur)))
                     (lock!0 lk))
                   nil)
      #'hs/fresh-thread! (fn [f]
                           (if-let [m (current)]
                             (do (yield! :fresh-thread!)
                                 (spawn! (run-of m) (fresh-name (run-of m) "f") f false) nil)
                             (fresh0 f)))
      ;; a timer fires on a managed thread of its own once the main phase
      ;; started (no clock: it may fire at any point after that)
      #'hs/schedule! (fn [ms f]
                       (if-let [m (current)]
                         (let [run (run-of m)
                               claimed (java.util.concurrent.atomic.AtomicBoolean. false)]
                           (spawn! run (fresh-name run "tm")
                                   (fn []
                                     (yield! :timer-fire #(= :main @(:phase run)) false)
                                     (when (.compareAndSet claimed false true) (f)))
                                   false)
                           (hs/->Timer claimed (java.util.concurrent.CompletableFuture.)))
                         (schedule0 ms f)))
      #'hs/executor (fn [] (if-let [m (current)] (default-executor (run-of m)) (executor0)))
      #'hs/metadata-later! (fn ([f] (when-not (current) (metadata0 f)))
                             ([f ms] (when-not (current) (metadata0 f ms))))
      #'hs/on-collect! (fn [x f] (when-not (current) (collect0 x f)))
      #'lt/family (fn [] (let [fam (family0)] (register! (:ownership-lock fam)) fam))
      #'engine/report! (fn [what t]
                         (if-let [m (current)]
                           (do (vswap! (:reports (run-of m)) conj [what t]) nil)
                           (report0 what t)))
      #'engine/announced? (fn [w] (yield! :announced?) (announced0 w))
      #'engine/announce-completion! (fn [w] (yield! :announce-completion!) (announce0 w))
      #'clojure.core/swap-vals! (fn [& args] (yield! :swap-vals!) (apply swap-vals0 args))
      #'clojure.core/reset-vals! (fn [a v] (yield! :reset-vals!) (reset-vals0 a v))
      #'clojure.core/deref (fn
                             ([x] (when (and (promise? x) (current)) (block-until! :deref #(realized? x)))
                              (deref0 x))
                             ([x ms v]
                              ;; a timed wait is a wait: deadlock detection needs no clock
                              (if (and (promise? x) (current))
                                (do (block-until! :deref #(realized? x)) (deref0 x))
                                (deref0 x ms v))))})))

(defn with-instrumentation
  "Calls `(f)` with the yield points and managed primitives installed."
  [f]
  (with-redefs-fn (instrumentation) f))

(def ^:private lt-monitor
  ;; lifetime's registry monitor: no yield under it
  @#'lt/monitor)

;; ---------------------------------------------------------------------------
;; One run

(defn- abort! [run]
  (vreset! (:aborted run) true)
  (doseq [t @(:threads run)] (.release ^Semaphore (:sem t) 4))
  (doseq [t @(:threads run)]
    (.join ^Thread (:thread t) 2000))
  (let [alive (filter #(.isAlive ^Thread (:thread %)) @(:threads run))]
    (when (seq alive) (vswap! (:violations run) conj [:leaked-threads (mapv :name alive)]))))

(defn- stacks [run]
  (into {} (for [t @(:threads run) :when (.isAlive ^Thread (:thread t))]
             [(:name t) (mapv str (take 40 (.getStackTrace ^Thread (:thread t))))])))

(defn run-once
  "Runs `scenario` once under `choose`: {:outcome :complete|:deadlock|...,
   :violations [...], :schedule [thread-index ...], :names {index name},
   :trace [[name label] ...], :counts {label n}}.

   scenario: {:setup (fn [] ctx), :threads [(fn [ctx] v) ...],
              :check (fn [ctx results] violations)}; `results` maps a
   main thread's index to [:ok v] or [:threw t]."
  [scenario choose {:keys [labels stall-ms] :or {stall-ms 10000}}]
  (let [run (new-run scenario choose labels)
        setup (spawn! run "s" (fn [] (vreset! (:ctx run) ((:setup scenario)))) false)]
    (vswap! (:monitors run) conj lt-monitor)
    (.release ^Semaphore (:sem setup))
    (let [res (loop [last-steps -1 since (System/currentTimeMillis)]
                (let [o (deref (:outcome run) 200 nil)
                      steps @(:steps run)
                      now (System/currentTimeMillis)]
                  (cond o o
                        (not= steps last-steps) (recur steps now)
                        (> (- now since) stall-ms)
                        {:outcome :stuck :stacks (stacks run)}
                        :else (recur last-steps since))))
          stuck-stacks (:stacks res)]
      (abort! run)
      (let [results @(:results run)
            checked (when (= :complete (:outcome res))
                      (try (seq ((:check scenario (constantly nil)) @(:ctx run) results))
                           (catch Throwable t [[:check-threw t]])))
            threw (for [[i [tag t]] results :when (= :threw tag)
                        :when (not ((:allowed-throw scenario (constantly false)) t))]
                    [:main-threw i t])
            vs (vec (concat (when (#{:deadlock :setup-deadlock :stuck} (:outcome res))
                              [(dissoc res :stacks)])
                            @(:violations run) threw checked))]
        (cond-> {:outcome (:outcome res)
                 :violations vs
                 :schedule (mapv :c @(:choices run))
                 :choices @(:choices run)
                 :names (into {} (map (juxt :idx :name)) @(:threads run))
                 :trace @(:trace run)
                 :reports @(:reports run)
                 :counts (into {} (:counts run))
                 :steps @(:steps run)}
          stuck-stacks (assoc :stacks stuck-stacks))))))

;; ---------------------------------------------------------------------------
;; Strategies

(defn- by-idx [en i] (some #(when (= i (:idx %)) %) en))

(defn replay-chooser
  "Follows `prefix` (thread indices at successive choice points), then runs
   non-preemptively: the current thread while it can, else the lowest one.
   A prefix choice that is not runnable marks the run nondeterministic."
  [prefix]
  (fn [run en cur k]
    (if (< k (count prefix))
      (or (by-idx en (nth prefix k))
          (do (vswap! (:violations run) conj [:nondeterministic-replay k (nth prefix k) (mapv :idx en)])
              (or cur (first en))))
      (or cur (first en)))))

(defn- pct-chooser
  "PCT (Burckhardt et al.): random distinct priorities, `d`-1 change points
   among the first `k` choice points; the highest-priority runnable thread
   runs."
  [^Random rnd d k]
  (let [prio (volatile! {})
        changes (into {} (map (fn [j] [(.nextInt rnd (int (max 1 k))) j])) (range 1 d))]
    (fn [_run en cur step]
      (doseq [t en]
        (when-not (contains? @prio (:idx t))
          (vswap! prio assoc (:idx t) (+ d (.nextInt rnd 1000000)))))
      (when-let [j (and cur (changes step))]
        (vswap! prio assoc (:idx cur) j))
      (apply max-key #(get @prio (:idx %)) (reverse en)))))

(defn- failed? [r] (seq (:violations r)))

(defn- summary [r]
  (-> r (select-keys [:outcome :violations :schedule :names :steps :reports :stacks])
      (assoc :trace-tail (vec (take-last 60 (:trace r))))))

(defn- cost
  "What choosing `a` at choice point `f` costs: a preemption (`:preemption`,
   CHESS: the current thread could have continued), or any deviation from
   the default schedule (`:delay`: the current thread, else the lowest)."
  [mode {:keys [en cur]} a]
  (case mode
    :preemption (if (and cur (not= a cur)) 1 0)
    :delay (if (= a (or cur (first en))) 0 1)))

(defn dfs
  "Exhaustive search of `scenario`'s schedules with at most `bound`
   preemptions (`:mode :preemption`, the default; CHESS) or deviations
   from the default schedule (`:mode :delay`, delay bounding: switches when
   a thread blocks or ends count too, which keeps scenarios with many
   short-lived executor threads tractable). Every schedule replays from
   scratch. Stops at the first failing schedule. Returns {:runs n
   :exhausted? bool :failure summary}."
  [scenario {:keys [bound max-runs deadline-ms mode] :or {bound 2 max-runs 100000 mode :preemption} :as opts}]
  (loop [prefix [] frames [] runs 0 counts {}]
    (let [r (run-once scenario (replay-chooser prefix) opts)
          counts (merge-with + counts (:counts r))
          log (:choices r)
          r (if-let [i (first (filter #(not= (:en (nth log % nil)) (:en (nth frames %)))
                                      (range (min (count prefix) (count frames)))))]
              (update r :violations conj [:nondeterministic-replay i])
              r)
          kept (subvec frames 0 (min (count prefix) (count frames)))
          frames (loop [fs kept
                        pre (reduce + 0 (map #(cost mode % (:c %)) kept))
                        log (drop (count prefix) log)]
                   (if-let [f (first log)]
                     (recur (conj fs (assoc f :tried #{(:c f)} :pre pre)) (+ pre (long (cost mode f (:c f)))) (rest log))
                     fs))]
      (if (failed? r)
        {:runs (inc runs) :failure (summary r) :counts counts}
        (let [alt (fn [i]
                    (let [{:keys [en pre tried] :as f} (nth frames i)]
                      (first (for [a en
                                   :when (not (tried a))
                                   :when (<= (+ (long pre) (long (cost mode f a))) (long bound))]
                               a))))
              i (loop [i (dec (count frames))]
                  (cond (neg? i) nil (alt i) i :else (recur (dec i))))]
          (cond
            (nil? i) {:runs (inc runs) :exhausted? true :counts counts}
            (or (>= (inc runs) max-runs) (and deadline-ms (> (System/currentTimeMillis) deadline-ms)))
            {:runs (inc runs) :exhausted? false :counts counts}
            :else
            (let [a (alt i)
                  frames (-> (subvec frames 0 (inc i))
                             (update i #(-> % (assoc :c a) (update :tried conj a))))]
              (recur (mapv :c frames) frames (inc runs) counts))))))))

(defn pct
  "`n` PCT runs of `scenario` with priority-change depth `d`, from `seed`.
   Stops at the first failing schedule."
  [scenario {:keys [n d seed deadline-ms] :or {n 1000 d 3 seed 1} :as opts}]
  (let [rnd (Random. (long seed))
        k (max 1 (count (:choices (run-once scenario (replay-chooser []) opts))))]
    (loop [i 0 counts {}]
      (if (or (= i n) (and deadline-ms (> (System/currentTimeMillis) deadline-ms)))
        {:runs i :counts counts :complete? (= i n)}
        (let [r (run-once scenario (pct-chooser rnd d k) opts)
              counts (merge-with + counts (:counts r))]
          (if (failed? r)
            {:runs (inc i) :failure (assoc (summary r) :pct {:seed seed :d d :k k :run i}) :counts counts}
            (recur (inc i) counts)))))))

(defn replay
  "Replays `schedule` (a failure's :schedule) once."
  [scenario schedule opts]
  (summary (run-once scenario (replay-chooser schedule) opts)))

(defn schedule-str
  "A failure's schedule as thread names, run-length encoded."
  [{:keys [schedule names]}]
  (->> schedule (map names) (partition-by identity)
       (map #(if (= 1 (count %)) (first %) (str (first %) "x" (count %))))
       (clojure.string/join " ")))
