(ns org.replikativ.spindel.testing.sched
  "Controlled scheduling of spindel's real JVM host boundary (engine-spec
   §5.0: gates, ingress, handoff, executors, after-gate lanes, the finish
   reservation word, completion publication and announcement).

   Managed threads run one at a time. Each stops at yield points placed
   before the host primitives (`impl.host`, installed with `with-redefs`),
   at every operation on the completion subscriptions and close results
   (managed atoms), at the close and ownership locks (managed mutexes), at
   the offload and await-op controller transitions, and after a submission
   reservation (before the plain admission reads), and a strategy picks
   the thread that runs next. Blocking is managed: a thread waiting on an
   undelivered promise (woken by an interrupt, as a real promise wait), a
   held gate or mutex, or an idle executor worker is not runnable. No
   runnable thread while one is still waiting (and not an idle worker) is a
   deadlock.

   Strategies: exhaustive depth-first search with a preemption bound (CHESS)
   or a delay bound, every schedule replayed from scratch and checked
   against the recorded choice points, and PCT (seeded random priorities).
   A failing run reports its schedule: the thread chosen at each choice
   point, replayable with `replay`.

   JVM monitors that stay monitors (the lifetime registry, row monitors of
   handle cells, MVCC versions and the offload/await-op controllers): a
   thread never switches while it holds one (the steps inside run
   atomically); each suppressed switch is counted as :in-monitor/<label>.

   Scope: one exploration at a time per JVM (`with-instrumentation` is
   serialized; the redefinitions are global while it runs and unmanaged
   threads fall through to the originals). Metadata jobs and collection
   actions are dropped while exploring (they create no runnable work, §5.0)."
  (:require [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.lifetime :as lt]
            [org.replikativ.spindel.impl.rows :as rw])
  (:import [java.lang StackWalker StackWalker$StackFrame]
           [java.util ArrayDeque Random]
           [java.util.concurrent ConcurrentLinkedQueue Executor RejectedExecutionException Semaphore]
           [java.util.concurrent.locks LockSupport ReentrantLock]))

;; ---------------------------------------------------------------------------
;; Runs and managed threads

(defonce ^:private ^ThreadLocal tl (ThreadLocal.))

(def ^:private abort-error
  ;; thrown at the next yield point of a managed thread once its run was
  ;; abandoned
  (Error. "sched: run aborted"))

(defn- new-run [scenario choose labels]
  {:scenario scenario
   :choose choose                       ; (fn [run enabled cur k] -> thread)
   :labels labels                       ; active yield labels (nil: all)
   :threads (volatile! [])              ; managed threads in creation order
   :reg (Object.)                       ; registration vs abort (spawn!, abort!)
   :phase (volatile! :setup)
   :ctx (volatile! nil)
   :results (volatile! {})              ; main thread index -> [:ok v] | [:threw t]
   :choices (volatile! [])              ; choice points of the main phase
   :pre (volatile! 0)                   ; preemptions so far
   :steps (volatile! 0)
   :trace (volatile! [])                ; [thread-name label] per yield
   :counts (java.util.HashMap.)         ; label -> yields
   :monitors (volatile! [])             ; JVM monitors no yield may happen under
   :mutexes (java.util.IdentityHashMap.) ; monitor object -> managed mutex
   :gates (volatile! [])                ; gates created in this run
   :violations (volatile! [])
   :reports (volatile! [])
   :events (volatile! [])               ; event! records, passed to the check as :events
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

;; Set once an abandoned run leaves a thread alive or a gate or mutex held:
;; every later run in this JVM is refused (`run-once`).
(defonce ^:private tainted (atom nil))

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

(def ^:private ^java.lang.management.ThreadMXBean mx
  (java.lang.management.ManagementFactory/getThreadMXBean))

(defn- jvm-monitor-held?
  "Whether this thread holds any JVM monitor (costly: only at switches)."
  []
  (pos? (alength (.getLockedMonitors ^java.lang.management.ThreadInfo
                  (first (.getThreadInfo mx (long-array [(.getId (Thread/currentThread))]) true false))))))

(defn- decide!
  "The thread to run next, called by the running thread `me` at a yield
   point (or as it ends); nil when none can run."
  [run me]
  (let [en (or (not-empty (filterv enabled? @(:threads run)))
               ;; none: once more, for a wakeup (an unmanaged interrupt)
               ;; that landed during the scan
               (filterv enabled? @(:threads run)))]
    ;; the setup ended and nothing of it can run on (work it left waiting,
    ;; such as an offload or a timer, races the main threads)
    (if (and (empty? en) (= :setup @(:phase run)) (= :done (:status (st (first @(:threads run))))))
      (do (start-main! run) (recur run me))
      (when (seq en)
        (vswap! (:steps run) inc)
        (let [cur (when me (some #(when (= (:idx %) (:idx me)) %) en))]
          (cond
            (or (= 1 (count en)) (= :setup @(:phase run))) (or cur (first en))
            ;; inside a JVM monitor another thread may enter: no switch while
            ;; `me` can run on (the steps inside the monitor are atomic)
            (and cur (jvm-monitor-held?))
            (do (.merge ^java.util.HashMap (:counts run) [:in-monitor (:label (st me))] 1 +)
                cur)
            :else
            (let [k (count @(:choices run))
                  c ((:choose run) run en cur k)]
              ;; the choice point's identity: who could run, who ran, and
              ;; where the deciding thread stands (replay checks all three)
              (vswap! (:choices run) conj {:en (mapv :idx en) :c (:idx c) :cur (:idx cur)
                                           :at (when me [(:idx me) (:label (st me))])
                                           :pre @(:pre run)})
              ;; a choice point at this label (coverage: a race explored here)
              (when me (.merge ^java.util.HashMap (:counts run) [:choice (:label (st me))] 1 +))
              (when (and cur (not= (:idx c) (:idx cur))) (vswap! (:pre run) inc))
              c)))))))

(defn- outcome-now [run]
  (let [ts @(:threads run)
        stuck (remove idle? ts)]
    (if (empty? stuck)
      {:outcome :complete}
      {:outcome (if (= :setup @(:phase run)) :setup-deadlock :deadlock)
       :blocked (mapv (fn [t] [(:name t) (:label (st t)) (:where (st t))]) stuck)})))

(defn- park!
  "`me` waits for its turn. An interrupt meanwhile moves from its JVM flag
   to the pending record (:intr) in one step under the record's lock, the
   lock `interrupted?` reads both under, so the interrupt is seen from the
   moment it is sent, whenever this thread gets a CPU; the flag is set
   again once `me` runs."
  [me]
  (loop [got false]
    (if (.tryAcquire ^Semaphore (:sem me))
      (when got (.interrupt (Thread/currentThread)))
      (do (LockSupport/park)
          (if (locking (:intr me)
                (when (Thread/interrupted) (vreset! (:intr me) true) true))
            (recur true)
            (recur got))))))

(defn- wake!
  "Gives thread `t` its turn."
  [t]
  (.release ^Semaphore (:sem t))
  (when-let [th @(:th t)] (LockSupport/unpark th)))

(defn- interrupted?
  "Whether an interrupt was sent to managed thread `t` and is not yet
   observed: its JVM flag until `park!` records it, then :intr (both read
   under the record's lock, the flag first)."
  [t]
  (locking (:intr t)
    (or (when-let [^Thread th @(:th t)] (.isInterrupted th)) @(:intr t))))

(defn- hand-to!
  "`me` stops; `nxt` runs. Returns once `me` is chosen again (or the run is
   aborted)."
  [run me nxt]
  (wake! nxt)
  (when me (park! me)))

(defn- switch!
  "Scheduling decision at a yield point of `me` (its state already set)."
  [run me]
  (let [nxt (decide! run me)]
    (cond
      (nil? nxt) (do (deliver (:outcome run) (outcome-now run))
                     (park! me))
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
       (remove #(re-find #"testing\.sched\$" %))
       (take 10)
       vec))

(defn- mutexes
  "A snapshot of `run`'s managed mutexes (its table is written under its
   own monitor: threads of an abandoned run run unmanaged)."
  [run]
  (let [^java.util.IdentityHashMap mt (:mutexes run)]
    (locking mt (vec (.values mt)))))

(defn- holds-lock?
  "Whether this thread holds a gate or managed mutex of `run`."
  [run]
  (or (some #(.isHeldByCurrentThread ^ReentrantLock %) @(:gates run))
      (some #(.isHeldByCurrentThread ^ReentrantLock %) (mutexes run))))

(def ^:private abort-grace
  ;; steps a thread holding a gate or mutex may still take once its run is
  ;; abandoned
  64)

(defn- unwind?
  "Whether a yield point of thread `me` in an abandoned run throws the
   abort: not before a release; a wait always. A step while `me` holds a
   gate or mutex is deferred, up to `abort-grace` of them, so it runs on to
   the cleanup in scope that releases it (as across the ingress fast
   path's reservation end and queue check); past them it throws."
  [run me block release?]
  (and (not release?)
       (or (some? block)
           (not (holds-lock? run))
           (> (long (vswap! (:grace me) inc)) (long abort-grace)))))

(defn yield!
  "A yield point labelled `label` of the calling thread (a no-op on an
   unmanaged thread). `block`: nil, or a fn that is true once this thread
   may continue (it is not runnable before). `idle?`: an idle worker's
   wait, which does not count as a deadlock. `release?`: the point before
   a release (an unlock, a reservation's end), which an abandoned run never
   unwinds at, so its cleanup completes."
  ([label] (yield! label nil false false))
  ([label block idle?] (yield! label block idle? false))
  ([label block idle? release?]
   (when-let [m (current)]
     (let [run (run-of m) me (me-of m)]
       (cond
         ;; an abandoned run (ended, timed out or livelocked) unwinds its
         ;; threads at their next acquire or wait yield point
         (aborted? run) (when (unwind? run me block release?) (throw abort-error))
         ;; never switch inside a registered JVM monitor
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
             (when (and (aborted? run) (unwind? run me block release?)) (throw abort-error))))))))

(defn- yield-release!
  "The yield point before a release: never unwinds an abandoned run."
  [label]
  (yield! label nil false true))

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
   scheduler picks it). Returns it, or nil in an aborted run. Registered and
   started under the run's registration lock, which `abort!` sets the abort
   under: a thread is either refused or registered before the abort, and
   then woken by it."
  [run nm f daemon?]
  (locking (:reg run)
    (when-not (aborted? run)
      (let [t {:idx (count @(:threads run)) :name nm :sem (Semaphore. 0)
               :st (volatile! {:status :ready :label :start}) :daemon? daemon?
             ;; an interrupt sent to this thread and recorded by `park!`,
             ;; not yet observed by a managed wait
               :intr (volatile! false)
               :th (volatile! nil)
             ;; deferred steps once the run is abandoned (`unwind?`)
               :grace (volatile! 0)}
            th (Thread. ^Runnable
                (fn []
                  (.set tl (object-array [run t]))
                  (park! t)
                  (try
                    (when-not (aborted? run) (f))
                    (catch Throwable e
                      (when-not (or (identical? e abort-error) (aborted? run))
                        (vswap! (:violations run) conj [:thread-threw nm e])))
                    (finally (finish! run t))))
                        (str "sched-" nm))]
        (.setDaemon th true)
        (vreset! (:th t) th)
        (vswap! (:threads run) conj (assoc t :thread th))
        (.start th)
        t))))

;; ---------------------------------------------------------------------------
;; Managed primitives

(defn- managed-lock
  "A gate: a ReentrantLock whose operations go to an inner lock, with a
   yield point before unlock (`hs/unlock!` is inlined at its call sites, so
   only the object can intercept it)."
  []
  (let [inner (ReentrantLock.)]
    (proxy [ReentrantLock] []
      (lock [] (.lock inner))
      (tryLock ([] (.tryLock inner)) ([n u] (.tryLock inner n u)))
      (unlock [] (try (yield-release! :unlock!) (finally (.unlock inner))))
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

(defn- with-mutex
  "`(f)` holding the managed mutex standing for JVM monitor `o` (a close
   lock, an ownership lock): acquiring it waits like a gate (`lock!`), with
   yield points before acquire and release, so steps under it interleave and
   contention is managed."
  [run o site f]
  (let [^java.util.IdentityHashMap mt (:mutexes run)
        ^ReentrantLock l (locking mt
                           (or (.get mt o) (let [l (ReentrantLock.)] (.put mt o l) l)))
        [acq rel] site]
    ;; an abandoned run's thread acquires nothing more
    (when (aborted? run) (throw abort-error))
    (if (.isHeldByCurrentThread l)
      (.lock l)
      (loop []
        (yield! acq #(not (.isLocked l)) false)
        (when-not (.tryLock l) (recur))))
    (try (f)
         (finally (try (yield-release! rel) (finally (.unlock l)))))))

(deftype ^:no-doc ManagedAtom [^clojure.lang.Atom a labels]
  ;; labels: {op label}; a yield point before every operation
  clojure.lang.IDeref
  (deref [_] (yield! (:deref labels)) (.deref a))
  clojure.lang.IAtom2
  (swap [_ f] (yield! (:swap labels)) (.swap a f))
  (swap [_ f x] (yield! (:swap labels)) (.swap a f x))
  (swap [_ f x y] (yield! (:swap labels)) (.swap a f x y))
  (swap [_ f x y args] (yield! (:swap labels)) (.swap a f x y args))
  (compareAndSet [_ o n] (yield! (:cas labels)) (.compareAndSet a o n))
  (reset [_ v] (yield! (:reset labels)) (.reset a v))
  (swapVals [_ f] (yield! (:swap-vals labels)) (.swapVals a f))
  (swapVals [_ f x] (yield! (:swap-vals labels)) (.swapVals a f x))
  (swapVals [_ f x y] (yield! (:swap-vals labels)) (.swapVals a f x y))
  (swapVals [_ f x y args] (yield! (:swap-vals labels)) (.swapVals a f x y args))
  (resetVals [_ v] (yield! (:reset-vals labels)) (.resetVals a v))
  clojure.lang.IRef
  (setValidator [_ f] (.setValidator a f))
  (getValidator [_] (.getValidator a))
  (getWatches [_] (.getWatches a))
  (addWatch [this k f] (.addWatch a k f) this)
  (removeWatch [this k] (.removeWatch a k) this))

(defn- atom-labels [site]
  (into {} (for [op [:deref :swap :cas :reset :swap-vals :reset-vals]]
             [op (keyword (name site) (name op))])))

(def ^:private complete-subs-labels (atom-labels :complete-subs))
(def ^:private close-result-labels (atom-labels :close-result))

(def ^:private ^StackWalker walker (StackWalker/getInstance))

(defn- source-lines
  "The engine source lines containing `needle`."
  [needle]
  (with-open [r (clojure.java.io/reader (clojure.java.io/resource "org/replikativ/spindel/impl/engine.cljc"))]
    (into #{} (keep-indexed (fn [i ^String l] (when (.contains l ^String needle) (inc i)))) (line-seq r))))

(def ^:private atom-sites
  ;; engine line -> site: where a world's completion subscriptions and a
  ;; close request's result are created
  (merge (zipmap (source-lines "rw/W-COMPLETE-SUBS (clojure.core/atom") (repeat :complete-subs))
         (zipmap (source-lines ":result (clojure.core/atom") (repeat :close-result))))

(defn- atom-site
  "The engine site creating an atom on this thread (the first frame
   outside clojure.core and this namespace): :complete-subs, :close-result
   or nil."
  []
  (.walk walker
         (reify java.util.function.Function
           (apply [_ s]
             (-> ^java.util.stream.Stream s
                 (.filter (reify java.util.function.Predicate
                            (test [_ fr] (let [c (.getClassName ^StackWalker$StackFrame fr)]
                                           (not (or (.startsWith c "clojure.") (.contains c "testing.sched")))))))
                 (.findFirst)
                 (.map (reify java.util.function.Function
                         (apply [_ fr] (let [^StackWalker$StackFrame fr fr]
                                         (when (= "engine.cljc" (.getFileName fr))
                                           (atom-sites (.getLineNumber fr)))))))
                 (.orElse nil))))))

(defn executor
  "A managed executor for the current run: each submission runs on a fresh
   managed thread (nil: unbounded, the default JVM executor's capacity), or
   on one of `workers` managed workers taking from a FIFO queue. :reject
   refuses every submission (the fresh-thread fallback); :queue-then-throw
   queues a submission for its one worker and then throws (a run followed
   by a throw: the fallback starts the same runnable a second time).
   Asynchronous (never runs a submission inside `execute`). Call it on a
   managed thread (a scenario's setup)."
  ([] (executor nil))
  ([workers]
   (let [run (run-of (current))
         reject? (= :reject workers)
         then-throw? (= :queue-then-throw workers)
         n (if then-throw? 1 workers)
         q (ArrayDeque.)
         live (volatile! 0)]
     (reify Executor
       (execute [_ r]
         (when (or reject? (aborted? run)) (throw (RejectedExecutionException. "sched: refused")))
         (if (nil? n)
           (spawn! run (fresh-name run "w") #(.run ^Runnable r) false)
           (do (.addLast q r)
               (when (< (long @live) (long n))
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
                         true))
               (when then-throw? (throw (RejectedExecutionException. "sched: queued, then threw"))))))))))

(defn- default-executor [run]
  (or @(:default-ex run)
      (vreset! (:default-ex run)
               (reify Executor
                 (execute [_ r]
                   (when (aborted? run) (throw (RejectedExecutionException. "sched: aborted")))
                   (spawn! run (fresh-name run "v") #(.run ^Runnable r) false))))))

(defn event!
  "Records an event `[kind & data]` of the current run (the check sees
   them as :events; counted as [:event kind])."
  [e]
  (when-let [m (current)]
    (vswap! (:events (run-of m)) conj e)
    (.merge ^java.util.HashMap (:counts (run-of m)) [:event (first e)] 1 +))
  nil)

(defn events
  "The events of the current run so far."
  []
  (when-let [m (current)] @(:events (run-of m))))

(defn violation!
  "Records a property violation of the current run."
  [v]
  (when-let [m (current)] (vswap! (:violations (run-of m)) conj v))
  nil)

;; ---------------------------------------------------------------------------
;; Instrumentation (installed for an exploration)

(def ^:private release-hs
  "Of those, the releases: an abandoned run still performs them."
  #{'submit-leave!})

(def ^:private yielding-hs
  "Host primitives with a yield point before them."
  ['try-lock! 'flag-cas! 'flag-set! 'flag? 'aref-get 'aref-cas! 'kids-add! 'kids-count
   'submit-leave! 'submit-retry-due? 'submit-consume!
   'submit-release! 'submit-close! 'submit-reopen!
   'kid-accept! 'kid-move! 'kid-token 'kid-finish! 'unschedule!
   'execute-surely! 'execute!
   'ctl-start!])

(def ^:private yielding-engine
  "Engine functions with a yield point before them: the await-op
   controller's transitions."
  ['op-settle! 'op-finish!])

(defn- promise-wait!
  "A managed wait for promise `x`: until delivered or interrupted."
  [m x]
  (let [me (me-of m)
        intr (:intr me)
        ok? #(or (realized? x) (interrupted? me))]
    (when-not (ok?) (yield! :deref ok? false))
    ;; the interrupt is observed here (the deref throws on its JVM flag)
    (vreset! intr false)))

(defn- promise? [x]
  (and (instance? clojure.lang.IPending x) (instance? clojure.lang.IBlockingDeref x)
       (not (instance? java.util.concurrent.Future x))))

(defn- instrumentation []
  (let [orig (fn [sym] @(ns-resolve 'org.replikativ.spindel.impl.host sym))
        deref0 clojure.core/deref
        atom0 clojure.core/atom
        lock!0 hs/lock!
        lock0 hs/lock
        mpsc0 hs/mpsc
        fresh0 hs/fresh-thread!
        schedule0 hs/schedule!
        executor0 hs/executor
        metadata0 hs/metadata-later!
        collect0 hs/on-collect!
        enter0 hs/submit-enter!
        ctl-cancel0 hs/ctl-cancel!
        ctl-finish0 hs/ctl-finish!
        op-cancel0 @#'engine/op-cancel!
        execute-or0 hs/execute-or!
        hold0 hs/submit-hold!
        report0 engine/report!
        close-lock0 @#'engine/with-close-lock
        ownership0 lt/with-ownership]
    (merge
     (into {} (for [s yielding-hs]
                (let [f (orig s) l (keyword s)]
                  [(ns-resolve 'org.replikativ.spindel.impl.host s)
                   (if (release-hs s)
                     (fn [& args] (yield-release! l) (apply f args))
                     (fn [& args] (yield! l) (apply f args)))])))
     (into {} (for [s yielding-engine]
                (let [v (ns-resolve 'org.replikativ.spindel.impl.engine s) f @v l (keyword s)]
                  [v (fn [& args] (yield! l) (apply f args))])))
     {;; a reservation, then (another step) the plain admission reads after it
      #'hs/submit-enter! (fn [a] (yield! :submit-enter!) (let [r (enter0 a)] (yield! :submit-enter!-after) r))
      #'hs/submit-hold! (fn [a] (yield! :submit-hold!) (let [r (hold0 a)] (yield! :submit-hold!-after) r))
;; cancellations, recorded: a start refused by cancellation (:cancel-before-start)
      ;; each submission's two sides (the queued work, the refusal path)
      ;; record their entry, before any guard of their own: events
      ;; [:submit id], then [:entry id :run|:reject] per entry
      #'hs/execute-or! (fn [ex on-reject f]
                         (yield! :execute-or!)
                         (if-let [m (current)]
                           (let [id (.merge ^java.util.HashMap (:counts (run-of m)) :execute-or!-submissions 1 +)]
                             (event! [:submit id])
                             (execute-or0 ex
                                          (fn [t] (event! [:entry id :reject]) (on-reject t))
                                          (fn [] (event! [:entry id :run]) (f))))
                           (execute-or0 ex on-reject f)))
      ;; the cancellation wins when the controller is still :new: read
      ;; before the call (no other thread runs in between), not from it
      #'hs/ctl-cancel! (fn [ctl] (yield! :ctl-cancel!)
                         (let [^objects c (:cell ctl)
                               before? (= :new (aget c 0))
                               r (ctl-cancel0 ctl)]
                           (when before? (event! [:cancel-before-start :offload]))
                           r))
      ;; the worker retires and clears the controller's interrupt
      #'hs/ctl-finish! (fn [ctl] (yield-release! :ctl-finish!)
                         (let [r (ctl-finish0 ctl)]
                           (when-let [m (current)] (vreset! (:intr (me-of m)) false))
                           r))
      ;; accepted (not cancelled yet, acknowledgement not claimed) while the
      ;; start has not claimed the controller (:new): read before the call
      #'engine/op-cancel! (fn [^objects c] (yield! :op-cancel!)
                            (let [before? (and (= :new (aget c 0)) (not (aget c 1)) (not (aget c 6)))
                                  r (op-cancel0 c)]
                              (when before? (event! [:cancel-before-start :await-op]))
                              r))
      #'hs/lock (fn [] (if-let [m (current)]
                         (let [g (managed-lock)] (vswap! (:gates (run-of m)) conj g) g)
                         (lock0)))
      #'hs/mpsc (fn [] (if (current) (managed-queue) (mpsc0)))
      ;; a thread of a run always takes the managed branch (by membership,
      ;; read once), which refuses every acquisition once the run is
      ;; abandoned; only a thread of no run takes the raw one
      #'hs/lock! (fn [^ReentrantLock lk]
                   (if-let [m (current)]
                     (do (when (aborted? (run-of m)) (throw abort-error))
                         (if (.isHeldByCurrentThread lk)
                           (.lock lk)
                           (loop []
                             (yield! :lock! #(not (.isLocked lk)) false)
                             (when-not (.tryLock lk) (recur)))))
                     (lock!0 lk))
                   nil)
      ;; the close monitor and the family ownership lock as managed mutexes
      #'engine/with-close-lock (fn [w f]
                                 (if-let [m (current)]
                                   (with-mutex (run-of m) (aget ^objects w rw/W-LOCK)
                                     [:close-lock :close-unlock] f)
                                   (close-lock0 w f)))
      #'lt/with-ownership (fn [family f]
                            (if-let [m (current)]
                              (with-mutex (run-of m) (:ownership-lock family)
                                [:ownership-lock :ownership-unlock] f)
                              (ownership0 family f)))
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
      #'engine/report! (fn [what t]
                         (if-let [m (current)]
                           (do (vswap! (:reports (run-of m)) conj [what t]) nil)
                           (report0 what t)))
      ;; the completion subscriptions and close results: managed atoms
      #'clojure.core/atom (fn
                            ([x] (if-let [site (and (managed?) (atom-site))]
                                   (ManagedAtom. (atom0 x) (if (= :complete-subs site)
                                                             complete-subs-labels close-result-labels))
                                   (atom0 x)))
                            ([x & options] (apply atom0 x options)))
      ;; a promise wait, interruptible as the real one: it ends on delivery
      ;; or on an interrupt (the real deref then throws InterruptedException)
      #'clojure.core/deref (fn
                             ([x] (if-let [m (and (promise? x) (current))]
                                    (do (promise-wait! m x) (deref0 x))
                                    (deref0 x)))
                             ([x ms v]
                              ;; a timed wait is a wait: deadlock detection needs no clock
                              (if-let [m (and (promise? x) (current))]
                                (do (promise-wait! m x) (deref0 x))
                                (deref0 x ms v))))})))

(defonce ^:private instrumentation-lock (ReentrantLock.))

(defn- stop?
  "The exploration (opts `stop`, its own token, and `deadline-ms`) was asked
   to stop, or its deadline passed."
  [{:keys [stop deadline-ms]}]
  (or (some-> stop deref) (and deadline-ms (> (System/currentTimeMillis) deadline-ms))))

(defn with-instrumentation
  "Calls `(f)` with the yield points and managed primitives installed, over
   the redefinitions `(redefs)` returns (an injected defect, installed
   first, so the instrumentation wraps it). Both maps are built from the
   Var roots under the lock, then installed and removed under it. One at a
   time per JVM: a second caller waits."
  ([f] (with-instrumentation nil f))
  ([redefs f]
   (.lock ^ReentrantLock instrumentation-lock)
   (try (with-redefs-fn (if redefs (redefs) {}) #(with-redefs-fn (instrumentation) f))
        (finally (.unlock ^ReentrantLock instrumentation-lock)))))

(def ^:private lt-monitor
  ;; lifetime's registry monitor: no yield under it
  @#'lt/monitor)

;; ---------------------------------------------------------------------------
;; One run

(defn- abort!
  "Abandons `run`: no thread registers after this; every registered one is
   woken, unwinds at its next acquire or wait yield point, and is joined."
  [run]
  (locking (:reg run) (vreset! (:aborted run) true))
  (doseq [t @(:threads run)] (.release ^Semaphore (:sem t) 4) (LockSupport/unpark (:thread t)))
  (doseq [t @(:threads run)]
    (.join ^Thread (:thread t) 2000))
  (let [alive (filter #(.isAlive ^Thread (:thread %)) @(:threads run))]
    (when (seq alive) (vswap! (:violations run) conj [:leaked-threads (mapv :name alive)]))))

(defn- stacks [run]
  (into {} (for [t @(:threads run) :when (.isAlive ^Thread (:thread t))]
             [(:name t) (mapv str (take 40 (.getStackTrace ^Thread (:thread t))))])))

(declare run-once*)

(defn run-once
  "Runs `scenario` once under `choose`: {:outcome :complete|:deadlock|...,
   :violations [...], :schedule [thread-index ...], :names {index name},
   :trace [[name label] ...], :counts {label n}}.

   scenario: {:setup (fn [] ctx), :threads [(fn [ctx] v) ...],
              :check (fn [ctx results] violations)}; `results` maps a
   main thread's index to [:ok v] or [:threw t].

   A run that makes no step for `stall-ms` is :stuck; one past `max-steps`
   steps is :livelock; one still running when the exploration is stopped
   or its deadline `deadline-ms` passes is :timeout. Each is abandoned:
   its threads unwind at their next acquire or wait yield point and are
   joined. An abandoned run that leaves a thread alive or a gate or mutex
   held taints the JVM: every later run is refused as :explorer-tainted,
   naming the first (`label`)."
  [scenario choose {:keys [labels stall-ms max-steps] :or {stall-ms 10000 max-steps 200000} :as opts}]
  (if-let [t @tainted]
    {:outcome :explorer-tainted :violations [[:explorer-tainted t]] :schedule [] :choices [] :names {}
     :trace [] :reports [] :counts {} :steps 0}
    (run-once* scenario choose opts)))

(defn- taint!
  "After `run`'s teardown: a thread still alive, or a gate or mutex still
   held, taints this JVM (the first such run is named)."
  [run label outcome]
  (let [publish! (fn [t] (compare-and-set! tainted nil t) [[:tainted t]])
        alive (vec (for [t @(:threads run) :when (.isAlive ^Thread (:thread t))] (:name t)))]
    (if (seq alive)
      ;; published at once, before anything a live thread may still write
      (publish! {:scenario label :outcome outcome :alive alive})
      ;; every thread has stopped: its locks no longer change
      (let [held (count (filter #(.isLocked ^ReentrantLock %) (concat @(:gates run) (mutexes run))))]
        (when (pos? held)
          (publish! {:scenario label :outcome outcome :alive [] :held held}))))))

(defn- run-once*
  [scenario choose {:keys [labels stall-ms max-steps label] :or {stall-ms 10000 max-steps 200000} :as opts}]
  (let [run (new-run scenario choose labels)
        outcome (volatile! :interrupted)
        taint (volatile! nil)
        torn (volatile! false)
        ;; once, on every path (an interrupted watchdog or join too): the
        ;; taint is published even when the teardown throws
        teardown! (fn []
                    (when-not @torn
                      (vreset! torn true)
                      (try (abort! run)
                           (finally (vreset! taint (taint! run label @outcome))))))]
    (try
      (vswap! (:monitors run) conj lt-monitor)
      (wake! (spawn! run "s" (fn [] (vreset! (:ctx run) ((:setup scenario)))) false))
      (let [res (loop [last-steps -1 since (System/currentTimeMillis)]
                  (let [o (deref (:outcome run) 200 nil)
                        steps @(:steps run)
                        now (System/currentTimeMillis)]
                    (cond o o
                          (> (long steps) (long max-steps)) {:outcome :livelock :steps steps}
                          (stop? opts) {:outcome :timeout :steps steps}
                          (not= steps last-steps) (recur steps now)
                          (> (- now since) stall-ms)
                          {:outcome :stuck :stacks (stacks run)}
                          :else (recur last-steps since))))
            stuck-stacks (:stacks res)]
        (vreset! outcome (:outcome res))
        (teardown!)
        (let [taint @taint
              results @(:results run)
              checked (when (= :complete (:outcome res))
                        (try (seq ((:check scenario (constantly nil))
                                   (let [c @(:ctx run)] (if (map? c) (assoc c :events @(:events run)) c))
                                   results))
                             (catch Throwable t [[:check-threw t]])))
              threw (for [[i [tag t]] results :when (= :threw tag)
                          :when (not ((:allowed-throw scenario (constantly false)) t))]
                      [:main-threw i t])
              vs (vec (concat (when (#{:deadlock :setup-deadlock :stuck :livelock :timeout} (:outcome res))
                                [(dissoc res :stacks)])
                              @(:violations run) taint threw checked))]
          (cond-> {:outcome (:outcome res)
                   :violations vs
                   :schedule (mapv :c @(:choices run))
                   :choices @(:choices run)
                   :names (into {} (map (juxt :idx :name)) @(:threads run))
                   :trace @(:trace run)
                   :reports @(:reports run)
                   :counts (into {} (:counts run))
                   :steps @(:steps run)}
            stuck-stacks (assoc :stacks stuck-stacks))))
      (finally (teardown!)))))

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

(defn- replay-mismatch
  "The first choice point where `log` (a run's choices) departs from
   `frames` (the choice points a prefix was taken from), or where the run
   ended before the prefix was used up; nil when it replays faithfully."
  [frames log n]
  (or (first (for [i (range (min n (count frames)))
                   :let [f (nth frames i) l (nth log i nil)]
                   :when (not= (select-keys f [:en :cur :at]) (select-keys l [:en :cur :at]))]
               [:nondeterministic-replay i (select-keys f [:en :cur :at]) (select-keys l [:en :cur :at])]))
      (when (< (count log) n) [:replay-prefix-unused n (count log)])))

(defn- pct-chooser
  "PCT (Burckhardt et al.): random distinct priorities, `d`-1 distinct
   change points among the first `k` choice points; the highest-priority
   runnable thread runs."
  [^Random rnd d k]
  (let [prio (volatile! {})
        points (loop [s #{}] (if (>= (count s) (min (dec d) k)) s (recur (conj s (.nextInt rnd (int (max 1 k)))))))
        changes (zipmap (sort points) (range 1 d))]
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
   scratch, checked against the choice points it was derived from. Stops at
   the first failing schedule. Returns {:runs n :exhausted? bool :failure
   summary}."
  [scenario {:keys [bound max-runs deadline-ms mode] :or {bound 2 max-runs 100000 mode :preemption} :as opts}]
  (loop [prefix [] frames [] runs 0 counts {}]
    (let [r (run-once scenario (replay-chooser prefix) opts)
          counts (merge-with + counts (:counts r))
          log (:choices r)
          r (if-let [m (replay-mismatch frames log (count prefix))] (update r :violations conj m) r)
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
            (or (>= (inc runs) max-runs) (stop? opts))
            {:runs (inc runs) :exhausted? false :counts counts}
            :else
            (let [a (alt i)
                  frames (-> (subvec frames 0 (inc i))
                             (update i #(-> % (assoc :c a) (update :tried conj a))))]
              (recur (mapv :c frames) frames (inc runs) counts))))))))

(defn pct
  "`n` PCT runs of `scenario` with priority-change depth `d`, from `seed`.
   The change points range over the longest schedule seen so far. Stops at
   the first failing schedule."
  [scenario {:keys [n d seed deadline-ms] :or {n 1000 d 3 seed 1} :as opts}]
  (let [rnd (Random. (long seed))]
    (loop [i 0 counts {} k (max 1 (count (:choices (run-once scenario (replay-chooser []) opts))))]
      (if (or (= i n) (stop? opts))
        {:runs i :counts counts :complete? (= i n)}
        (let [r (run-once scenario (pct-chooser rnd d k) opts)
              counts (merge-with + counts (:counts r))]
          (if (failed? r)
            {:runs (inc i) :failure (assoc (summary r) :pct {:seed seed :d d :k k :run i}) :counts counts}
            (recur (inc i) counts (max k (count (:choices r))))))))))

(defn replay
  "Replays `schedule` (a failure's :schedule) once; a schedule the run did
   not use up is reported."
  [scenario schedule opts]
  (let [r (run-once scenario (replay-chooser schedule) opts)]
    (summary (cond-> r
               (< (count (:choices r)) (count schedule))
               (update :violations conj [:replay-prefix-unused (count schedule) (count (:choices r))])))))

(defn schedule-str
  "A failure's schedule as thread names, run-length encoded."
  [{:keys [schedule names]}]
  (->> schedule (map names) (partition-by identity)
       (map #(if (= 1 (count %)) (first %) (str (first %) "x" (count %))))
       (clojure.string/join " ")))
