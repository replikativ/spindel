(ns org.replikativ.spindel.missionary-comparison
  "Synchronous JVM/Node reactive graph measurements against Missionary b.46.
   Both graphs use the same source changes and final observed values. Spindel
   retains forkable world state; Missionary's signal graph does not. The
   lifecycle kinds (l0, task-await, task-in-task) pair one-shot tasks with
   m/sp and m/dfv; task-in-task awaits a child task inside a running task
   (no host entry for the child), against m/? of an m/sp inside an m/sp.

   JVM: clojure -M:bench -m org.replikativ.spindel.missionary-comparison
   Node: clojure -M:bench:bench-js && node target/bench/compare.js
   Node configuration uses SPINDEL_COMPARE_{OPS,WARMUP,REPEATS,ENGINES,KINDS}.
   Node reports wall time; use dev/scripts/profile-reactive.cjs for allocation
   attribution, including collected objects. Profiles include setup and warmup.

   Engines: spindel, missionary-cp (m/cp, every kind) and missionary (m/latest,
   fixed-input reactive kinds only).
   The local Missionary checkout can be substituted with :local/root."
  (:require [clojure.string :as str]
            [missionary.core :as m]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.core :as core #?@(:cljs [:include-macros true])]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.impl.engine :as engine])
  #?(:clj (:import [com.sun.management ThreadMXBean]
                   [java.lang.management ManagementFactory])))

(defn- missionary-graph [kind source]
  (let [leaf (fn [] (m/signal (m/latest identity source)))]
    (case kind
      :fanout (mapv (fn [_] (leaf)) (range 100))
      :chain (let [head (leaf)]
               [(reduce (fn [prev _] (m/signal (m/latest inc prev))) head (range 50))])
      :diamond (let [b (m/signal (m/latest #(* 2 %) source))
                     c (m/signal (m/latest #(* 3 %) source))
                     d (m/signal (m/latest + b c))
                     e (m/signal (m/latest #(* 2 %) d))
                     f (m/signal (m/latest #(* 3 %) d))
                     g (m/signal (m/latest + e f))]
                 [d g])
      :fanin (let [children (mapv (fn [_] (leaf)) (range 50))]
               [(m/signal (apply m/latest (fn [& values] (reduce + values)) children))]))))

(defn- missionary-cp-graph [kind source]
  (let [leaf (fn [] (m/signal (m/cp (m/?< source))))]
    (case kind
      :switch-reactive (let [left (m/signal (m/cp (* 2 (m/?< source))))
                             right (m/signal (m/cp (* 3 (m/?< source))))]
                         [(m/signal (m/cp (let [n (m/?< source)]
                                            (m/?< (if (even? n) left right)))))])
      :switch (let [left (m/signal (m/cp 10)) right (m/signal (m/cp 20))]
                [(m/signal (m/cp (let [n (m/?< source)]
                                   (+ n (m/?< (if (even? n) left right))))))])
      :fanout (mapv (fn [_] (leaf)) (range 100))
      :chain [(reduce (fn [prev _] (m/signal (m/cp (inc (m/?< prev)))))
                      (leaf) (range 50))]
      :diamond (let [b (m/signal (m/cp (* 2 (m/?< source))))
                     c (m/signal (m/cp (* 3 (m/?< source))))
                     d (m/signal (m/cp (+ (m/?< b) (m/?< c))))
                     e (m/signal (m/cp (* 2 (m/?< d))))
                     f (m/signal (m/cp (* 3 (m/?< d))))
                     g (m/signal (m/cp (+ (m/?< e) (m/?< f))))]
                 [d g])
      :fanin (let [children (mapv (fn [_] (leaf)) (range 50))]
               [(m/signal (m/cp
                           (loop [remaining children total 0]
                             (if-let [child (first remaining)]
                               (recur (next remaining) (+ total (m/?< child)))
                               total))))]))))

(defn- expected-values [kind n]
  (case kind
    :switch-reactive [(* n (if (even? n) 2 3))]
    :switch [(+ n (if (even? n) 10 20))]
    :fanout (vec (repeat 100 n))
    :chain [(+ n 50)]
    :diamond [(* 5 n) (* 25 n)]
    :fanin [(* 50 n)]
    :child [(* 2 n)]
    :list [(+ n (reduce + (map #(+ % 20) (range 50))))]
    :dom [(let [m (+ 10 (mod n 5))] (+ (* m n) (quot (* m (dec m)) 2)))]
    :deep [(+ n 200) n]
    :deep-release-100 [(+ n 100) n]
    :deep-release-1000 [(+ n 1000) n]))

(declare measure-updates run-missionary-graph)

(defn- spindel-graph [kind source]
  (let [leaf (fn [] (core/spin (iv/get-new (core/track source))))]
    (case kind
      :switch-reactive (let [left (core/spin (* 2 (iv/get-new (core/track source))))
                             right (core/spin (* 3 (iv/get-new (core/track source))))]
                         [(core/spin (let [n (iv/get-new (core/track source))]
                                    (core/await (if (even? n) left right))))])
      :switch (let [left (core/spin 10) right (core/spin 20)]
                [(core/spin (let [n (iv/get-new (core/track source))]
                           (+ n (core/await (if (even? n) left right)))))])
      :fanout (mapv (fn [_] (leaf)) (range 100))
      :chain [(reduce (fn [prev _] (core/spin (inc (core/await prev)))) (leaf) (range 50))]
      :diamond (let [b (core/spin (* 2 (iv/get-new (core/track source))))
                     c (core/spin (* 3 (iv/get-new (core/track source))))
                     d (core/spin (+ (core/await b) (core/await c)))
                     e (core/spin (* 2 (core/await d)))
                     f (core/spin (* 3 (core/await d)))
                     g (core/spin (+ (core/await e) (core/await f)))]
                 [d g])
      :fanin (let [children (mapv (fn [_] (leaf)) (range 50))]
               [(core/spin (loop [children children total 0]
                          (if-let [child (first children)]
                            (recur (next children) (+ total (core/await child)))
                            total)))])
      ;; a computation that creates and awaits a fresh owned child per run
      :child (let [root (core/spin (let [n (iv/get-new (core/track source))
                                      child (core/spin (* 2 n))]
                                  (core/await child)))]
               [root])
      ;; Rule R cost workloads (engine only, spec §10.10). list: a parent that
      ;; reads the source first, then awaits 50 subtree heads (20-deep chains),
      ;; so each update cuts and re-awaits 50 edges
      :list (let [kids (mapv (fn [i] (reduce (fn [prev _] (core/spin (inc (core/await prev))))
                                             (core/spin i) (range 20)))
                             (range 50))]
              [(core/spin (let [t (iv/get-new (core/track source))]
                            (loop [ks kids total t]
                              (if-let [k (first ks)]
                                (recur (next ks) (+ total (core/await k)))
                                total))))])
      ;; dom: a component creates 10-14 children that read its value (each
      ;; child awaits its creator: retention cycles); a renderer created
      ;; beside it awaits them all. The child count changes with the source,
      ;; so updates release and create children: genuine losses
      :dom (let [self (volatile! nil)
                 parent (core/spin (let [n (iv/get-new (core/track source))]
                                     {:n n
                                      :kids (loop [i 0 out []]
                                              (if (< i (+ 10 (mod n 5)))
                                                (recur (inc i) (conj out (core/with-key i (core/spin (+ i (:n (core/await @self)))))))
                                                out))}))
                 _ (vreset! self parent)
                 render (core/spin (let [{:keys [kids]} (core/await parent)]
                                     (loop [ks kids total 0]
                                       (if-let [k (first ks)]
                                         (recur (next ks) (+ total (core/await k)))
                                         total))))]
             [render])
      ;; deep: B, the base of a 200-deep chain observed at its top only, is
      ;; awaited by P on even sources and dropped on odd ones: each drop leaves
      ;; B's only root path the whole chain
      :deep (let [b (core/spin (iv/get-new (core/track source)))
                  top (reduce (fn [prev _] (core/spin (inc (core/await prev)))) b (range 200))
                  p (core/spin (let [x (iv/get-new (core/track source))]
                                 (if (even? x) (core/await b) x)))]
              [top p])
      ;; deep-release: the same chain (100 or 1000 deep) observed at its top
      ;; only; on even sources P creates X, which awaits B, and awaits X; on
      ;; odd ones X is released at count 0 (a Rule R round whose forward walk
      ;; searches B back up the chain)
      (:deep-release-100 :deep-release-1000)
      (let [depth (if (= kind :deep-release-100) 100 1000)
            b (core/spin (iv/get-new (core/track source)))
            top (reduce (fn [prev _] (core/spin (inc (core/await prev)))) b (range depth))
            p (core/spin (let [x (iv/get-new (core/track source))]
                           (if (even? x) (core/await (core/spin (core/await b))) x)))]
        [top p]))))

(declare setting)

(def ^:private profile-label (atom "run"))

(defn- verify-rows?
  "Cleanup verification pass: worlds keep a row registry (diagnostics
   census). Slower, so never combined with timing."
  []
  (= "1" (setting "spindel.compare.verify-rows" "SPINDEL_COMPARE_VERIFY_ROWS" "0")))

(defn- slice-option
  "SPINDEL_COMPARE_SLICE_MS=none disables the H2 time slice (default 5 ms on
   JS). A profiled Node run can pause longer than one slice; the rest of the
   turn then continues in a later macrotask, after this synchronous harness
   has checked the deliveries. Allocation passes use none; timing runs keep
   the default."
  []
  (case (setting "spindel.compare.slice-ms" "SPINDEL_COMPARE_SLICE_MS" "default")
    "default" {}
    "none" {:slice-ms 0}))

(defn- spindel-world []
  (core/world (merge (slice-option) (when (verify-rows?) {:verify-rows? true}))))

(defn- settle-census
  "Census after forcing weak-handle drops (JVM) and letting the world
   process them."
  [w]
  #?(:clj (do (dotimes [_ 3] (System/gc) (Thread/sleep 20))
              (core/host-call! w (fn [] nil))
              (Thread/sleep 20)
              (core/host-call! w (fn [] nil)))
     :cljs (when-let [gc (aget js/globalThis "gc")] (gc)))
  (let [c (diag/census w)]
    {:rows (reduce + (vals (:rows-by-kind c))) :rows-by-kind (:rows-by-kind c)
     :worlds (:worlds c) :runs (:runs c) :pins (:pins c)}))

(defn- spindel-release!
  "Release `w`; in the verification pass report rows left after release."
  [w]
  (let [_ (core/release-world! w)
        left #(when-let [m (:rows-by-kind (diag/census w))] (dec (reduce + 0 (vals m))))]
    (when (verify-rows?)
      #?(:clj (do (dotimes [_ 3] (System/gc) (Thread/sleep 20)))
         ;; JS: release work continues in later macrotasks (H2 budget and
         ;; slice); poll, bounded at 10 s, until no row is left
         :cljs (let [label @profile-label
                     t0 (js/performance.now)
                     turns (volatile! 0)]
                 (letfn [(poll []
                           (vswap! turns inc)
                           (let [n (left) ms (- (js/performance.now) t0)]
                             (if (or (zero? n) (> ms 10000))
                               (prn {:label label :platform :node :rows-left-after-drain n
                                     :drain-ms ms :macrotasks @turns})
                               (do (when-let [gc (aget js/globalThis "gc")] (when (zero? (mod @turns 100)) (gc)))
                                   (js/setImmediate poll)))))]
                   (js/setImmediate poll))))
      {:rows-left (left)})))

(defn- run-spindel [kind n warmup]
  (let [w (spindel-world)]
    (core/with-world w
      (let [source (core/signal w 0)
            roots (spindel-graph kind source)
            values (mapv (fn [_] (volatile! nil)) roots)
            counts (mapv (fn [_] (volatile! 0)) roots)
            failure (volatile! nil)
            cancels (mapv (fn [root value seen]
                            (core/observe! root (fn [v err?] (if err? (vreset! failure v) (do (vreset! value v) (vswap! seen inc))))))
                          roots values counts)
            input (volatile! 0)
            census (volatile! nil)
            measurement (measure-updates #(core/write! source (vswap! input inc)) warmup n
                                         (when (verify-rows?) #(vreset! census (settle-census w))))
            observed (mapv deref values)
            seen (mapv deref counts)
            expected (expected-values kind (+ n warmup))]
        ;; a 1000-deep chain outlasts one turn's budget: later writes
        ;; coalesce into an update still in flight (fewer deliveries)
        (when-not (and (nil? @failure) (= expected observed)
                       (or (= kind :deep-release-1000)
                           (= (vec (repeat (count roots) (inc (+ n warmup)))) seen)))
          (throw (ex-info "spindel result mismatch"
                          {:kind kind :expected expected :observed observed :seen seen :error @failure})))
        (let [result (cond-> (assoc measurement :checksum (hash observed) :deliveries (reduce + seen))
                       (verify-rows?) (assoc :census-warm @census :census-measured (settle-census w)))]
          (doseq [c cancels] (c))
          (merge result (spindel-release! w)))))))

(defn- missionary-child-graph [kind source]
  (case kind
    :child [(m/signal (m/cp (let [n (m/?< source)] (m/?< (m/signal (m/cp (* 2 n)))))))]))

(defn- measure-updates
  "Times n updates after warmup completed ones. `settle!` (optional) runs
   inside the timed window after the last update, for engines that may
   finish work after the update call returns. `after-warmup!` (optional, not
   timed) runs between warmup and the measured window. JVM allocation counts
   the caller thread and all JVM threads. On Node, when
   dev/scripts/profile-reactive.cjs installed `__spindelProfile`, heap
   sampling starts and stops inside the warmed measured window."
  ([update! warmup n] (measure-updates update! warmup n nil nil))
  ([update! warmup n after-warmup!] (measure-updates update! warmup n after-warmup! nil))
  ([update! warmup n after-warmup! settle!]
   (dotimes [_ warmup] (update!))
   (when after-warmup! (after-warmup!))
   #?(:clj
      (let [^ThreadMXBean bean (ManagementFactory/getThreadMXBean)
            tid (.getId (Thread/currentThread))
            before-all (.getTotalThreadAllocatedBytes bean)
            before-bytes (.getThreadAllocatedBytes bean tid)
            start (System/nanoTime)]
        (dotimes [_ n] (update!))
        (when settle! (settle!))
        (let [end (System/nanoTime)
              after-bytes (.getThreadAllocatedBytes bean tid)
              after-all (.getTotalThreadAllocatedBytes bean)]
          {:ns-per-update (/ (double (- end start)) n)
           :bytes-per-update (/ (double (- after-bytes before-bytes)) n)
           :all-thread-bytes-per-update (/ (double (- after-all before-all)) n)}))
      :cljs
      (let [profiler (aget js/globalThis "__spindelProfile")
            _ (when profiler (js-invoke profiler "start" @profile-label))
            start (js/performance.now)]
        (dotimes [_ n] (update!))
        (when settle! (settle!))
        (let [elapsed (- (js/performance.now) start)
              sample (when profiler (js-invoke profiler "stop" @profile-label))]
          (cond-> {:ns-per-update (/ (* 1000000 elapsed) n)}
            sample (assoc :sampled-bytes-per-update (/ (aget sample "bytes") n)
                          :samples (aget sample "samples")
                          :sampling-interval (aget sample "interval")
                          :collected-objects-included (aget sample "collected")
                          :profile-file (aget sample "file"))))))))

(defn- observe! [flow]
  (let [last-value (volatile! nil)
        seen (volatile! 0)
        failure (volatile! nil)
        terminated (volatile! false)
        task (m/reduce (fn [_ value]
                         (vreset! last-value value)
                         (vswap! seen inc)
                         nil)
                       nil flow)
        cancel (task (fn [_] (vreset! terminated true))
                     (fn [error] (vreset! failure error) (vreset! terminated true)))]
    {:last-value last-value :seen seen :failure failure :cancel cancel :terminated terminated}))

(defn- run-missionary-graph [build kind n warmup]
  (let [source-atom (atom 0)
        source (m/signal (m/watch source-atom))
        roots (build kind source)
        observers (mapv observe! roots)
        result (let [measurement (measure-updates #(swap! source-atom inc) warmup n)
                     observed (mapv (comp deref :last-value) observers)
                     expected (expected-values kind (+ n warmup))
                     seen (mapv (comp deref :seen) observers)]
                 (when-not (and (= expected observed)
                                (= (vec (repeat (count roots) (inc (+ n warmup)))) seen))
                   (doseq [{:keys [cancel]} observers] (cancel))
                   (throw (ex-info "Missionary result mismatch"
                                   {:kind kind :expected expected :observed observed :seen seen})))
                 (assoc measurement :checksum (hash observed) :deliveries (reduce + seen)))]
    (doseq [{:keys [cancel]} observers] (cancel))
    ;; cleanup: the source atom has no watch left (the graph is detached).
    ;; Whether each observing reduce terminated is reported, not required:
    ;; a cancelled subscriber of a derived m/signal does not terminate
    ;; synchronously in b.46.
    (let [terminated (count (filter (comp deref :terminated) observers))
          watches (count #?(:clj (.getWatches ^clojure.lang.IRef source-atom) :cljs (.-watches source-atom)))]
      (when-not (zero? watches)
        (throw (ex-info "Missionary cleanup incomplete" {:kind kind :terminated terminated :watches watches})))
      (assoc result :cleanup {:terminated-observers terminated :observers (count observers) :watches watches}))))

(defn- run-missionary [kind n warmup]
  (run-missionary-graph missionary-graph kind n warmup))
(defn- run-missionary-cp [kind n warmup]
  (run-missionary-graph missionary-cp-graph kind n warmup))

(defn- run-spindel-lifecycle [kind n warmup]
  (let [w (spindel-world)
        last-value (volatile! nil)
        seen (volatile! 0)
        input (volatile! 0)
        ok (fn [x] (vreset! last-value x) (vswap! seen inc))
        fail (fn [e] (throw e))
        step! (case kind
                :l0 (fn [] (let [i (vswap! input inc)] (core/value-async (core/task i) (fn [v err?] (if err? (fail v) (ok v))))))
                :task-await (fn [] (let [i (vswap! input inc)
                                         d (core/deferred w)
                                         t (core/task (inc (core/await d)))]
                                     (core/value-async t (fn [v err?] (if err? (fail v) (ok v))))
                                     (core/deliver! d i)))
                :task-in-task (fn [] (let [i (vswap! input inc)]
                                       (core/value-async (core/task (inc (core/await (core/task i))))
                                                         (fn [v err?] (if err? (fail v) (ok v)))))))
        census (volatile! nil)
        ;; *world* is bound once, outside the measured loop (missionary has no
        ;; ambient context to bind). The world barrier is inside the timed
        ;; window: every measured item has been processed when it stops.
        measurement (core/with-world w
                      (measure-updates step! warmup n
                                       (when (verify-rows?) #(vreset! census (settle-census w)))
                                       #?(:clj #(core/host-call! w (fn [] nil)) :cljs nil)))]
    (when-not (and (= (cond-> (+ n warmup) (#{:task-await :task-in-task} kind) inc) @last-value)
                   (= (+ n warmup) @seen))
      (throw (ex-info "spindel lifecycle mismatch" {:kind kind :observed @last-value :seen @seen})))
    (merge (cond-> (assoc measurement :checksum (hash @last-value) :deliveries @seen)
             (verify-rows?) (assoc :census-warm @census :census-measured (settle-census w)))
           #?(:clj (spindel-release! w)
              :cljs (if (verify-rows?)
                      ;; JS weak finalizers (T19) only run after the
                      ;; synchronous benchmark returns: re-take the census
                      ;; after collection and two timer turns, then release.
                      (let [gc (aget js/globalThis "gc")]
                        (when gc (gc))
                        (js/setTimeout
                         (fn []
                           (when gc (gc))
                           (js/setTimeout
                            (fn [] (prn (merge {:kind kind :implementation :spindel :platform :node
                                                :census-after-finalizers (settle-census w)}
                                               (spindel-release! w))))
                            50))
                         50)
                        {:release :deferred})
                      (spindel-release! w))))))

(defn- run-missionary-lifecycle [kind n warmup]
  (let [last-value (volatile! nil)
        seen (volatile! 0)
        input (volatile! 0)
        ok (fn [x] (vreset! last-value x) (vswap! seen inc))
        fail (fn [e] (throw e))
        step! (case kind
                :l0 (fn [] (let [i (vswap! input inc)] ((m/sp i) ok fail)))
                :task-await (fn [] (let [i (vswap! input inc)
                                         d (m/dfv)]
                                     ((m/sp (inc (m/? d))) ok fail)
                                     (d i)))
                :task-in-task (fn [] (let [i (vswap! input inc)]
                                       ((m/sp (inc (m/? (m/sp i)))) ok fail))))
        measurement (measure-updates step! warmup n)]
    (when-not (and (= (cond-> (+ n warmup) (#{:task-await :task-in-task} kind) inc) @last-value)
                   (= (+ n warmup) @seen))
      (throw (ex-info "missionary lifecycle mismatch" {:kind kind :observed @last-value :seen @seen})))
    (assoc measurement :checksum (hash @last-value) :deliveries @seen)))

;; Fork / savepoint resume (quickbench particle probe). Spindel: a task parks on a
;; savepoint; each update instantiates a fresh frozen fork of its basis,
;; activates it with the input, reads the resumed result in the fork and
;; releases (retires) the fork. Missionary has no forkable world: the paired
;; arm keeps the branch state as an explicit immutable value derived from the
;; basis, and the equivalent suspended computation is an m/sp parked on an
;; m/dfv, resumed by delivering the input. Both arms check each branch's
;; result, that the basis is unchanged (isolation) and that the parent's
;; suspended run is still pending.

(def ^:private particle-basis {:site :choose :payload nil :weights (vec (range 16))})

(defn- run-spindel-particle [n warmup]
  (let [w (spindel-world)
        pub (volatile! nil)]
    (core/install-handlers! w {:choose (fn [p] (vreset! pub p))})
    (core/with-world w
      (let [t (core/task (inc (core/savepoint :choose nil)))
            _ #?(:clj (core/host-call! w (fn [] nil)) :cljs nil)
            p (or @pub (throw (ex-info "spindel particle: no publication" {})))
            input (volatile! 0)
            seen (volatile! 0)
            bad (volatile! nil)
            step! (fn []
                    (let [i (vswap! input inc)
                          before @seen
                          c (core/instantiate p)]
                      (core/activate! c i)
                      (core/value-async (core/in-world c t)
                                      (fn [v err?]
                                        (if (and (not err?) (= v (inc i)))
                                          (vswap! seen inc)
                                          (vreset! bad [i v err?]))))
                      (when-not (== (inc before) @seen)
                        (vreset! bad (or @bad [i :not-delivered-before-release])))
                      (core/release-world! c)))
            census (volatile! nil)
            measurement (measure-updates step! warmup n
                                         (when (verify-rows?) #(vreset! census (settle-census w))))
            parent-pending (= :pending (engine/publication-phase p))
            parent-result (volatile! ::none)
            unawait (core/value-async t (fn [v _] (vreset! parent-result v)))]
        (unawait)
        (when-not (and (nil? @bad) (= (+ n warmup) @seen) parent-pending (= ::none @parent-result))
          (throw (ex-info "spindel particle mismatch" {:bad @bad :seen @seen :parent-pending parent-pending
                                                  :parent-result @parent-result})))
        (let [result (cond-> (assoc measurement :checksum (hash @input) :deliveries @seen
                                    :isolation {:parent-pending parent-pending})
                       (verify-rows?) (assoc :census-warm @census :census-measured (settle-census w)))]
          (core/dispose! p)
          (merge result (spindel-release! w)))))))

(defn- run-missionary-particle [n warmup]
  (let [basis particle-basis
        input (volatile! 0)
        seen (volatile! 0)
        bad (volatile! nil)
        parent (m/dfv)
        parent-result (volatile! ::none)
        cancel-parent ((m/sp (inc (m/? parent))) #(vreset! parent-result %) #(vreset! parent-result %))
        step! (fn []
                (let [i (vswap! input inc)
                      before @seen
                      branch (assoc basis :choice i)    ; explicit immutable branch state
                      d (m/dfv)]
                  ;; the suspended computation, resumed with the branch's choice
                  ((m/sp (inc (m/? d)))
                   (fn [v] (if (= v (inc i)) (vswap! seen inc) (vreset! bad [i v])))
                   (fn [e] (vreset! bad [i e])))
                  (d (:choice branch))
                  (when-not (== (inc before) @seen)
                    (vreset! bad (or @bad [i :not-delivered])))))
        measurement (measure-updates step! warmup n)
        isolated (identical? basis particle-basis)
        parent-pending (= ::none @parent-result)]
    (cancel-parent)
    (when-not (and (nil? @bad) (= (+ n warmup) @seen) isolated parent-pending)
      (throw (ex-info "missionary particle mismatch" {:bad @bad :seen @seen :isolated isolated
                                                      :parent-pending parent-pending})))
    (assoc measurement :checksum (hash @input) :deliveries @seen
           :isolation {:parent-pending parent-pending})))

(defn run-case!
  "Run one matched graph, verifying final values and delivery counts."
  [implementation kind n warmup]
  (when (and (#{:switch :switch-reactive} kind) (= implementation :missionary))
    (throw (ex-info "Dynamic dependency switching requires missionary-cp; latest has a fixed input graph"
                    {:kind kind :implementation implementation})))
  (cond
    (= kind :particle)
    ((case implementation :spindel run-spindel-particle :missionary-cp run-missionary-particle) n warmup)
    (#{:l0 :task-await :task-in-task} kind)
    ((case implementation :spindel run-spindel-lifecycle :missionary-cp run-missionary-lifecycle) kind n warmup)
    (#{:list :dom :deep :deep-release-100 :deep-release-1000} kind)
    (if (= implementation :spindel)
      (run-spindel kind n warmup)
      (throw (ex-info "Rule R cost workloads run on the engine only" {:kind kind :implementation implementation})))
    (= kind :child)
    ((case implementation
       :spindel run-spindel
       :missionary-cp (fn [kind n warmup] (run-missionary-graph missionary-child-graph kind n warmup))) kind n warmup)
    :else
    ((case implementation
       :spindel run-spindel
       :missionary-cp run-missionary-cp
       :missionary run-missionary) kind n warmup)))

(defn- setting [property environment fallback]
  #?(:clj (System/getProperty property fallback)
     :cljs (or (aget (.-env js/process) environment) fallback)))

(defn -main [& _]
  (let [parse #?(:clj #(Long/parseLong %) :cljs #(js/parseInt % 10))
        n (parse (setting "spindel.compare.ops" "SPINDEL_COMPARE_OPS" "10000"))
        warmup (parse (setting "spindel.compare.warmup" "SPINDEL_COMPARE_WARMUP" "10000"))
        repeats (parse (setting "spindel.compare.repeats" "SPINDEL_COMPARE_REPEATS" "3"))
        ;; one process per trial: the trial index (offset) fixes AB/BA order
        offset (parse (setting "spindel.compare.trial-offset" "SPINDEL_COMPARE_TRIAL_OFFSET" "0"))
        implementations (mapv keyword (str/split (setting "spindel.compare.engines" "SPINDEL_COMPARE_ENGINES"
                                                          "spindel,missionary-cp") #","))
        kinds (mapv keyword (str/split (setting "spindel.compare.kinds" "SPINDEL_COMPARE_KINDS"
                                                "fanout,chain,diamond,fanin") #","))]
    #?(:clj (let [^ThreadMXBean bean (ManagementFactory/getThreadMXBean)]
              (.setThreadAllocatedMemoryEnabled bean true)))
    (when (and (some #{:l0 :task-await :task-in-task} kinds) (some #{:missionary} implementations))
      (throw (ex-info "Lifecycle kinds pair spindel with missionary-cp"
                      {:kinds kinds :engines implementations})))
    (doseq [kind kinds trial (map #(+ offset %) (range repeats))
            implementation (if (even? trial) implementations (reverse implementations))]
      (reset! profile-label (str (name kind) "-" (name implementation) "-t" trial))
      (prn (merge {:kind kind :implementation implementation :trial trial
                   :platform #?(:clj :jvm :cljs :node) :operations n :warmup warmup
                   :verify-rows? (verify-rows?)
                   :profiled? (= "1" (setting "spindel.compare.profiled" "SPINDEL_COMPARE_PROFILED" "0"))}
                  (run-case! implementation kind n warmup)))
      #?(:clj (flush)))
    #?(:clj (shutdown-agents))))

#?(:cljs (set! *main-cli-fn* -main))
