(ns org.replikativ.spindel.missionary-comparison
  "Synchronous JVM/Node reactive graph measurements against Missionary b.46.
   Both graphs use the same source changes and final observed values. Spindel
   retains forkable runtime state; Missionary's signal graph does not. The L0
   task comparison is a lower-bound lifecycle reference, not equivalent caching.

   JVM: clojure -M:bench -m org.replikativ.spindel.missionary-comparison
   Node: clojure -M:bench:bench-js && node target/bench/compare.js
   Node configuration uses SPINDEL_COMPARE_{OPS,WARMUP,REPEATS,ENGINES,KINDS}.
   Node reports wall time; use dev/scripts/profile-reactive.cjs for allocation
   attribution, including collected objects. Profiles include setup and warmup.

   Use -J-Dspindel.compare.kinds=fanout,chain,diamond,fanin to omit L0.
   With those reactive kinds, compare the experimental bridge and standing
   observers using -J-Dspindel.compare.engines=kernel-cells,spindel-observed,missionary.
   Kernel measurements disable model diagnostics.
   `owned-public` uses the native public Signal/Spin APIs and context defaults;
   `compact` retains the lower-level experimental entry points for comparison.
   The local Missionary checkout can be substituted with :local/root."
  (:refer-clojure :exclude [await])
  (:require [clojure.string :as str]
            [is.simm.partial-cps.async :as cps]
            [missionary.core :as m]
            [org.replikativ.spindel.effects.await :refer [await]]
            [org.replikativ.spindel.effects.track :refer [track]]
            [org.replikativ.spindel.engine.context :as ctx]
            [org.replikativ.spindel.engine.core :as ec]
            [org.replikativ.spindel.engine.executor :as ex]
            [org.replikativ.spindel.kernel-runtime :as k #?@(:cljs [:include-macros true])]
            [org.replikativ.spindel.engine.impl.owned :as c #?@(:cljs [:include-macros true])]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.signal :as sig]
            [org.replikativ.spindel.spin.cps :refer [spin]]
            [org.replikativ.spindel.v2.core :as v2 #?@(:cljs [:include-macros true])]
            [org.replikativ.spindel.v2.diagnostics :as diag])
  #?(:clj (:import [com.sun.management ThreadMXBean]
                   [java.lang.management ManagementFactory])))

(defn- spindel-graph [kind source]
  (case kind
    :switch-reactive (let [left (spin (* 2 (iv/get-new (track source))))
                           right (spin (* 3 (iv/get-new (track source))))]
                       [(spin (let [n (iv/get-new (track source))]
                                (await (if (even? n) left right))))])
    :switch (let [left (spin 10) right (spin 20)]
              [(spin (let [n (iv/get-new (track source))]
                       (+ n (await (if (even? n) left right)))))])
    :fanout (mapv (fn [_] (spin (iv/get-new (track source)))) (range 100))
    :chain (let [head (spin (iv/get-new (track source)))]
             [(reduce (fn [prev _] (spin (inc (await prev)))) head (range 50))])
    :diamond (let [b (spin (* 2 (iv/get-new (track source))))
                   c (spin (* 3 (iv/get-new (track source))))
                   d (spin (+ (await b) (await c)))
                   e (spin (* 2 (await d)))
                   f (spin (* 3 (await d)))
                   g (spin (+ (await e) (await f)))]
               [d g])
    :fanin (let [children (mapv (fn [_] (spin (iv/get-new (track source)))) (range 50))]
             [(spin (loop [children children total 0]
                      (if-let [child (first children)]
                        (recur (next children) (+ total (await child)))
                        total)))])))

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
    :child [(* 2 n)]))

(defn- kernel-graph [rt kind source]
  (let [leaf (fn [id] (k/kspin rt id (iv/get-new (k/track source))))]
    (case kind
      :switch-reactive (let [left (k/kspin rt :left (* 2 (iv/get-new (k/track source))))
                             right (k/kspin rt :right (* 3 (iv/get-new (k/track source))))]
                         [(k/kspin rt :root (let [n (iv/get-new (k/track source))]
                                              (k/await (if (even? n) left right))))])
      :switch (let [left (k/kspin rt :left 10) right (k/kspin rt :right 20)]
                [(k/kspin rt :root (let [n (iv/get-new (k/track source))]
                                     (+ n (k/await (if (even? n) left right)))))])
      :fanout (mapv #(leaf [:leaf %]) (range 100))
      :chain [(reduce (fn [prev i] (k/kspin rt [:chain i] (inc (k/await prev))))
                      (leaf :head) (range 50))]
      :diamond (let [b (k/kspin rt :b (* 2 (iv/get-new (k/track source))))
                     c (k/kspin rt :c (* 3 (iv/get-new (k/track source))))
                     d (k/kspin rt :d (+ (k/await b) (k/await c)))
                     e (k/kspin rt :e (* 2 (k/await d)))
                     f (k/kspin rt :f (* 3 (k/await d)))
                     g (k/kspin rt :g (+ (k/await e) (k/await f)))]
                 [d g])
      :fanin (let [children (mapv #(leaf [:leaf %]) (range 50))]
               [(k/kspin rt :root
                         (loop [children children total 0]
                           (if-let [child (first children)]
                             (recur (next children) (+ total (k/await child)))
                             total)))]))))

(defn- compact-graph [rt kind source]
  (let [leaf (fn [id] (c/cspin rt id (iv/get-new (c/track source))))]
    (case kind
      :switch-reactive (let [left (c/cspin rt :left (* 2 (iv/get-new (c/track source))))
                             right (c/cspin rt :right (* 3 (iv/get-new (c/track source))))]
                         [(c/cspin rt :root (let [n (iv/get-new (c/track source))]
                                              (c/await (if (even? n) left right))))])
      :switch (let [left (c/cspin rt :left 10) right (c/cspin rt :right 20)]
                [(c/cspin rt :root (let [n (iv/get-new (c/track source))]
                                     (+ n (c/await (if (even? n) left right)))))])
      :fanout (mapv #(leaf [:leaf %]) (range 100))
      :chain [(reduce (fn [prev i] (c/cspin rt [:chain i] (inc (c/await prev))))
                      (leaf :head) (range 50))]
      :diamond (let [b (c/cspin rt :b (* 2 (iv/get-new (c/track source))))
                     c (c/cspin rt :c (* 3 (iv/get-new (c/track source))))
                     d (c/cspin rt :d (+ (c/await b) (c/await c)))
                     e (c/cspin rt :e (* 2 (c/await d)))
                     f (c/cspin rt :f (* 3 (c/await d)))
                     g (c/cspin rt :g (+ (c/await e) (c/await f)))]
                 [d g])
      :fanin (let [children (mapv #(leaf [:leaf %]) (range 50))]
               [(c/cspin rt :root
                         (loop [children children total 0]
                           (if-let [child (first children)]
                             (recur (next children) (+ total (c/await child)))
                             total)))]))))


(declare measure-updates run-missionary-graph)

(defn- v2-graph [kind source]
  (let [leaf (fn [] (v2/spin (iv/get-new (v2/track source))))]
    (case kind
      :switch-reactive (let [left (v2/spin (* 2 (iv/get-new (v2/track source))))
                             right (v2/spin (* 3 (iv/get-new (v2/track source))))]
                         [(v2/spin (let [n (iv/get-new (v2/track source))]
                                    (v2/await (if (even? n) left right))))])
      :switch (let [left (v2/spin 10) right (v2/spin 20)]
                [(v2/spin (let [n (iv/get-new (v2/track source))]
                           (+ n (v2/await (if (even? n) left right)))))])
      :fanout (mapv (fn [_] (leaf)) (range 100))
      :chain [(reduce (fn [prev _] (v2/spin (inc (v2/await prev)))) (leaf) (range 50))]
      :diamond (let [b (v2/spin (* 2 (iv/get-new (v2/track source))))
                     c (v2/spin (* 3 (iv/get-new (v2/track source))))
                     d (v2/spin (+ (v2/await b) (v2/await c)))
                     e (v2/spin (* 2 (v2/await d)))
                     f (v2/spin (* 3 (v2/await d)))
                     g (v2/spin (+ (v2/await e) (v2/await f)))]
                 [d g])
      :fanin (let [children (mapv (fn [_] (leaf)) (range 50))]
               [(v2/spin (loop [children children total 0]
                          (if-let [child (first children)]
                            (recur (next children) (+ total (v2/await child)))
                            total)))])
      ;; a computation that creates and awaits a fresh owned child per run
      :child (let [root (v2/spin (let [n (iv/get-new (v2/track source))
                                      child (v2/spin (* 2 n))]
                                  (v2/await child)))]
               [root]))))

(declare setting)

(def ^:private profile-label (atom "run"))

(defn- verify-rows?
  "Cleanup verification pass: v2 worlds keep a row registry (diagnostics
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
    "none" {:slice-ms nil}))

(defn- v2-world []
  (v2/world (merge (slice-option) (when (verify-rows?) {:verify-rows? true}))))

(defn- settle-census
  "Census after forcing weak-handle drops (JVM) and letting the world
   process them."
  [w]
  #?(:clj (do (dotimes [_ 3] (System/gc) (Thread/sleep 20))
              (v2/call-in! w (fn [] nil))
              (Thread/sleep 20)
              (v2/call-in! w (fn [] nil)))
     :cljs (when-let [gc (aget js/globalThis "gc")] (gc)))
  (let [c (diag/census w)]
    {:rows (reduce + (vals (:rows-by-kind c))) :rows-by-kind (:rows-by-kind c)
     :worlds (:worlds c) :runs (:runs c) :pins (:pins c)}))

(defn- v2-release!
  "Release `w`; in the verification pass report rows left after release."
  [w]
  (let [left (v2/release-world! w)]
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

(defn- run-v2 [kind n warmup]
  (let [w (v2-world)]
    (binding [v2/*world* w]
      (let [source (v2/signal w 0)
            roots (v2-graph kind source)
            values (mapv (fn [_] (volatile! nil)) roots)
            counts (mapv (fn [_] (volatile! 0)) roots)
            failure (volatile! nil)
            cancels (mapv (fn [root value seen]
                            (v2/observe! root (fn [v err?] (if err? (vreset! failure v) (do (vreset! value v) (vswap! seen inc))))))
                          roots values counts)
            input (volatile! 0)
            census (volatile! nil)
            measurement (measure-updates #(v2/write! source (vswap! input inc)) warmup n
                                         (when (verify-rows?) #(vreset! census (settle-census w))))
            observed (mapv deref values)
            seen (mapv deref counts)
            expected (expected-values kind (+ n warmup))]
        (when-not (and (nil? @failure) (= expected observed)
                       (= (vec (repeat (count roots) (inc (+ n warmup)))) seen))
          (throw (ex-info "v2 result mismatch"
                          {:kind kind :expected expected :observed observed :seen seen :error @failure})))
        (let [result (cond-> (assoc measurement :checksum (hash observed) :deliveries (reduce + seen))
                       (verify-rows?) (assoc :census-warm @census :census-measured (settle-census w)))]
          (doseq [c cancels] (c))
          (merge result (v2-release! w)))))))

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

(defn- run-spindel [kind n warmup]
  (let [rt (ctx/create-execution-context :executor (ex/synchronous-executor))]
    (try
      (binding [ec/*execution-context* rt cps/*in-trampoline* false]
        (let [source (sig/signal 0)
              roots (spindel-graph kind source)]
          (doseq [s roots] @s)
          (let [measurement (measure-updates #(swap! source inc) warmup n)
                observed (mapv deref roots)
                expected (expected-values kind (+ n warmup))]
            (when-not (= expected observed)
              (throw (ex-info "Spindel result mismatch" {:kind kind :expected expected :observed observed})))
            measurement)))
      (finally (ctx/close-context! rt)))))

(defn- run-spindel-observed [kind n warmup]
  (let [rt (ctx/create-execution-context :executor (ex/synchronous-executor))]
    (try
      (binding [ec/*execution-context* rt cps/*in-trampoline* false]
        (let [source (sig/signal 0)
              roots (spindel-graph kind source)
              values (mapv (fn [_] (volatile! nil)) roots)
              counts (mapv (fn [_] (volatile! 0)) roots)
              failure (volatile! nil)]
          (doseq [[root value seen] (map vector roots values counts)]
            (root #(do (vreset! value %) (vswap! seen inc)) #(vreset! failure %)))
          (let [measurement (measure-updates #(swap! source inc) warmup n)
                observed (mapv deref values)
                seen (mapv deref counts)
                expected (expected-values kind (+ n warmup))]
            (when-not (and (nil? @failure) (= expected observed)
                           (= (vec (repeat (count roots) (inc (+ n warmup)))) seen))
              (throw (ex-info "Observed Spindel result mismatch"
                              {:kind kind :expected expected :observed observed :seen seen :error @failure})))
            #?(:clj (java.lang.ref.Reference/reachabilityFence roots))
            measurement)))
      (finally (ctx/close-context! rt)))))

(defn- run-owned-public [kind n warmup]
  (let [rt (ctx/create-execution-context {:engine :owned :audit? false})]
    (binding [ec/*execution-context* rt cps/*in-trampoline* false]
      (let [source (sig/signal 0)
            roots (spindel-graph kind source)
            values (mapv (fn [_] (volatile! nil)) roots)
            counts (mapv (fn [_] (volatile! 0)) roots)
            failure (volatile! nil)]
        (try
          (doseq [[root value seen] (map vector roots values counts)]
            (root #(do (vreset! value %) (vswap! seen inc)) #(vreset! failure %)))
          (let [measurement (measure-updates #(swap! source inc) warmup n)
                observed (mapv deref values)
                seen (mapv deref counts)
                expected (expected-values kind (+ n warmup))]
            (when-not (and (nil? @failure) (= expected observed)
                           (= (vec (repeat (count roots) (inc (+ n warmup)))) seen))
              (throw (ex-info "Native public Spindel result mismatch"
                              {:kind kind :expected expected :observed observed :seen seen :error @failure})))
            #?(:clj (java.lang.ref.Reference/reachabilityFence roots))
            measurement)
          ;; Teardown is outside the measured source updates.
          (finally (ctx/release-context! rt)))))))

(defn- run-kernel
  ([kind n warmup] (run-kernel kind n warmup {}))
  ([kind n warmup options]
   (let [rt (k/runtime (merge {:diagnostics? false} options))
         source (k/signal rt :source 0)
         roots (kernel-graph rt kind source)
         values (mapv (fn [_] (volatile! nil)) roots)
         counts (mapv (fn [_] (volatile! 0)) roots)
         cancellations (mapv (fn [root value seen]
                               (k/observe! rt root
                                           #(do (vreset! value %) (vswap! seen inc))
                                           #(throw %))) roots values counts)
         input (volatile! 0)]
     (try
       (let [measurement (measure-updates #(k/set-signal! rt source (vswap! input inc)) warmup n)
             observed (mapv deref values)
             seen (mapv deref counts)
             expected (expected-values kind (+ n warmup))]
         (when-not (and (= expected observed)
                        (= (vec (repeat (count roots) (inc (+ n warmup)))) seen))
           (throw (ex-info "Kernel result mismatch"
                           {:kind kind :expected expected :observed observed :seen seen})))
         measurement)
       (finally (doseq [cancel cancellations] (cancel)))))))

(defn- run-compact
  ([kind n warmup] (run-compact kind n warmup {}))
  ([kind n warmup options]
   (let [rt (c/runtime (merge {:diagnostics? false} options))
         source (c/signal rt :source 0)
         roots (compact-graph rt kind source)
         values (mapv (fn [_] (volatile! nil)) roots)
         counts (mapv (fn [_] (volatile! 0)) roots)
         cancellations (mapv (fn [root value seen]
                               (c/observe! rt root
                                           #(do (vreset! value %) (vswap! seen inc))
                                           #(throw %))) roots values counts)
         input (volatile! 0)]
     (try
       (let [measurement (measure-updates #(c/set-signal! rt source (vswap! input inc)) warmup n)
             observed (mapv deref values)
             seen (mapv deref counts)
             expected (expected-values kind (+ n warmup))]
         (when-not (and (= expected observed)
                        (= (vec (repeat (count roots) (inc (+ n warmup)))) seen))
           (throw (ex-info "Kernel result mismatch"
                           {:kind kind :expected expected :observed observed :seen seen})))
         measurement)
       (finally (doseq [cancel cancellations] (cancel)))))))

(defn reclamation-churn
  "Report retained bookkeeping after n distinct spins have completed and lost
   their host handles. Generation history is reported separately from live rows."
  [n]
  (let [rt (c/runtime)]
    (dotimes [i n]
      (let [handle (c/cspin rt [:ephemeral i] 42)]
        (c/observe! rt handle (fn [_]) #(throw %))
        (c/notify-unreachable! rt handle)))
    (let [state (c/snapshot rt)]
      (assoc (c/storage-stats rt)
             :entities (count (:entities state))
             :generation-history (count (get-in state [:global :generation-clock]))))))

(defn- run-kernel-cells [kind n warmup]
  (run-kernel kind n warmup {:cells? true}))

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

#?(:clj
   (defn- run-spindel-l0 [n warmup]
     (let [rt (ctx/create-execution-context :executor (ex/synchronous-executor))
           retained (java.util.ArrayList.)
           next-input (volatile! 0)
           last-value (volatile! nil)]
       (try
         (binding [ec/*execution-context* rt cps/*in-trampoline* false]
           (let [step! (fn []
                         (let [i (vswap! next-input inc)
                               s (spin i)]
                           (.add retained s)
                           (vreset! last-value @s)))
                 measurement (measure-updates step! warmup n)]
             (when-not (= (+ n warmup) @last-value)
               (throw (ex-info "Spindel L0 mismatch" {:observed @last-value})))
             (java.lang.ref.Reference/reachabilityFence retained)
             measurement))
         (finally (ctx/close-context! rt))))))

#?(:clj
   (defn- run-missionary-l0 [n warmup]
     (let [retained (java.util.ArrayList.)
           next-input (volatile! 0)
           last-value (volatile! nil)
           success (fn [value] (vreset! last-value value))
           failure (fn [error] (throw error))
           step! (fn []
                   (let [i (vswap! next-input inc)
                         task (m/sp i)]
                     (.add retained task)
                     (task success failure)))
           measurement (measure-updates step! warmup n)]
       (when-not (= (+ n warmup) @last-value)
         (throw (ex-info "Missionary L0 mismatch" {:observed @last-value})))
       (java.lang.ref.Reference/reachabilityFence retained)
       measurement)))


(defn- run-v2-lifecycle [kind n warmup]
  (let [w (v2-world)
        last-value (volatile! nil)
        seen (volatile! 0)
        input (volatile! 0)
        ok (fn [x] (vreset! last-value x) (vswap! seen inc))
        fail (fn [e] (throw e))
        step! (case kind
                :l0 (fn [] (let [i (vswap! input inc)] (v2/value-async (v2/task i) (fn [v err?] (if err? (fail v) (ok v))))))
                :task-await (fn [] (let [i (vswap! input inc)
                                         d (v2/deferred w)
                                         t (v2/task (inc (v2/await d)))]
                                     (v2/value-async t (fn [v err?] (if err? (fail v) (ok v))))
                                     (v2/deliver! d i))))
        census (volatile! nil)
        ;; *world* is bound once, outside the measured loop (missionary has no
        ;; ambient context to bind). The world barrier is inside the timed
        ;; window: every measured item has been processed when it stops.
        measurement (binding [v2/*world* w]
                      (measure-updates step! warmup n
                                       (when (verify-rows?) #(vreset! census (settle-census w)))
                                       #?(:clj #(v2/call-in! w (fn [] nil)) :cljs nil)))]
    (when-not (and (= (cond-> (+ n warmup) (= kind :task-await) inc) @last-value)
                   (= (+ n warmup) @seen))
      (throw (ex-info "v2 lifecycle mismatch" {:kind kind :observed @last-value :seen @seen})))
    (merge (cond-> (assoc measurement :checksum (hash @last-value) :deliveries @seen)
             (verify-rows?) (assoc :census-warm @census :census-measured (settle-census w)))
           #?(:clj (v2-release! w)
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
                            (fn [] (prn (merge {:kind kind :implementation :v2 :platform :node
                                                :census-after-finalizers (settle-census w)}
                                               (v2-release! w))))
                            50))
                         50)
                        {:release :deferred})
                      (v2-release! w))))))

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
                                     (d i))))
        measurement (measure-updates step! warmup n)]
    (when-not (and (= (cond-> (+ n warmup) (= kind :task-await) inc) @last-value)
                   (= (+ n warmup) @seen))
      (throw (ex-info "missionary lifecycle mismatch" {:kind kind :observed @last-value :seen @seen})))
    (assoc measurement :checksum (hash @last-value) :deliveries @seen)))

;; Fork / savepoint resume (quickbench particle probe). v2: a task parks on a
;; savepoint; each update instantiates a fresh frozen fork of its basis,
;; activates it with the input, reads the resumed result in the fork and
;; releases (retires) the fork. Missionary has no forkable world: the paired
;; arm keeps the branch state as an explicit immutable value derived from the
;; basis, and the equivalent suspended computation is an m/sp parked on an
;; m/dfv, resumed by delivering the input. Both arms check each branch's
;; result, that the basis is unchanged (isolation) and that the parent's
;; suspended run is still pending.

(def ^:private particle-basis {:site :choose :payload nil :weights (vec (range 16))})

(defn- run-v2-particle [n warmup]
  (let [w (v2-world)
        pub (volatile! nil)]
    (v2/install-handlers! w {:choose (fn [p] (vreset! pub p))})
    (binding [v2/*world* w]
      (let [t (v2/task (inc (v2/savepoint :choose nil)))
            _ #?(:clj (v2/call-in! w (fn [] nil)) :cljs nil)
            p (or @pub (throw (ex-info "v2 particle: no publication" {})))
            input (volatile! 0)
            seen (volatile! 0)
            bad (volatile! nil)
            step! (fn []
                    (let [i (vswap! input inc)
                          before @seen
                          c (v2/instantiate p)]
                      (v2/activate! c i)
                      (v2/value-async (v2/in-world c t)
                                      (fn [v err?]
                                        (if (and (not err?) (= v (inc i)))
                                          (vswap! seen inc)
                                          (vreset! bad [i v err?]))))
                      (when-not (== (inc before) @seen)
                        (vreset! bad (or @bad [i :not-delivered-before-release])))
                      (v2/release-world! c)))
            census (volatile! nil)
            measurement (measure-updates step! warmup n
                                         (when (verify-rows?) #(vreset! census (settle-census w))))
            parent-pending (= :pending @(:state p))
            parent-result (volatile! ::none)
            unawait (v2/value-async t (fn [v _] (vreset! parent-result v)))]
        (unawait)
        (when-not (and (nil? @bad) (= (+ n warmup) @seen) parent-pending (= ::none @parent-result))
          (throw (ex-info "v2 particle mismatch" {:bad @bad :seen @seen :parent-pending parent-pending
                                                  :parent-result @parent-result})))
        (let [result (cond-> (assoc measurement :checksum (hash @input) :deliveries @seen
                                    :isolation {:parent-pending parent-pending})
                       (verify-rows?) (assoc :census-warm @census :census-measured (settle-census w)))]
          (v2/dispose! p)
          (merge result (v2-release! w)))))))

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
    ((case implementation :v2 run-v2-particle :missionary-cp run-missionary-particle) n warmup)
    (and (#{:l0 :task-await} kind) (#{:v2 :missionary-cp} implementation))
    ((case implementation :v2 run-v2-lifecycle :missionary-cp run-missionary-lifecycle) kind n warmup)
    (= kind :child)
    ((case implementation
       :v2 run-v2
       :missionary-cp (fn [kind n warmup] (run-missionary-graph missionary-child-graph kind n warmup))) kind n warmup)
    (= kind :l0)
    #?(:clj ((case implementation :spindel run-spindel-l0 :missionary run-missionary-l0) n warmup)
       :cljs (throw (ex-info "L0 blocking comparison is JVM-only" {})))
    :else
    ((case implementation
       :v2 run-v2
       :spindel #?(:clj run-spindel :cljs (throw (ex-info "Use spindel-observed on JS" {})))
       :spindel-observed run-spindel-observed
       :owned-public run-owned-public
       :kernel run-kernel
       :kernel-cells run-kernel-cells
       :compact run-compact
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
                                                          "compact,missionary-cp,missionary") #","))
        kinds (mapv keyword (str/split (setting "spindel.compare.kinds" "SPINDEL_COMPARE_KINDS"
                                                "fanout,chain,diamond,fanin") #","))]
    #?(:clj (let [^ThreadMXBean bean (ManagementFactory/getThreadMXBean)]
              (.setThreadAllocatedMemoryEnabled bean true)))
    (when (and (some #{:l0 :task-await} kinds) (some #{:kernel :kernel-cells :compact :owned-public :spindel-observed :spindel :missionary} implementations))
      (throw (ex-info "Experimental engines require explicit reactive benchmark kinds"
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
