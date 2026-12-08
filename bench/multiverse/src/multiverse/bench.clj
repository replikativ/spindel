(ns multiverse.bench
  (:require [multiverse.maze :as maze]
            [multiverse.concurrent :as concurrent]
            [multiverse.showcase :as showcase]
            [org.replikativ.spindel.core :as s]
            [org.replikativ.spindel.diagnostics :as diag])
  (:import [com.sun.management ThreadMXBean]
           [java.lang.management ManagementFactory MemoryType]))

(defn- elapsed [f]
  (let [start (System/nanoTime)
        value (f)]
    [value (- (System/nanoTime) start)]))

(defn- complete! [world]
  (when-not (true? (s/await-complete world 30000 :timeout))
    (throw (ex-info "World did not close" {}))))

(defn- write-phases! [signals phases]
  (doseq [[signal phase] (map vector signals phases)]
    (s/write! signal phase)))

(defn- restore-resolver [_ base current candidate]
  ;; The benchmark restores the same values between merges, but the version
  ;; stamps advance. Allow only this controlled value-level reconciliation.
  (if (= base current) candidate ::s/refuse))

(defn- run-batch! [seed n]
  (let [parent (s/world)
        initial (maze/schedule seed 0)
        signals (maze/model parent initial)
        edits (mapv #(maze/schedule seed %) (range 1 (inc n)))
        children (volatile! [])]
    (try
      (let [fork-times (mapv (fn [_]
                               (second (elapsed #(vswap! children conj (maze/fork-candidate parent signals)))))
                             edits)
            ;; Move the parent after the cut and check every child still sees its basis.
            changed (update initial 0 #(mod (inc %) maze/period))]
        (write-phases! signals changed)
        (doseq [child @children]
          (when-not (= initial (maze/read-phases (:signals child)))
            (throw (ex-info "Fork lost its snapshot" {}))))
        (write-phases! signals initial)
        (let [[results evaluate-ns] (elapsed #(mapv maze/evaluate! @children edits))
              merges (mapv (fn [child expected]
                             (let [measurement (elapsed #(maze/publish! parent child {:resolve restore-resolver}))]
                               (when-not (and (first measurement) (= expected (maze/read-phases signals)))
                                 (throw (ex-info "Expected candidate publication" {:expected expected})))
                               ;; Restore the basis outside each publication's timing.
                               (write-phases! signals initial)
                               measurement))
                           @children edits)
              [_ drain-ns] (elapsed #(doseq [child @children] (complete! (:world child))))]
          {:results results
           :fork-times fork-times :evaluate-ns evaluate-ns :merge-times (mapv second merges)
           :drain-after-merge-ns drain-ns}))
      (finally
        (s/release-world! parent)
        (complete! parent)))))

(defn- gc []
  (into {} (map (fn [^java.lang.management.GarbageCollectorMXBean bean]
                  [(.getName bean) [(.getCollectionCount bean) (.getCollectionTime bean)]]))
        (ManagementFactory/getGarbageCollectorMXBeans)))

(defn- used-heap []
  (.getUsed (.getHeapMemoryUsage (ManagementFactory/getMemoryMXBean))))

(defn- rate [n nanos] (long (/ (* 1e9 n) (max 1 nanos))))

(defn- distribution [samples]
  (let [ordered (vec (sort samples))
        n (count ordered)
        percentile #(nth ordered (dec (long (Math/ceil (* n %)))))]
    {:operations n :per-second (rate n (reduce + samples))
     :p50-ns (percentile 0.50) :p99-ns (percentile 0.99)}))

(defn- allocated []
  (let [bean (ManagementFactory/getThreadMXBean)]
    (when (and (instance? ThreadMXBean bean)
               (.isThreadAllocatedMemoryEnabled ^ThreadMXBean bean))
      (.getTotalThreadAllocatedBytes ^ThreadMXBean bean))))

(defn- post-gc-heap []
  ;; A separate retention experiment. Never request a GC in the timed run.
  (System/gc)
  (used-heap))

(defn- await-pruned! [world]
  (let [deadline (+ (System/nanoTime) 30000000000)]
    (loop []
      (let [index (:token-index (diag/census world))]
        (when-not (and (zero? (:cells index)) (zero? (:versions index)))
          (when (< deadline (System/nanoTime))
            (throw (ex-info "Historical versions did not prune" index)))
          (Thread/sleep 20)
          (recur))))))

(defn- history-sample! []
  (let [parent (s/world)
        width 2048
        cuts 64
        row (vec (repeat 64 0))
        signals (mapv (fn [_] (s/signal parent row)) (range width))
        children (volatile! [])]
    (try
      (let [baseline (post-gc-heap)]
        (dotimes [cut cuts]
          (vswap! children conj (s/fork! parent))
          (doseq [signal signals]
            (s/write! signal (vec (repeat 64 (inc cut))))))
        (doseq [[cut child] (map-indexed vector @children)]
          (when-not (= cut (first (s/value (s/in-world child (nth signals cut)))))
            (throw (ex-info "Historical fork saw a newer value" {:cut cut}))))
        (let [pinned (post-gc-heap)
              pinned-index (:token-index (diag/census parent))
              [_ release-ns] (elapsed #(doseq [child @children]
                                         (s/release-world! child)
                                         (complete! child)))
              [_ remaining-prune-ns] (elapsed #(await-pruned! parent))]
          (vreset! children [])
          {:signals width :pinned-cuts cuts :release-ns release-ns
           :token-index-while-pinned pinned-index
           :remaining-prune-ns remaining-prune-ns
           :post-gc-heap-before baseline :post-gc-heap-pinned pinned
           :post-gc-heap-after-prune (post-gc-heap)}))
      (finally
        (s/release-world! parent)
        (complete! parent)))))

(defn- timed-batches! [count-arg batch-arg seed-arg]
  (let [n (parse-long (or count-arg "256"))
        batches (parse-long (or batch-arg "5"))
        seed (parse-long (or seed-arg "42"))]
    (when-not (and n (<= 1 n 3124) batches (pos? batches) seed (<= 0 seed 2147483647))
      (throw (ex-info "Usage: [futures 1–3124] [positive batches] [seed 0–2147483647]" {})))
    (dotimes [i 3] (run-batch! (+ seed i) n))
    (let [before (gc)
          initial-heap (used-heap)
          allocated-before (allocated)
          pools (filterv #(= MemoryType/HEAP (.getType %))
                         (ManagementFactory/getMemoryPoolMXBeans))
          _ (doseq [pool pools] (.resetPeakUsage pool))
          [samples total-ns]
          (elapsed #(mapv (fn [i]
                            (let [result (run-batch! (+ seed i) n)]
                              (assoc result :heap-after-batch (used-heap))))
                          (range batches)))
          heap-after (used-heap)
          after (gc)
          allocated-after (allocated)
          peaks (into {} (map (fn [pool] [(.getName pool) (.getUsed (.getPeakUsage pool))])) pools)
          baseline-ns
          (mapv (fn [i sample]
                  (let [[routes nanos]
                        (elapsed #(mapv (fn [j]
                                          (let [phases (maze/schedule (+ seed i) j)]
                                            (assoc (maze/shortest-route phases) :phases phases)))
                                        (range 1 (inc n))))]
                    (when-not (= routes (:results sample))
                      (throw (ex-info "World routes differ from the pure solver" {:batch i})))
                    nanos))
                (range batches) samples)]
      (prn {:seed seed :futures-per-batch n :batches batches
            :java (System/getProperty "java.version")
            :processors (.availableProcessors (Runtime/getRuntime))
            :peak-used-by-heap-pool peaks
            :all-thread-allocated-bytes (when (and allocated-before allocated-after)
                                          (- allocated-after allocated-before))
            :heap-before initial-heap :heap-after heap-after
            :gc (into {} (map (fn [[name values]] [name (mapv - values (before name))])) after)
            :full-futures-per-second (rate (* n batches) total-ns)
            :samples (mapv (fn [sample baseline]
                             (assoc (dissoc sample :results :fork-times :merge-times)
                                    :best-turns (apply min (map :turns (:results sample)))
                                    :fork (distribution (:fork-times sample))
                                    :seal-and-merge (distribution (:merge-times sample))
                                    :pure-solver-ns baseline))
                           samples baseline-ns)}))))

(defn -main [& [mode a b c]]
  (try
    (case mode
      "concurrent" (prn (concurrent/measure! (parse-long (or a "128"))
                                             (parse-long (or b "8"))
                                             (parse-long (or c "16"))))
      "sci-cost" (prn {:candidates (parse-long (or a "128"))
                       :measurements ((requiring-resolve 'multiverse.sci-cost/measure!)
                                      (parse-long (or a "128")) (parse-long (or b "8")))})
      "history" (prn (history-sample!))
      "showcase" (showcase/record! (parse-long (or a "256"))
                                   (parse-long (or b "200"))
                                   (parse-long (or c "42")))
      (timed-batches! mode a b))
    (finally (shutdown-agents))))
