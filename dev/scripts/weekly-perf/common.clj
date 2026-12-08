(ns weekly-perf.common
  (:import [com.sun.management ThreadMXBean]
           [java.lang.management ManagementFactory]
           [java.lang.ref Reference]))

(defn- allocation-counter []
  (let [bean (ManagementFactory/getThreadMXBean)]
    (when (and (instance? ThreadMXBean bean)
               (.isThreadAllocatedMemorySupported ^ThreadMXBean bean))
      (let [^ThreadMXBean bean bean]
        (when-not (.isThreadAllocatedMemoryEnabled bean)
          (.setThreadAllocatedMemoryEnabled bean true))
        (if (try
              (not (neg? (.getTotalThreadAllocatedBytes bean)))
              (catch UnsupportedOperationException _ false))
          [:all-platform-threads #(.getTotalThreadAllocatedBytes bean)]
          [:calling-thread #(.getCurrentThreadAllocatedBytes bean)])))))

(defn- median [samples]
  (let [ordered (vec (sort samples))
        middle (quot (count ordered) 2)]
    (if (odd? (count ordered))
      (ordered middle)
      (/ (+ (ordered (dec middle)) (ordered middle)) 2.0))))

(defn measure
  "Run warmups and independent timed samples. Optional setup creates a fixture
   passed to run!, validate (with the result), and cleanup. Without setup,
   run! takes no arguments. Allocation counts are JVM platform-thread bytes
   and can include unrelated JVM activity when the total counter is available."
  [{:keys [warmup repeats operations setup validate cleanup]
    :or {warmup 2 repeats 5}} run!]
  (when-not (and (nat-int? warmup) (pos-int? repeats) (pos-int? operations))
    (throw (ex-info "Invalid benchmark counts"
                    {:warmup warmup :repeats repeats :operations operations})))
  (let [[allocation-scope allocated] (allocation-counter)
        trial (fn [timed?]
                (let [fixture (when setup (setup))]
                  (try
                    (let [before (when (and timed? allocated) (allocated))
                          start (System/nanoTime)
                          result (if setup (run! fixture) (run!))
                          elapsed (max 1 (- (System/nanoTime) start))
                          allocation (when before (- (allocated) before))]
                      (when validate (validate fixture result))
                      (when timed?
                        {:elapsed-ns elapsed
                         :operations-per-second (/ (* 1.0e9 operations) elapsed)
                         :allocated-bytes allocation}))
                    (finally
                      (when cleanup (cleanup fixture))))))]
    (dotimes [_ warmup] (trial false))
    (let [samples (mapv (fn [_] (trial true)) (range repeats))
          elapsed (mapv :elapsed-ns samples)
          throughput (mapv :operations-per-second samples)
          allocations (when allocated (mapv :allocated-bytes samples))]
      {:operations operations
       :warmup warmup
       :repeats repeats
       :elapsed-ns elapsed
       :operations-per-second throughput
       :median-elapsed-ns (median elapsed)
       :median-operations-per-second (median throughput)
       :allocation-scope allocation-scope
       :jvm-thread-allocated-bytes allocations
       :median-jvm-thread-allocated-bytes (when allocated (median allocations))})))

(defn- post-gc-heap []
  (System/gc)
  (Thread/sleep 100)
  (System/gc)
  (Thread/sleep 100)
  (.getUsed (.getHeapMemoryUsage (ManagementFactory/getMemoryMXBean))))

(defn retained-heap-delta
  "Approximate whole-JVM post-GC heap change while run!'s result is reachable.
   Background activity can introduce noise, including negative deltas."
  [run!]
  (let [before (post-gc-heap)
        result (run!)
        after (post-gc-heap)]
    (Reference/reachabilityFence result)
    {:before-bytes before
     :after-bytes after
     :delta-bytes (- after before)}))
