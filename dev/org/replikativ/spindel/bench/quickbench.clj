(ns org.replikativ.spindel.bench.quickbench
  "Quick v2 perf probe (ns/update), same graphs as missionary_comparison."
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [spin task track await]]
            [org.replikativ.spindel.incremental :as ic]
            [org.replikativ.spindel.incremental.interval :as iv])
  (:import [java.lang.management ManagementFactory]))

(defn graph [kind source]
  (let [leaf (fn [] (spin (iv/get-new (track source))))]
    (case kind
      :switch-reactive (let [left (spin (* 2 (iv/get-new (track source))))
                             right (spin (* 3 (iv/get-new (track source))))]
                         [(spin (let [n (iv/get-new (track source))]
                                  (await (if (even? n) left right))))])
      :switch (let [left (spin 10) right (spin 20)]
                [(spin (let [n (iv/get-new (track source))]
                         (+ n (await (if (even? n) left right)))))])
      :fanout (mapv (fn [_] (leaf)) (range 100))
      :chain [(reduce (fn [prev _] (spin (inc (await prev)))) (leaf) (range 50))]
      :diamond (let [b (spin (* 2 (iv/get-new (track source))))
                     c (spin (* 3 (iv/get-new (track source))))
                     d (spin (+ (await b) (await c)))
                     e (spin (* 2 (await d)))
                     f (spin (* 3 (await d)))
                     g (spin (+ (await e) (await f)))]
                 [d g])
      :fanin (let [children (mapv (fn [_] (leaf)) (range 50))]
               [(spin (loop [children children total 0]
                        (if-let [child (first children)]
                          (recur (next children) (+ total (await child)))
                          total)))])
      :child [(spin (let [n (iv/get-new (track source))
                          child (spin (* 2 n))]
                      (await child)))])))

(defn run [kind n warmup]
  (let [w (core/world)]
    (binding [core/*world* w]
      (let [source (core/signal 0)
            roots (if (#{:commit :l0} kind) [] (graph kind source))
            seen (volatile! 0)
            cancels (mapv #(core/observe! % (fn [_ _] (vswap! seen inc))) roots)
            input (volatile! 0)
            upd (if (= :l0 kind)
                  #(core/value-async (task (vswap! input inc)) (fn [_ _] (vswap! seen inc)))
                  #(core/write! source (vswap! input inc)))]
        (dotimes [_ warmup] (upd))
        (let [bean (ManagementFactory/getThreadMXBean)
              tid (.getId (Thread/currentThread))
              b0 (.getThreadAllocatedBytes ^com.sun.management.ThreadMXBean bean tid)
              t0 (System/nanoTime)]
          (dotimes [_ n] (upd))
          (let [r {:kind kind
                   :ns (long (/ (- (System/nanoTime) t0) n))
                   :bytes (long (/ (- (.getThreadAllocatedBytes ^com.sun.management.ThreadMXBean bean tid) b0) n))
                   :deliveries @seen}]
            (doseq [c cancels] (c))
            r))))))

(def mcp-ns {:chain 11108 :child 950 :diamond 4962 :fanin 56745 :fanout 32848 :switch 777 :switch-reactive 1549})

(defn report [n]
  (vec (for [k [:fanout :chain :diamond :fanin :switch :switch-reactive :child]]
         (let [r (run k n n)]
           (assoc r :x-mcp (/ (Math/round (* 100.0 (/ (:ns r) (mcp-ns k)))) 100.0))))))

;; ---------------------------------------------------------------------------
;; Load-insensitive cost: retired user instructions on this thread (perf)

(defn- thread-tid []
  (let [p (str (java.nio.file.Files/readSymbolicLink (java.nio.file.Paths/get "/proc/thread-self" (make-array String 0))))]
    (Long/parseLong (last (clojure.string/split p #"/")))))

(defn instructions
  "Retired user instructions while `(f)` runs on this thread."
  [f]
  (let [tid (thread-tid)
        out (java.io.File/createTempFile "perf" ".csv")
        pb (doto (ProcessBuilder. ["perf" "stat" "-x," "-e" "instructions:u" "-t" (str tid) "-o" (str out)])
             (.redirectErrorStream true))
        p (.start pb)]
    (Thread/sleep 200)
    (f)
    (.waitFor (.start (ProcessBuilder. ["kill" "-INT" (str (.pid p))])))
    (.waitFor p)
    ;; hybrid CPUs report one line per core type (cpu_atom, cpu_core): sum them
    (let [lines (filter #(re-find #"instructions" %) (clojure.string/split-lines (slurp out)))]
      (.delete out)
      (reduce + (for [l lines :let [v (first (clojure.string/split l #","))]
                      :when (re-matches #"\d+" v)]
                  (Long/parseLong v))))))

(declare instr-per-update*)

(defn- instr-lifecycle
  "Instructions per task lifecycle (:l0, :task-await) or per host read of a
   settled computation (:host-read), as in missionary_comparison."
  [kind n]
  (let [w (core/world)
        input (volatile! 0)
        sink (volatile! nil)
        cb (fn [v err?] (when err? (throw v)) (vreset! sink v))]
    (binding [core/*world* w]
      (let [x (core/signal 1)
            c (spin (* 2 (iv/get-new (track x))))
            _ (core/observe! c (fn [_ _]))
            step (case kind
                   :l0 #(core/value-async (core/task (vswap! input inc)) cb)
                   :task-await #(let [i (vswap! input inc)
                                      d (core/deferred w)
                                      t (core/task (inc (await d)))]
                                  (core/value-async t cb)
                                  (core/deliver! d i))
                   :host-read #(core/value-async c cb))]
        (dotimes [_ n] (step))
        (core/host-call! w (fn [] nil))
        (let [i (instructions #(do (dotimes [_ n] (step)) (core/host-call! w (fn [] nil))))]
          (long (/ i n)))))))

(defn instr-per-update [kind n]
  (if (#{:l0 :task-await :host-read} kind)
    (instr-lifecycle kind n)
    (instr-per-update* kind n)))

(defn instr-per-update* [kind n]
  (let [w (core/world)]
    (binding [core/*world* w]
      (let [source (core/signal 0)
            roots (graph kind source)
            cancels (mapv #(core/observe! % (fn [_ _])) roots)
            input (volatile! 0)
            upd #(core/write! source (vswap! input inc))]
        (dotimes [_ n] (upd))
        (let [i (instructions #(dotimes [_ n] (upd)))]
          (doseq [c cancels] (c))
          (long (/ i n)))))))

;; ---------------------------------------------------------------------------
;; Fork costs (G3): instructions per fork by world size, per update in a fork,
;; per savepoint particle (instantiate + activate + result)

(defn fork-probe [size n]
  (let [w (core/world)]
    (binding [core/*world* w]
      (let [x (core/signal 0)
            cs (mapv (fn [_] (spin (iv/get-new (track x)))) (range size))
            _ (doseq [c cs] (core/observe! c (fn [_ _])))
            _ (dotimes [_ 2000] (core/fork! w))
            fork-i (long (/ (instructions #(dotimes [_ n] (core/fork! w))) n))
            ;; first update in a fresh fork: every row on the path is copied
            first-i (long (/ (instructions #(dotimes [i n] (let [f (core/fork! w)] (core/write! (core/in-world f x) i)))) n))
            f (core/fork! w)
            fx (core/in-world f x)
            _ (dotimes [i 2000] (core/write! fx i))
            steady-i (long (/ (instructions #(dotimes [i n] (core/write! fx i))) n))
            base-i (long (/ (instructions #(dotimes [i n] (core/write! x i))) n))]
        {:size size :fork fork-i :fork+first-update first-i :steady-update-in-fork steady-i
         :update-in-parent base-i}))))

(defn particle-probe [n]
  (let [w (core/world)
        pub (promise)]
    (core/install-handlers! w {:choose (fn [p] (deliver pub p))})
    (binding [core/*world* w]
      (let [t (task (inc (core/savepoint :choose nil)))
            p (deref pub 1000 nil)
            run1 (fn [i] (let [c (core/instantiate p)] (core/activate! c i) (core/value (core/in-world c t))))]
        (dotimes [i 2000] (run1 i))
        {:particle (long (/ (instructions #(dotimes [i n] (run1 i))) n))}))))

(defn swap-trial
  "One P7 arm. Use the same kind, warmup and n in each arm, alternating
   delta-aware? across trials. Set instructions? for a separate perf pass."
  [kind delta-aware? warmup n instructions?]
  (let [w (core/world {:budget 100000 :slice-ms nil})
        update! (if delta-aware? ic/swap-recording-deltas! swap!)
        initial (case kind
                  :swap-scalar 0
                  :swap-map (zipmap (range 1000) (range))
                  (mapv #(hash-map :v %) (range 1000)))]
    (binding [core/*world* w]
      (let [s (core/signal initial)
            root (spin (iv/get-new (track s)))
            deliveries (volatile! 0)
            stop (core/observe! root (fn [_ _] (vswap! deliveries inc)))
            step (case kind
                   :swap-scalar (fn [_] (update! s inc))
                   :swap-vec-conj (fn [i] (if (even? i) (update! s conj {:v i}) (update! s pop)))
                   :swap-vec-assoc (fn [i] (update! s assoc (mod i 1000) {:v i}))
                   :swap-map (fn [i] (update! s assoc (mod i 1000) i)))
            bean ^com.sun.management.ThreadMXBean (ManagementFactory/getThreadMXBean)]
        (try
          (dotimes [i warmup] (step i))
          (let [before @deliveries
                caller (.getCurrentThreadAllocatedBytes bean)
                all (.getTotalThreadAllocatedBytes bean)
                t (System/nanoTime)]
            (dotimes [i n] (step (+ warmup i)))
            (let [elapsed (- (System/nanoTime) t)
                  b (- (.getCurrentThreadAllocatedBytes bean) caller)
                  total (- (.getTotalThreadAllocatedBytes bean) all)]
              (assert (= n (- @deliveries before)))
              (cond-> {:kind kind :delta-aware? delta-aware? :updates n
                       :ns (/ (double elapsed) n) :caller-bytes (/ (double b) n)
                       :jvm-bytes (/ (double total) n)}
                instructions? (assoc :instructions (/ (instructions #(dotimes [i n] (step i))) n)))))
          (finally (stop) (core/release-world! w)))))))
