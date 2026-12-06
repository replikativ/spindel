(ns weekly-perf.engine
  (:require [clojure.java.io :as io]
            [org.replikativ.spindel.core :as sp])
  (:import [java.lang.ref Reference]))

(load-file (str (io/file (.getParentFile (io/file *file*)) "common.clj")))
(require '[weekly-perf.common :as perf])

(def ^:private read-timeout-ms 10000)

(defn- read-signal [signal]
  (sp/value signal read-timeout-ms ::timed-out))

(defn- check! [expected actual location]
  (when-not (= expected actual)
    (throw (ex-info "Engine benchmark result mismatch"
                    {:location location :expected expected :actual actual}))))

(defn- fixture [signal-count child-count]
  (let [parent (sp/world)]
    (try
      {:parent parent
       :signals (mapv #(sp/signal parent %) (range signal-count))
       :children (object-array child-count)}
      (catch Throwable failure
        (sp/release-world! parent)
        (throw failure)))))

(defn- await-released! [world]
  (check! true (sp/await-complete world read-timeout-ms ::timed-out) :world-completion))

(defn- cleanup! [{:keys [parent ^objects children]}]
  (try
    (doseq [child children :when child]
      (sp/release-world! child))
    (finally
      (sp/release-world! parent)
      (await-released! parent)))
  (doseq [child children :when child]
    (await-released! child)))

(defn- create-forks! [{:keys [parent ^objects children]}]
  (dotimes [i (alength children)]
    (aset children i (sp/fork! parent)))
  children)

(defn- write-signals! [{:keys [signals]} writes]
  (dotimes [i writes]
    (sp/write! (nth signals i) (- (inc i)))))

(defn- write-and-commit! [{:keys [parent] :as state} writes]
  (write-signals! state writes)
  (sp/host-call! parent (constantly nil)))

(defn- check-forks! [{:keys [signals ^objects children]} indexes]
  (doseq [i indexes]
    (check! (- (inc i)) (read-signal (nth signals i)) [:parent-write i]))
  (doseq [child children
          i indexes]
    (check! i (read-signal (sp/in-world child (nth signals i))) [:frozen-fork i])))

(defn- fork-case [signal-count forks]
  {:scenario :fork
   :parent-signals signal-count
   :live-forks-created forks
   :measurement
   (perf/measure {:operations forks
                  :setup #(fixture signal-count forks)
                  :cleanup cleanup!
                  :validate (fn [state _]
                              (write-signals! state 1)
                              (check-forks! state [0]))}
                 create-forks!)
   :post-gc-jvm-heap
   (let [state (fixture signal-count forks)]
     (try
       (perf/retained-heap-delta #(create-forks! state))
       (finally
         (cleanup! state)
         (Reference/reachabilityFence state))))})

(defn- read-fixture [signal-count historical?]
  (let [{:keys [signals ^objects children] :as state}
        (fixture signal-count (if historical? 1 0))]
    (try
      (if historical?
        (do
          (create-forks! state)
          (write-and-commit! state signal-count)
          (assoc state :read-handles (mapv #(sp/in-world (aget children 0) %) signals)))
        (assoc state :read-handles signals))
      (catch Throwable failure
        (cleanup! state)
        (throw failure)))))

(defn- read-case [signal-count sweeps historical?]
  {:scenario (if historical? :historical-fork-read :parent-read)
   :parent-signals signal-count
   :sweeps sweeps
   :measurement
   (perf/measure {:operations (* signal-count sweeps)
                  :setup #(read-fixture signal-count historical?)
                  :cleanup cleanup!
                  :validate (fn [_ result]
                              (check! (* sweeps (quot (* signal-count (dec signal-count)) 2))
                                      result :read-checksum))}
                 (fn [{:keys [read-handles]}]
                   (loop [i 0 checksum 0]
                     (if (< i (* signal-count sweeps))
                       (let [value (read-signal (nth read-handles (rem i signal-count)))]
                         (when (= ::timed-out value)
                           (throw (ex-info "Engine benchmark read timed out" {:index i})))
                         (recur (inc i) (+ checksum (long value))))
                       checksum))))})

(defn- parent-write-case [signal-count writes forks]
  {:scenario :first-parent-write
   :parent-signals signal-count
   :live-forks forks
   :measurement
   (perf/measure {:operations writes
                  :setup (fn []
                           (let [state (fixture signal-count forks)]
                             (try
                               (create-forks! state)
                               state
                               (catch Throwable failure
                                 (cleanup! state)
                                 (throw failure)))))
                  :cleanup cleanup!
                  :validate (fn [{:keys [signals] :as state} _]
                              (dotimes [i writes]
                                (check! (- (inc i)) (read-signal (nth signals i)) [:parent-write i]))
                              (check-forks! state [0 (quot writes 2) (dec writes)]))}
                 #(write-and-commit! % writes))})

(prn {:benchmark :engine-v2-jvm
      :java-version (System/getProperty "java.version")
      :vm-name (System/getProperty "java.vm.name")
      :available-processors (.availableProcessors (Runtime/getRuntime))
      :max-heap-bytes (.maxMemory (Runtime/getRuntime))
      :cases (into []
                   (concat
                    (map #(fork-case % 256) [128 2048 16384])
                    (for [size [128 2048 16384]
                          historical? [false true]]
                      (read-case size (quot 16384 size) historical?))
                    (map #(parent-write-case 2048 512 %) [0 8 64 256])))})
