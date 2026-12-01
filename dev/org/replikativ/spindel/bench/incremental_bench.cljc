(ns org.replikativ.spindel.bench.incremental-bench
  "Paired A/B probe for the incremental track path (#386 typed intervals):
   the delta.quickbench graphs of the #386 PR, unchanged, with configurable
   warmup and measured updates. Compiles against the runtime before and after
   #385/#386/#387, so the same file measures both arms.

   :track-fanout  32 computations each read one slot of a 128-vector source
                  and its delta count
   :incremental   ifilter -> imap -> ireduce over the same source
   Each update is an incremental swap! assoc. Final values are checked
   against a recomputation; roots whose result is unchanged are cut off, so
   delivery counts are reported, not required.

   JVM:  clojure -M:bench -m org.replikativ.spindel.bench.incremental-bench
   Node: compile with cljs.main (target node) and run the output.
   Settings: spindel.inc.{warmup,updates,graphs} / SPINDEL_INC_*."
  (:require [clojure.string :as str]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.incremental :as ic]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn- now-ns []
  #?(:clj (System/nanoTime) :cljs (* 1000000 (.now js/performance))))

(defn- exercise [kind warmup updates]
  (let [w (core/world {:slice-ms nil})
        items (vec (range 128))
        source (core/signal w items)
        deliveries (volatile! 0)
        failed (volatile! nil)]
    (binding [core/*world* w]
      (let [roots (case kind
                    :track-fanout
                    (mapv (fn [slot]
                            (spin (let [i (track source)]
                                    [(nth (iv/get-new i) slot)
                                     (count (iv/get-deltas i))])))
                          (range 32))
                    :incremental
                    [(spin (let [i (track source)]
                             (->> i
                                  (ic/ifilter even?)
                                  (ic/imap inc)
                                  (ic/ireduce + 0)
                                  iv/get-new)))])
            latest (volatile! (vec (repeat (count roots) nil)))
            stops (vec (map-indexed
                        (fn [k root]
                          (core/observe! root (fn [v err?]
                                              (vswap! deliveries inc)
                                              (vswap! latest assoc k v)
                                              (when err? (vreset! failed v)))))
                        roots))
            step (fn [i] (ic/swap-recording-deltas! source assoc (mod i 128) (+ 1000 i)))]
        (try
          (dotimes [i warmup] (step i))
          (let [count-before @deliveries
                final-items (reduce (fn [v i] (assoc v (mod i 128) (+ 1000 i)))
                                    items (range (+ warmup updates)))]
            ;; Build the expected state outside the measured update window.
            (let [start (now-ns)]
              (dotimes [i updates] (step (+ warmup i)))
              (let [elapsed (- (now-ns) start)
                    observed (- @deliveries count-before)
                    expected (case kind
                               :track-fanout (mapv (fn [slot] [(nth final-items slot) 1])
                                                   (range 32))
                               :incremental [(transduce (comp (filter even?) (map inc))
                                                        + 0 final-items)])
                    actual @latest]
                (when (or @failed (not= expected actual))
                  (throw (ex-info "Benchmark delivered unexpected results"
                                  {:kind kind :expected expected :actual actual
                                   :observed observed :error @failed})))
                {:graph kind :updates updates :warmup warmup
                 :ns-per-update (/ (double elapsed) updates)
                 :deliveries observed :checksum (hash actual)})))
          (finally
            (doseq [stop stops] (stop))
            (core/release-world! w)))))))

(defn- setting [property environment fallback]
  #?(:clj (System/getProperty property fallback)
     :cljs (or (aget (.-env js/process) environment) fallback)))

(defn -main [& _]
  (let [parse #?(:clj #(Long/parseLong %) :cljs #(js/parseInt % 10))
        warmup (parse (setting "spindel.inc.warmup" "SPINDEL_INC_WARMUP" "10000"))
        updates (parse (setting "spindel.inc.updates" "SPINDEL_INC_UPDATES" "10000"))
        graphs (mapv keyword (str/split (setting "spindel.inc.graphs" "SPINDEL_INC_GRAPHS"
                                                 "track-fanout,incremental") #","))]
    (doseq [graph graphs]
      (prn (assoc (exercise graph warmup updates)
                  :platform #?(:clj :jvm :cljs :node)))
      #?(:clj (flush)))
    #?(:clj (shutdown-agents))))

#?(:cljs (set! *main-cli-fn* -main))
