(ns multiverse.showcase
  (:require [clojure.string :as str]
            [multiverse.maze :as maze]
            [org.replikativ.spindel.core :as s])
  (:import [java.lang.management ManagementFactory]
           [java.util.concurrent CountDownLatch TimeUnit]))

(defn- check! [ok message data]
  (when-not ok (throw (ex-info message data))))

(defn- run-round! [parent signals oracle totals seed n]
  (let [basis (maze/read-phases signals)
        settled (CountDownLatch. n)
        children (mapv (fn [_]
                         (let [child (maze/fork-candidate parent signals)]
                           (swap! totals update :opened inc)
                           (s/on-complete (:world child)
                                          #(do (swap! totals update :closed inc)
                                               (.countDown settled)))
                           child))
                       (range n))
        discard! (fn [child]
                   (swap! totals update :requested inc)
                   (s/release-world! (:world child)))
        best (reduce-kv
              (fn [best i child]
                (check! (= basis (maze/read-phases (:signals child)))
                        "Candidate started from the wrong basis" {:seed seed :candidate i})
                (let [phases (maze/schedule seed (inc i))
                      expected (get oracle phases)
                      result (maze/evaluate! child phases)]
                  (check! (= expected result) "Candidate diverged from pure solver"
                          {:seed seed :candidate i :expected expected :actual result})
                  (if (or (nil? best) (< (:turns result) (:turns best)))
                    (do (when best (discard! (:child best)))
                        (assoc result :child child))
                    (do (discard! child) best))))
              nil children)]
    (check! (= basis (maze/read-phases signals)) "Child edits escaped into parent" {:seed seed})
    (swap! totals update :requested inc)
    (check! (maze/publish! parent (:child best)) "Winner publication failed" {:seed seed})
    (check! (= (:phases best) (maze/read-phases signals)) "Parent missed winner edits" {:seed seed})
    (check! (.await settled 30 TimeUnit/SECONDS) "Candidate cleanup timed out"
            {:seed seed :remaining (.getCount settled)})
    (swap! totals update :rounds inc)))

(defn- run-rounds! [oracle totals n rounds seed]
  (let [parent (s/world)]
    (try
      (let [signals (maze/model parent (maze/schedule seed 0))]
        (dotimes [i rounds] (run-round! parent signals oracle totals (+ seed i) n)))
      (finally
        (s/release-world! parent)
        (check! (true? (s/await-complete parent 30000 :timeout)) "Parent did not close" {})))))

(defn- counters [] (atom {:opened 0 :requested 0 :closed 0 :rounds 0}))

(defn record! [n rounds seed]
  (check! (and n (<= 1 n 3124) rounds (pos? rounds) seed (<= 0 seed Integer/MAX_VALUE))
          "Expected candidates (1–3124), positive rounds, and a nonnegative 32-bit seed" {})
  (let [oracle (into {} (for [i (range 3125)
                              :let [p (maze/schedule 0 i)]]
                          [p (assoc (maze/shortest-route p) :phases p)]))
        _ (run-rounds! oracle (counters) n 3 seed)
        totals (counters)
        gc-beans (ManagementFactory/getGarbageCollectorMXBeans)
        gc-ms #(reduce + (map (fn [bean] (.getCollectionTime bean)) gc-beans))
        base-gc (gc-ms)
        memory (ManagementFactory/getMemoryMXBean)
        start (System/nanoTime)
        sample (fn []
                 (let [{:keys [opened requested closed rounds]} @totals]
                   [(- (System/nanoTime) start) (* rounds n) opened closed
                    (- opened closed) (- requested closed)
                    (.getUsed (.getHeapMemoryUsage memory)) (- (gc-ms) base-gc)]))
        first-row (sample)
        stop (CountDownLatch. 1)
        sampler (future
                  (loop [rows [first-row]]
                    (if (.await stop 50 TimeUnit/MILLISECONDS)
                      (conj rows (sample))
                      (recur (conj rows (sample))))))]
    (try
      (run-rounds! oracle totals n rounds seed)
      (check! (= {:opened (* n rounds) :requested (* n rounds)
                  :closed (* n rounds) :rounds rounds} @totals)
              "Final lifecycle counts disagree" @totals)
      (finally (.countDown stop)))
    (println "elapsed_ns,settled_candidates,opened,closed,live,awaiting_close,heap_bytes,gc_ms")
    (doseq [row @sampler] (println (str/join "," row)))))
