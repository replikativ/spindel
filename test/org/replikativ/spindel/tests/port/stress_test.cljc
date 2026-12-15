(ns org.replikativ.spindel.tests.port.stress-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is]]
            #?(:cljs [clojure.string :as str])
            [org.replikativ.spindel.core :as core :refer [aseq await await-all spin take! task]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify])
  #?(:cljs (:require-macros [org.replikativ.spindel.core :refer [aseq spin task]])))

(def ^:private workload-size 100000)
(def ^:private sample-every 1000)
;; the deadline catches hangs; with Rule R checked against the reference
;; at every commit (-Dspindel.verify.rule-r) each commit traces the world
;; Chez Jolt runs the same 100,000 items with the longer hang guard.
(def ^:private timeout-ms #?(:jolt 180000 :default (if verify/check-all? 180000 30000)))
(def ^:private stack-limit 512)

(defn- now-ms []
  #?(:clj (/ (System/nanoTime) 1e6)
     :cljs (.now js/performance)))

(defn- check-deadline! [deadline]
  (when (> (now-ms) deadline)
    (throw (ex-info "Stress workload exceeded its deadline" {}))))

(defn- in-world [opts f]
  ;; All handoffs used here are explicit. In particular, after each host
  ;; operation the Node world runs until it is idle or parked.
  (let [w (core/world (assoc opts :slice-ms 0))]
    (try
      (core/with-world w (f w (+ (now-ms) timeout-ms)))
      (finally (core/release-world! w)))))

(defn- observe-ready! [h expected deadline]
  (check-deadline! deadline)
  (let [out #?(:clj (promise) :cljs (volatile! nil))
        stop (core/observe! h (fn [v err?]
                                #?(:clj (deliver out [v err?]) :cljs (vreset! out [v err?]))))
        observed #?(:clj (deref out (max 1 (long (- deadline (now-ms)))) ::timeout)
                    :cljs @out)]
    (when-not (= [expected false] observed)
      (stop)
      (throw (ex-info "Unexpected observation" {:expected expected :observed observed})))
    stop))

(deftest reobserving-a-deep-idle-chain-restores-without-rerunning
  (in-world {}
            (fn [w deadline]
              (let [depth 2048
                    runs (atom 0)
                    leaf (spin (swap! runs inc) 1)
            ;; Hold each prefix awake while constructing the next. Only the
            ;; final observation needs to validate the entire idle chain.
                    [root stops]
                    (reduce (fn [[child stops] index]
                              (let [parent (spin (swap! runs inc) (inc (await child)))]
                                [parent (conj stops (observe-ready! parent (+ index 2) deadline))]))
                            [leaf [(observe-ready! leaf 1 deadline)]] (range depth))]
                (doseq [stop (rseq stops)] (stop))
                (core/host-call! w (constantly nil))
                (let [stop (observe-ready! root (inc depth) deadline)]
                  (try (is (= (inc depth) @runs))
                       (finally (stop))))))))

(defn- result! [h deadline]
  (check-deadline! deadline)
  #?(:clj (let [result (core/value h (max 1 (long (- deadline (now-ms)))) ::timeout)]
            (when (= ::timeout result)
              (throw (ex-info "Stress result timed out" {})))
            result)
     :cljs (let [outcome (volatile! nil)
                 stop (core/value-async h (fn [v err?] (vreset! outcome [v err?])))]
             (if-let [[v err?] @outcome]
               (if err? (throw v) v)
               (do (stop)
                   (throw (ex-info "Stress result still pending in an inline world" {})))))))

(defn- stack-depth []
  #?(:clj (alength (.getStackTrace (Thread/currentThread)))
     :cljs (let [previous (.-stackTraceLimit js/Error)]
             (try
               (set! (.-stackTraceLimit js/Error) stack-limit)
               (count (str/split-lines (.-stack (js/Error.))))
               (finally (set! (.-stackTraceLimit js/Error) previous))))))

(defn- check-stack! [samples]
  (is (= (inc (quot workload-size sample-every)) (count samples)))
  (let [low (reduce min samples)
        high (reduce max samples)]
    (is (< 1 low stack-limit) (str "expected a host stack trace, got depth " low))
    (is (< high stack-limit) (str "maximum host stack depth was " high))
    (is (<= (- high low) 64) (str "host stack depth ranged from " low " to " high))))

(defn- queue-work! [w m deadline]
  (core/host-call! w
                   #(dotimes [i workload-size]
                      (when (zero? (mod i sample-every))
                        (check-deadline! deadline))
                      (core/post! m i))))

(deftest a-cps-loop-drains-a-queued-mailbox-with-bounded-stack
  (in-world {}
            (fn [w deadline]
              (let [m (core/mailbox {:capacity workload-size})]
                (queue-work! w m deadline)
                (let [consumer (task (loop [i 0 samples []]
                                       (let [samples (if (zero? (mod i sample-every))
                                                       (do (check-deadline! deadline)
                                                           (conj samples (stack-depth)))
                                                       samples)]
                                         (if (= i workload-size)
                                           samples
                                           (let [v (take! m)]
                                             (when (not= i v)
                                               (throw (ex-info "Mailbox delivery was out of order"
                                                               {:expected i :actual v})))
                                             (recur (inc i) samples))))))]
                  (check-stack! (result! consumer deadline)))))))

(defn- worker [m start active peak seen deadline]
  (task
   (loop []
     (let [i (take! m)]
       (when (not= ::stop i)
         (when (zero? (mod i sample-every))
           (check-deadline! deadline))
         (vswap! peak max (vswap! active inc))
         (try
           (await start)
           (vswap! seen conj i)
           ;; T23 logs the protected outcome. The worker consumes each
           ;; item for its side effect and needs no copy of the backlog.
           nil
           (finally (vswap! active dec)))
         (recur))))))

(defn- row-census [w]
  (core/host-call! w #(frequencies (map (fn [row] (aget ^objects row rw/TYPE))
                                        (hs/mvals (aget ^objects w rw/W-REG))))))

(deftest bounded-workers-drain-a-large-backlog
  (in-world {:verify? true}
            (fn [w deadline]
              (let [limit 6
                    m (core/mailbox {:capacity (+ workload-size limit)})
                    start (core/deferred)
                    active (volatile! 0)
                    peak (volatile! 0)
                    seen (volatile! [])]
                (queue-work! w m deadline)
                (dotimes [_ limit] (core/post! m ::stop))
                (let [join (task (let [workers (mapv (fn [_] (worker m start active peak seen deadline))
                                                     (range limit))]
                                   (await-all workers)
                                   (run! core/release! workers)
                                   ::joined))]
                  ;; Each worker has claimed one item and parked on the gate.
                  (is (= limit @active))
                  (is (empty? @seen))
                  (core/deliver! start :go)
                  (is (= ::joined (result! join deadline)))
                  (is (= limit @peak))
                  (is (zero? @active))
                  (is (true? (= (range workload-size) (sort @seen)))
                      "Every queued item finished exactly once")
                  (run! core/release! [join start m])
                  (is (= {rw/T-SCOPE 1} (row-census w))))))))

(deftest a-pull-realizer-suspends-and-loops-before-its-first-value
  (in-world {}
            (fn [_ deadline]
              (let [pulses (core/mailbox)
                    ready (core/deferred)
                    calls (volatile! [])
                    progress (volatile! nil)
                    samples (volatile! [])
                    head (aseq [state :head]
                               (vswap! calls conj state)
                               (case state
                                 :head
                                 (loop [i 0]
                                   (when (zero? (mod i sample-every))
                                     (check-deadline! deadline)
                                     (vswap! samples conj (stack-depth)))
                                   (if (= i workload-size)
                                     [i :tail]
                                     (do
                                       (when (zero? (mod i sample-every))
                                         (vreset! progress i)
                                         (take! pulses))
                                       (recur (+ i (await ready))))))
                                 :tail [:second :end]
                                 :end nil))]
                (core/deliver! ready 1)
                (is (empty? @calls))
                (let [reader (task (await head))
                      pauses (mapv (fn [_]
                                     (let [checkpoint [@progress (core/ready? head)]]
                                       (core/post! pulses :continue)
                                       checkpoint))
                                   (range 0 workload-size sample-every))
                      [v tail :as first-result] (result! reader deadline)]
                  (is (= (mapv #(vector % false) (range 0 workload-size sample-every)) pauses))
                  (is (= workload-size v))
                  (check-stack! @samples)
                  (is (= first-result (result! head deadline)))
                  (is (= [:head] @calls))
                  (is (false? (core/ready? tail)))
                  (let [[v end :as second-result] (result! tail deadline)]
                    (is (= :second v))
                    (is (= second-result (result! tail deadline)))
                    (is (= [:head :tail] @calls))
                    (is (false? (core/ready? end)))
                    (is (nil? (result! end deadline)))
                    (is (nil? (result! end deadline)))
                    (is (= [:head :tail :end] @calls))))))))
