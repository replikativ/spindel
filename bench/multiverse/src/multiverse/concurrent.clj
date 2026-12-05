(ns multiverse.concurrent
  (:require [org.replikativ.spindel.core :as s :refer [task]])
  (:import [java.util.concurrent Callable Executors TimeUnit]))

(defn- check! [ok message data]
  (when-not ok (throw (ex-info message data))))

(defn- start-child [parent signal i]
  (let [world (s/fork! parent)
        gate (binding [s/*world* world] (s/deferred))
        inherited (s/in-world world signal)
        entered (promise)
        exits (atom 0)
        reply (promise)
        h (binding [s/*world* world]
            (task (try
                    (deliver entered true)
                    (s/await gate)
                    (finally (swap! exits inc)))))]
    (s/value-async h (fn [value error?] (deliver reply [value error?])))
    {:world world :reply reply :gate gate :task h :entered entered :exits exits :id i :signal inherited}))

(defn- settle! [{:keys [world gate task reply exits id signal]} basis]
  (check! (= basis (s/value signal 30000 ::timeout)) "Child saw newer parent value" {:id id})
  (if (even? id)
    (s/deliver! gate id)
    (s/cancel-task! task))
  (let [[value error?] (deref reply 30000 [::timeout true])]
    (check! (if (even? id)
              (and (not error?) (= id value))
              (and error? (= ::s/cancelled (:spindel/cancelled (ex-data value)))))
            "Unexpected task settlement" {:id id :value value :error? error?}))
  (s/discard! world)
  (check! (true? (s/await-complete world 30000 ::timeout)) "Child did not complete" {:id id})
  (check! (= 1 @exits) "Task finalizer count mismatch" {:id id :exits @exits}))

(defn measure! [width workers rounds]
  (when-not (every? pos-int? [width workers rounds])
    (throw (ex-info "Expected positive children, workers and rounds" {})))
  (let [parent (s/world)
        signal (s/signal parent 0)
        pool (Executors/newFixedThreadPool workers)
        start (System/nanoTime)]
    (try
      (dotimes [round rounds]
        (let [children (mapv #(start-child parent signal %) (range width))]
          (doseq [{:keys [entered]} children]
            (check! (true? (deref entered 30000 false)) "Task did not enter" {:round round}))
          (s/write! signal (inc round))
          (let [jobs (mapv (fn [child] (reify Callable (call [_] (settle! child round)))) children)]
            (doseq [result (.invokeAll pool jobs 60 TimeUnit/SECONDS)] (.get result)))))
      {:children width :workers workers :rounds rounds
       :resumed (* rounds (quot (inc width) 2)) :cancelled (* rounds (quot width 2))
       :elapsed-ns (- (System/nanoTime) start)}
      (finally
        (.shutdownNow pool)
        (s/release-world! parent)
        (check! (true? (s/await-complete parent 30000 ::timeout)) "Parent did not complete" {})))))
