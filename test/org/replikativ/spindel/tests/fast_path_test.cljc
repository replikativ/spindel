(ns org.replikativ.spindel.tests.fast-path-test
  "Internal fast paths (T1 lone start, T2 quiet turn, T3 single await)
   witness that they ran and are unobservable: the same scenarios with
   every fast path refused take the ordinary paths, and both runs produce
   the same results, callback contexts, verify logs and census of every
   world involved (root, fork, savepoint instances) and the same close
   events. The scenarios cover task lifecycles, finalizers and cleanup
   slices, explicit scopes, fork-local runs retired in a fork (W-RETIRE),
   savepoint instances, a turn budget of 1, 2 and 3 (owed callback delivery,
   W-CALLBACK-DUE) and an expiring time slice."
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task await spin track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.diagnostics :as diag]
            #?(:clj [org.replikativ.spindel.impl.host :as hs])
            [org.replikativ.spindel.impl.rows :as rw]))

#?(:clj (def ^:private guards
          "The fast-path guards; each refuses its fast path when it returns false.
   `quiet-after-item?` (T2) and `start-next?` (T1) are called only by
   `turn-after-item!`; `single-await?` (T3) only by `await-effect!`."
          [#'engine/quiet-after-item? #'engine/start-next? #'engine/single-await?]))

(defn- wrap-guard
  "Guard `orig` named `k`, counting admissions into `hits`, or refusing."
  [mode hits k orig]
  (fn [& args]
    (if (= mode :refuse)
      false
      (let [r (apply orig args)]
        (when r (swap! hits update k (fnil inc 0)))
        r))))

(defn- counting
  "Runs `f` with every guard wrapped: `mode` :count records how often each
   admitted its fast path; :refuse makes every guard refuse."
  [mode f]
  (let [hits (atom {})]
    #?(:clj (with-redefs-fn
              (into {} (map (fn [v] [v (wrap-guard mode hits (keyword (:name (meta v))) @v)])) guards)
              (fn [] [(f) @hits]))
       :cljs (let [q engine/quiet-after-item? sn engine/start-next? sa engine/single-await?]
               (with-redefs [engine/quiet-after-item? (wrap-guard mode hits :quiet-after-item? q)
                             engine/start-next? (wrap-guard mode hits :start-next? sn)
                             engine/single-await? (wrap-guard mode hits :single-await? sa)]
                 [(f) @hits])))))

#?(:clj
   (defn- tracking-metadata
     "Count metadata jobs from submission through completion, including
      handoffs. Retries are submitted before the running job decrements."
     [orig ^java.util.concurrent.atomic.AtomicLong pending]
     (letfn [(submit [f delay-ms]
               (.incrementAndGet pending)
               (try
                 (orig (fn []
                         (try (f) (finally (.decrementAndGet pending))))
                       delay-ms)
                 (catch Throwable t
                   (.decrementAndGet pending)
                   (throw t))))]
       (fn
         ([f] (submit f 0))
         ([f delay-ms] (submit f delay-ms))))))

#?(:clj (def ^:private timeout-ns (* 10000 1000000)))

#?(:clj
   (defn- manual-executor
     "Keep runnables until drain! drives the world to quiescence."
     [^java.util.concurrent.atomic.AtomicLong pending]
     (let [q (java.util.concurrent.LinkedBlockingQueue.)]
       [(reify java.util.concurrent.Executor (execute [_ r] (.add q r)))
        ;; Metadata jobs can hold the gate or queue a handoff. Drain both
        ;; sources of work so the next step gets the same turn partition.
        (fn drain! []
          (let [started (System/nanoTime)]
            (loop []
              (let [jobs (.get pending)]
                (when (>= (- (System/nanoTime) started) timeout-ns)
                  (throw (ex-info "Fast path executor did not settle"
                                  {:pending-metadata jobs :queued-runnables (.size q)})))
                ;; Sample pending before polling so a finishing metadata job
                ;; cannot queue a handoff between an empty poll and a zero count.
                (if-let [^Runnable runnable (.poll q)]
                  (do (.run runnable) (recur))
                  (when (pos? jobs)
                    (Thread/sleep 1)
                    (recur)))))))])))

(defn- blocking
  "`(f)`, a host call that waits for its item (fork!), while this thread
   keeps draining the manual executor: the item may have been handed to the
   drainer when another thread (metadata maintenance) held the gate."
  [drain! f]
  #?(:clj (let [fut (future (f))
                started (System/nanoTime)]
            (try
              (loop []
                (drain!)
                (cond
                  (realized? fut) (let [result @fut] (drain!) result)
                  (>= (- (System/nanoTime) started) timeout-ns)
                  (throw (ex-info "Fast path host call did not finish" {}))
                  :else (do (Thread/sleep 1) (recur))))
              (finally (future-cancel fut))))
     :cljs (f)))

(defn- context
  "What a host callback observes about where it runs (H3, B7)."
  [w h]
  [(identical? w (core/processing-world))
   (boolean (@#'engine/holding-gate?))
   #?(:clj (try (core/value h 1 ::timeout) :not-refused
                (catch Exception e (if (re-find #"B7" (ex-message e)) :refused :other)))
      :cljs :n/a)])

(defn- world-record [w]
  {:log (mapv :item (aget ^objects w rw/W-LOG))
   :census (dissoc (diag/census w) :worlds :watches)})

(defn- scenario*
  "One run of every workload in a verify world made with `opts`; all handles
   stay reachable, so no T19 drop depends on GC timing."
  [opts #?(:clj pending)]
  (let [#?@(:clj [[ex drain!] (manual-executor pending)] :cljs [drain! (fn [])])
        w (core/world (merge {:verify? true #?@(:clj [:executor ex])} opts))
        out (atom [])
        keep (atom [])
        worlds (atom [])
        fin (atom [])
        pub (volatile! nil)
        deliver-to (fn [cw h tag]
                     (swap! keep conj h)
                     (core/value-async h (fn [v err?]
                                           (swap! out conj [tag (if err? :err v) (context cw h)]))))]
    (core/install-handlers! w {:choose (fn [p] (vreset! pub p))})
    (core/with-world w
      (dotimes [i 3]
        ;; l0: a task that completes in its first slice
        (deliver-to w (task i) [:l0 i])
        (drain!)
        ;; task-await: parked on a deferred, resumed by its delivery
        (let [d (core/deferred) t (task (inc (await d)))]
          (swap! keep conj d)
          (deliver-to w t [:await i])
          (core/deliver! d i))
        (drain!)
        ;; task-in-task: a task awaiting its child task
        (deliver-to w (task (let [c (task (* 10 i))] (swap! keep conj c) (inc (await c)))) [:in-task i])
        (drain!)
        ;; a finalizer, run by a cleanup slice when the task is cancelled
        (let [d (core/deferred)
              t (task (try (await d) (finally (swap! fin conj i))))]
          (swap! keep conj d)
          (deliver-to w t [:cancelled i])
          (drain!)
          (core/cancel-task! t))
        (drain!)
        ;; an explicit scope closing over a running child
        (deliver-to w (task (core/with-scope (let [c (task (* 2 i))] (swap! keep conj c) (await c)))) [:scope i])
        (drain!)
        ;; one item queues a cleanup slice and a start: the cleanup runs first
        (let [d (core/deferred)
              t (task (try (await d) (finally (swap! fin conj [:cleanup i]))))]
          (swap! keep conj d t)
          (drain!)
          (engine/host! w (fn []
                            (core/cancel-task! t)
                            (deliver-to w (task (swap! fin conj [:start-after-cleanup i]) i) [:after-cleanup i]))))
        (drain!)
        ;; one item sends an item and spawns: the sent item runs first
        (engine/host! w (fn []
                          (core/send-world! w #(swap! fin conj [:sent i]))
                          (deliver-to w (task (swap! fin conj [:started i]) i) [:after-send i])))
        (drain!)
        ;; one item sends an item and queues a callback: the sent item runs first
        (let [done (task [:done i])]
          (drain!)
          (engine/host! w (fn []
                            (core/send-world! w #(swap! out conj [:sent-before-callback i]))
                            (deliver-to w done [:callback-after-send i]))))
        (drain!))
      ;; review of #397: an owed delivery (W-CALLBACK-DUE) whose callback spawns
      ;; is delivered alone, the start runs, then the next callback; with the
      ;; budget below the item's units the owed state reaches the next item
      (let [done (task :due-done)]
        (drain!)
        (swap! keep conj done)
        (engine/host! w (fn []
                          (swap! keep conj (task :x) (task :y))
                          (let [z (task :z)]
                            (swap! keep conj z)
                            (core/value-async z (fn [_ _]
                                                  (swap! out conj [:due-cb-z (context w z)])
                                                  (swap! keep conj (task (swap! out conj [:due-started]))))))))
        (swap! out conj [:due-owed (boolean (aget ^objects w rw/W-CALLBACK-DUE))])
        (deliver-to w done [:due-cb-2])
        (drain!))
      ;; the steps above run before any fork exists: no other thread enters
      ;; `w`, so their turn boundaries are deterministic
      ;; a computation awaiting a computation (await-group!, not the task path)
      (let [x (core/signal 0)
            c (spin (let [inner (spin (* 2 (iv/get-new (track x))))]
                      (swap! keep conj inner)
                      (inc (await inner))))]
        (swap! keep conj x c)
        (core/observe! c (fn [v err?] (swap! out conj [:comp (if err? :err v) (context w c)])))
        (drain!)
        (core/write! x 5)
        (drain!))
      ;; a fork's first turn activates its inherited external wait (::forked)
      ;; before anything else, here before a callback-only turn
      (let [ext (task (core/external (fn [_] (fn [] :joined))))
            done (task :done)
            _ (drain!)
            f (blocking drain! #(core/fork! w))]
        (swap! keep conj ext done)
        (swap! worlds conj f)
        (deliver-to f (core/in-world f ext) [:inherited-external])
        (drain!)
        (deliver-to f (core/in-world f done) [:fork-done])
        (drain!)
        (core/release-world! f)
        (drain!))
      ;; a fork: a fork-local run is retired at its first entry (W-RETIRE),
      ;; an inherited parked run resumes there
      (let [d (core/deferred)
            local (core/task-with {:fork-local true} (await d))
            plain (task (inc (await d)))
            _ (drain!)
            f (blocking drain! #(core/fork! w))]
        (swap! keep conj d local plain)
        (swap! worlds conj f)
        (deliver-to f (core/in-world f local) [:fork-local])
        (deliver-to f (core/in-world f plain) [:fork-plain])
        (let [fd (core/in-world f d)] (swap! keep conj fd) (core/deliver! fd 41))
        (drain!)
        (core/deliver! d 1)
        (drain!))
      ;; savepoint instances: instantiate, activate, read, release
      (let [t (task (inc (core/savepoint :choose nil)))
            _ (drain!)
            p @pub]
        (swap! keep conj t)
        (dotimes [i 3]
          (let [c (core/instantiate p)]
            (swap! worlds conj c)
            (core/activate! c i)
            (drain!)
            (deliver-to c (core/in-world c t) [:particle i])
            (drain!)
            (core/release-world! c)
            (drain!)
            (swap! out conj [:complete? i (core/complete? c)])))
        (core/dispose! p)))
    (drain!)
    (let [result {:out @out
                  :fin @fin
                  :root (world-record w)
                  :worlds (mapv world-record @worlds)
                  :close-events @(:close-events (aget ^objects w rw/W-FAMILY))}]
      (core/release-world! w)
      (drain!)
      (reset! keep nil)
      result)))

(defn- scenario
  "`scenario*` with its metadata jobs counted, so `drain!` can wait for them."
  [opts]
  #?(:clj (let [pending (java.util.concurrent.atomic.AtomicLong.)]
            (with-redefs [hs/metadata-later! (tracking-metadata hs/metadata-later! pending)]
              (scenario* opts pending)))
     :cljs (scenario* opts)))

(defn- check-variant [opts expected-hits]
  (let [[fast hits] (counting :count #(scenario opts))
        [slow refused] (counting :refuse #(scenario opts))]
    (testing (str "options " opts)
      (doseq [k expected-hits]
        (is (pos? (get hits k 0)) (str k " admitted its fast path")))
      (is (empty? refused))
      (is (seq (:out fast)))
      (doseq [k [:out :fin :root :worlds :close-events]]
        (is (= (k slow) (k fast)) (str k " are the ordinary paths'"))))))

(deftest fast-paths-run-and-match-the-ordinary-paths
  (check-variant #?(:clj {} :cljs {:slice-ms nil}) [:quiet-after-item? :start-next? :single-await?]))

#?(:clj
   (deftest fast-paths-match-under-small-budgets-and-an-expiring-slice
     ;; budget 1: every turn ends after one unit, callbacks are owed to the
     ;; next turn (W-CALLBACK-DUE); budget 2: the reserved last unit; a slice
     ;; of one tick expires before every unit after the first
     (check-variant {:budget 1} [])
     (check-variant {:budget 2} [:single-await?])
     (check-variant {:budget 3} [:single-await?])
     (check-variant {:slice-ms 0.000001} [:single-await?])))

#?(:clj
   (deftest a-foreign-reservation-during-release-keeps-the-world-incomplete
     ;; review of #397 (a B1 fast path, since removed, completed the owner
     ;; with this reservation in flight: its terminal event carried debt 1
     ;; and came before the child's acknowledgement): another thread forks
     ;; with this world as owner right before its close request
     (let [w (core/world {:verify? true})
           o (core/fork! w)
           orig @#'engine/request-close!
           child (atom nil)]
       (with-redefs [engine/request-close! (fn [x origin]
                                             (when (and (identical? x o) (nil? @child))
                                               (reset! child @(future (core/fork! w {:owner o}))))
                                             (orig x origin))]
         (core/release-world! o))
       (is (some? @child))
       (is (core/await-complete @child 5000 false))
       (is (core/await-complete o 5000 false) "complete once the child acknowledged")
       (let [oid (aget ^objects o rw/ID)
             evs @(:close-events (aget ^objects w rw/W-FAMILY))
             terminal (first (filter #(and (= :terminal (first %)) (= oid (second %))) evs))
             idx (fn [pred] (first (keep-indexed (fn [i e] (when (pred e) i)) evs)))]
         (is (some #(and (= :reserve (first %)) (= oid (second %))) evs) "the child was accepted by o")
         (is (= 0 (nth terminal 3)) "o completed with no child debt")
         (is (< (idx #(and (= :ack (first %)) (= oid (second %))))
                (idx #(and (= :terminal (first %)) (= oid (second %)))))
             "the terminal event follows the child's acknowledgement"))
       (core/release-world! w))))
