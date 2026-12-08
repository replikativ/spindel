(ns org.replikativ.spindel.tests.collection-handoff-test
  "H2: collection actions never drain a world. A collection callback only
   submits its work to spindel's own executor (JVM): the collector runs no
   world turn, no user code and no application executor. Also the S7 of a
   collected publication (reserved, silent once T21 was published), the
   fork-count eviction (user equality off the collector) and the drainer a
   completed world takes back. Each pin forces its cut with captured
   collection actions, run on a thread of their own as the Cleaner runs
   them, and barriers, not with host GC timing."
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.savepoint :as sp]
            [org.replikativ.spindel.testing.verify :as verify]
            [hasch.fast :as hf])
  (:import [java.lang.ref WeakReference]
           [java.util.concurrent ConcurrentLinkedQueue Executor Executors]))

(defn- eventually
  "`(f)` within 10 s."
  [f]
  (loop [n 0] (cond (f) true (>= n 1000) false :else (do (Thread/sleep 10) (recur (inc n))))))

(defn- cleared?
  "Whether `r` is cleared within a bounded number of full collections."
  [^WeakReference r]
  (loop [n 0]
    (cond (nil? (.get r)) true
          (>= n 40) false
          :else (do (System/gc) (Thread/sleep 25) (recur (inc n))))))

(defn- capturing
  "Runs `(make)`; the collection actions registered meanwhile for objects
   matching `pred` are captured instead of registered: [result actions]."
  [pred make]
  (let [register hs/on-collect! actions (atom [])
        r (with-redefs [hs/on-collect! (fn [x action]
                                         (if (pred x) (swap! actions conj action) (register x action)))]
            (make))]
    [r @actions]))

(defn- collect-on-thread!
  "Runs `actions` in order on a fresh thread named \"collector\", as the
   Cleaner runs collection actions; joins it for at most 5 s: the thread."
  ^Thread [& actions]
  (doto (Thread. ^Runnable (fn [] (run! #(%) actions)) "collector")
    (.start)
    (.join 5000)))

(defn- recording-hook
  "A verify hook recording the thread of every handle-drop and cancel commit."
  [acc]
  (fn [_ item]
    (when (#{:handle-drop :cancel} (first item))
      (swap! acc conj [item (Thread/currentThread)]))))

(defn- carrier? [x] (instance? org.replikativ.spindel.impl.engine.Carrier x))
(defn- publication? [x] (instance? org.replikativ.spindel.impl.engine.Publication x))
(defn- row-id [h]
  (aget ^objects (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0) rw/ID))
(defn- delivered-in
  "A delivered deferred of `w`, read once (its carrier exists)."
  [w]
  (let [h (core/with-world w (let [d (core/deferred)] (core/deliver! d :x) d))]
    (core/value h)
    h))
(defn- committed-on [acc item] (some (fn [[i t]] (when (= item i) t)) @acc))

(deftest a-blocking-world-executor-does-not-stall-collection
  ;; The collector runs b's collection action, then a's. b is not inline and
  ;; its executor blocks in `execute`: before H2's hand-off the collector
  ;; called it itself and never reached a's action
  (let [armed (atom false) entered (promise) release (promise)
        vt (Executors/newVirtualThreadPerTaskExecutor)
        blocking (reify Executor
                   (execute [_ r]
                     (when @armed (deliver entered true) @release)
                     (.execute vt ^Runnable r)))
        acc (atom [])
        b (core/world {:verify? true :inline? false :executor blocking})
        a (core/world {:verify? true :hook (recording-hook acc)})
        [hb [b-action]] (capturing carrier? #(delivered-in b))
        [ha [a-action]] (capturing carrier? #(delivered-in a))]
    (try
      (is (= [:x :x] [(core/value hb) (core/value ha)]))
      (reset! armed true)
      (let [collector (collect-on-thread! b-action a-action)
            drop-a [:handle-drop (row-id ha)]]
        (is (not (.isAlive collector)) "the collector ran both actions without waiting")
        (is (true? (deref entered 5000 false)) "b's T19 reached b's executor, off the collector")
        (is (eventually #(committed-on acc drop-a)) "a's T19 committed")
        (is (not (identical? collector (committed-on acc drop-a))) "not on the collector"))
      (finally
        (deliver release true)
        (hs/fence! [ha hb])
        (core/release-world! a)
        (core/release-world! b)))))

(defn- parked-session
  "A session on world `w` whose run parks at a savepoint, its publication's
   collection action captured: [session pending ends action]."
  [w]
  (let [pending (atom nil) ends (atom [])
        [s actions]
        (capturing publication?
                   (fn []
                     (let [s (sp/open! w {:handlers {:choose (fn [p] (reset! pending p))
                                                     sp/abandoned-site (fn [_] (swap! ends conj :abandoned))
                                                     sp/result-site (fn [_] (swap! ends conj :result))}})]
                       (sp/start! s #(task (sp/savepoint :choose nil)))
                       (is (eventually #(some? @pending)))
                       s)))]
    (is (= 1 (count actions)) "one publication")
    [s pending ends (first actions)]))

(deftest a-collected-pending-publication-is-abandoned-off-the-collector
  ;; S7 from collection: the publication's run is cancelled by an item the
  ;; world's drainer runs. Before H2's hand-off the collector took the idle
  ;; world's free gate and ran that item itself
  (let [acc (atom [])
        w (core/world {:verify? true :hook (recording-hook acc)})
        [s pending ends action] (parked-session w)
        collector (collect-on-thread! action)]
    (is (eventually #(seq @ends)))
    (is (= [:abandoned] @ends) "its run ends abandoned (S7)")
    (let [cancels (filter (fn [[item]] (= :cancel (first item))) @acc)]
      (is (= 1 (count cancels)) "S7's item committed")
      (is (not-any? (fn [[_ t]] (identical? collector t)) cancels) "not on the collector"))
    (hs/fence! @pending)
    ((sp/close-op s) identity identity)
    (core/release-world! w)))

(deftest collection-s7-at-the-t21-cut-submits-nothing
  ;; The collection S7 found the publication pending and is about to be
  ;; admitted when T21 runs to completion (it ends the run and publishes the
  ;; release): S7 then reaches admission, is refused there and submits and
  ;; journals nothing
  (let [w (core/world {:verify? true})
        [s pending ends action] (parked-session w)
        pub (::sp/pub @pending)
        collector (promise) at-admission (promise) go (promise)
        enter hs/submit-enter! entered (atom [])
        admit @#'engine/admit-owner!
        pause! #(when (and (identical? (Thread/currentThread) (deref collector 0 nil))
                           (not (realized? at-admission)))
                  (deliver at-admission true)
                  (deref go 10000 nil))]
    (with-redefs-fn {#'hs/submit-enter! (fn [a]
                                          (pause!)
                                          (let [r (enter a)]
                                            (when (identical? (Thread/currentThread) (deref collector 0 nil))
                                              (swap! entered conj r))
                                            r))
                     #'engine/admit-owner! (fn [w'] (pause!) (admit w'))}
      (fn []
        (let [c (future (deliver collector (Thread/currentThread)) (verify/run-collection-action! action))]
          (is (true? (deref at-admission 10000 false)) "S7 saw the publication pending")
          (core/release-world! w)
          (is (true? (core/await-complete w 5000 ::timeout)) "T21 ran to completion")
          (is (not= :pending @(#'engine/pub-state pub)) "T21 ended the publication")
          (deliver go true)
          (deref c 10000 nil)
          (is (= [false] @entered) "S7 reached admission and was refused")
          (is (hs/mpsc-empty? (aget ^objects w rw/W-INGRESS)) "nothing submitted"))))
    (is (eventually #(seq @ends)))
    (is (= [:abandoned] @ends) "T21 ended the run")
    (is (not-any? #(= :cancel (first (:item %))) (verify/log w)) "no S7 entry, not even a refusal")
    (is (eventually #(aget ^objects w rw/W-FINISHED)) "the world finishes")
    (hs/fence! pub)
    ((sp/close-op s) identity identity)))

(deftest collection-s7-before-t21-is-s7
  (let [w (core/world {:verify? true})
        [s pending ends action] (parked-session w)
        pub (::sp/pub @pending)]
    (verify/run-collection-action! action)
    (is (eventually #(seq @ends)))
    (is (= [:abandoned] @ends))
    (is (= :abandoned @(#'engine/pub-state pub)))
    (hs/fence! pub)
    ((sp/close-op s) identity identity)
    (core/release-world! w)))

(deftype ^:private Address [n calls]
  Object
  (equals [this o]
    (swap! calls conj (Thread/currentThread))
    (and (instance? Address o) (= n (.-n ^Address o))))
  (hashCode [_] 7))

;; a seed derives from the address: hashed by its value
(extend-protocol hf/PStreamHash
  Address
  (-update-digest [this md] (hf/-update-digest [::address (.-n ^Address this)] md)))

(deftest fork-index-eviction-runs-user-equality-off-the-collector
  ;; The session's fork counts are keyed by [world address seq]; an explicit
  ;; savepoint id is the user's address. Evicting the second count from the
  ;; small map first compares its key with the first one's, calling the
  ;; user's equality: before H2's hand-off on the collector
  (let [calls (atom [])
        a1 (Address. 1 calls) a2 (Address. 2 calls)
        w (core/world)
        pending (atom nil)
        s (sp/open! w {:handlers {:choose (fn [p] (reset! pending p))}})
        fork-of! (fn [p] (capturing #(identical? % w) #(sp/fork! p)))]
    (sp/start! s #(task (sp/savepoint :choose nil {:id a1}) (sp/savepoint :choose nil {:id a2})))
    (is (eventually #(some? @pending)))
    (let [p1 @pending [k1 [first-action]] (fork-of! p1)]
      (sp/resume! p1 1)
      (is (eventually #(not (identical? p1 @pending))))
      (let [[k2 [second-action]] (fork-of! @pending)
            fi (.-fork-indices ^org.replikativ.spindel.savepoint.Session s)
            mine #(filter (fn [[wid]] (= wid (core/world-id w))) (keys @fi))]
        (is (= 2 (count (mine))) "two counts of w, at the two addresses")
        (reset! calls [])
        (let [c2 (collect-on-thread! second-action)]
          (is (eventually #(= 1 (count (mine)))) "the second count is evicted")
          (is (seq @calls) "the eviction compared the user's addresses")
          (let [c1 (collect-on-thread! first-action)]
            (is (eventually #(empty? (mine))) "both counts evicted")
            (is (not-any? #(or (identical? c1 %) (identical? c2 %)) @calls) "never on the collector")))
        (sp/abandon! k1) (sp/abandon! k2)))
    ((sp/close-op s) identity identity)))

(defn- manual-executor
  "An executor that runs nothing until pumped: {:ex :q :pump!}."
  []
  (let [q (ConcurrentLinkedQueue.)]
    {:q q
     :ex (reify Executor (execute [_ r] (.add q r)))
     :pump! (fn [] (loop [n 0] (if-let [r (.poll q)] (do (.run ^Runnable r) (recur (inc n))) n)))}))

(defn- scheduled [w] (hs/aref-get (aget ^objects w rw/W-SCHEDULED)))

(defn- completed-with-a-stale-drainer
  "A world on manual executor `ex`: a submission without inline turns
   queues its drainer there, then an inline release drains the world and
   completes it. [weak reference to the world, whether the drainer was
   queued, whether the world completed, whether its slot is empty]. Its own
   frame."
  [ex q]
  (let [w (core/world {:executor ex})]
    (engine/without-inline-turns #(engine/host! w (fn [] nil)))
    (let [queued (= 1 (.size ^ConcurrentLinkedQueue q))]
      (core/release-world! w)
      [(WeakReference. w) queued (true? (core/await-complete w 5000 ::timeout)) (nil? (scheduled w))])))

(deftest a-completed-world-takes-back-a-queued-drainer
  ;; H2: a manual executor must keep pumping; one that stops still must not
  ;; keep a completed world through the drainer it holds
  (let [{:keys [ex q pump!]} (manual-executor)
        [r queued completed empty-slot] (completed-with-a-stale-drainer ex q)]
    (is queued "a drainer was queued on the manual executor")
    (is completed "the inline release completed the world")
    (is empty-slot "the completed world took its drainer back")
    (is (cleared? r) "the completed world is collectable")
    (is (= 1 (pump!)) "the stale drainer runs, and does nothing")))

(deftest a-producer-installing-after-completion-takes-its-drainer-back
  ;; The producer saw work and pauses before installing its drainer; an
  ;; inline release drains that work and completes the world, with no
  ;; drainer to take back; then the producer installs: it reads the
  ;; completion and takes its own drainer back before submitting it
  (let [{:keys [ex q]} (manual-executor)
        w (core/world {:executor ex})
        sched (aget ^objects w rw/W-SCHEDULED)
        producer (promise) at-install (promise) go (promise)
        cas hs/aref-cas!]
    (with-redefs [hs/aref-cas! (fn [r old new]
                                 (when (and (identical? r sched) (nil? old) (some? new)
                                            (identical? (Thread/currentThread) (deref producer 0 nil)))
                                   (deliver at-install true)
                                   (deref go 10000 nil))
                                 (cas r old new))]
      (let [p (future (deliver producer (Thread/currentThread))
                      (engine/without-inline-turns #(engine/host! w (fn [] nil))))]
        (is (true? (deref at-install 10000 false)) "the producer is about to install")
        (core/release-world! w)
        (is (true? (core/await-complete w 5000 ::timeout)) "the inline release completed the world")
        (deliver go true)
        (deref p 10000 nil)))
    (is (nil? (scheduled w)) "no drainer left installed")
    (is (zero? (.size ^ConcurrentLinkedQueue q)) "none submitted to the executor")))

(deftest a-retraction-hands-off-a-finish-that-became-due
  ;; A collection S7 holds its finish reservation with its item queued; an
  ;; inline release drains that item, completes the world and defers T21's
  ;; finish. Its handoff finds nothing due and pauses before taking a drainer
  ;; back; the producer leaves its reservation (the finish is due now) and
  ;; installs a drainer; the release takes that drainer back and must hand
  ;; the due finish off again
  (let [{:keys [ex pump!]} (manual-executor)
        w (core/world {:executor ex})
        stop (atom false)
        pumper (future (while (not @stop) (pump!) (Thread/sleep 1)))
        [s pending ends action] (try (parked-session w) (finally (reset! stop true) @pumper (pump!)))
        producer (promise) reserved (promise) leave (promise)
        releaser (promise) at-retract (promise) retract (promise)
        unreserve @#'engine/unreserve!
        retract! @#'engine/retract-drainer!]
    (with-redefs-fn {#'engine/unreserve! (fn [w']
                                           (when (identical? (Thread/currentThread) (deref producer 0 nil))
                                             (deliver reserved true)
                                             (deref leave 10000 nil))
                                           (unreserve w'))
                     #'engine/retract-drainer! (fn [w']
                                                 (when (and (identical? (Thread/currentThread) (deref releaser 0 nil))
                                                            (not (realized? at-retract)))
                                                   (deliver at-retract true)
                                                   (deref retract 10000 nil))
                                                 (retract! w'))}
      (fn []
        (let [p (future (deliver producer (Thread/currentThread))
                        (verify/run-collection-action! action))]
          (is (true? (deref reserved 10000 false)) "S7's item is queued, its reservation held")
          (let [r (future (deliver releaser (Thread/currentThread)) (core/release-world! w))]
            (is (true? (deref at-retract 10000 false)) "the release completed the world, nothing due")
            (is (true? (aget ^objects w rw/W-COMPLETE)))
            (deliver leave true)
            (deref p 10000 nil)
            (is (some? (scheduled w)) "the producer installed a drainer for the due finish")
            (deliver retract true)
            (deref r 10000 nil)))))
    (pump!)
    (is (eventually #(seq @ends)))
    (is (= [:abandoned] @ends))
    (is (aget ^objects w rw/W-FINISHED) "the deferred finish ran: the lineage is relinquished")
    (hs/fence! @pending)
    ((sp/close-op s) identity identity)))
