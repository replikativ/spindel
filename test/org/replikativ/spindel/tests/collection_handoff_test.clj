(ns org.replikativ.spindel.tests.collection-handoff-test
  "H2: collection actions never drain a world. A collection callback only
   submits its work to spindel's own executor (JVM): the collector runs no
   item, no callback and no application executor, so one world cannot stall
   the JVM's collection actions. Also the S7 of a collected publication
   (reserved, silent after T21), the fork-index eviction (user equality off
   the collector) and the drainer a completed world takes back from an
   executor that no longer runs it."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.savepoint :as sp]
            [org.replikativ.spindel.testing.verify :as verify]
            [hasch.fast :as hf])
  (:import [java.lang.ref WeakReference]
           [java.util.concurrent ConcurrentLinkedQueue Executor Executors]))

(defn- carrier [h] (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 3))
(defn- row-id [h]
  (aget ^objects (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0) rw/ID))

(defn- cleared?
  "Whether `r` is cleared within a bounded number of full collections."
  [^WeakReference r]
  (loop [n 0]
    (cond (nil? (.get r)) true
          (>= n 40) false
          :else (do (System/gc) (Thread/sleep 25) (recur (inc n))))))

(defn- eventually
  "Liveness: `(f)` within 10 s (a stalled collector never gets there)."
  [f]
  (loop [n 0] (cond (f) true (>= n 1000) false :else (do (Thread/sleep 10) (recur (inc n))))))

(defn- collector-thread? [^Thread t]
  (boolean (re-find #"^Cleaner-" (.getName t))))

(defn- recording-hook
  "A verify hook recording the thread of every handle-drop and cancel commit."
  [acc]
  (fn [_ item]
    (when (#{:handle-drop :cancel} (first item))
      (swap! acc conj [item (Thread/currentThread)]))))

(defn- make-dropped
  "A deferred handle of `w`, delivered and read, then let go: [id weak
   reference to its carrier]. Its own frame, so no stack slot keeps it."
  [w]
  (let [h (core/with-world w (let [d (core/deferred)] (core/deliver! d :x) d))]
    (is (= :x (core/value h)))
    [(row-id h) (WeakReference. (carrier h))]))

(defn- dropped-handle!
  "Makes a handle in `w` and collects its carrier (after `(before-gc)`):
   the row's id."
  ([w] (dropped-handle! w (fn [])))
  ([w before-gc]
   (let [[id r] (make-dropped w)]
     (before-gc)
     (is (cleared? r) "the carrier is collected")
     id)))

(defn- drop-committed? [acc id]
  (some (fn [[item]] (= [:handle-drop id] item)) @acc))

(deftest a-blocking-world-executor-does-not-stall-collection
  ;; Before H2's hand-off, the Cleaner ran a non-inline world's T19 itself
  ;; and called that world's executor: one that blocks in `execute` stopped
  ;; every later collection action in the JVM
  (let [armed (atom false) entered (promise) release (promise)
        vt (Executors/newVirtualThreadPerTaskExecutor)
        blocking (reify Executor
                   (execute [_ r]
                     (when @armed (deliver entered true) @release)
                     (.execute vt ^Runnable r)))
        acc-b (atom []) acc-a (atom [])
        b (core/world {:verify? true :inline? false :executor blocking :hook (recording-hook acc-b)})
        a (core/world {:verify? true :hook (recording-hook acc-a)})]
    (try
      ;; b's handle is made while its executor still runs; once armed, the
      ;; first submission to it blocks in `execute`: b's T19
      (dropped-handle! b #(reset! armed true))
      (is (true? (deref entered 10000 false)) "b's executor blocks the submission of b's T19")
      (testing "a's collection actions still reach a"
        (let [id (dropped-handle! a)]
          (is (eventually #(drop-committed? acc-a id)) "a's T19 committed")
          (is (not-any? (fn [[_ t]] (collector-thread? t)) @acc-a) "no item on the collector")))
      (finally
        (deliver release true)
        (core/release-world! a)
        (core/release-world! b)))))

(defn- parked-session
  "A session on world `w` whose run parks at a savepoint: [session
   pending-atom ends-atom]."
  [w]
  (let [pending (atom nil) ends (atom [])
        s (sp/open! w {:handlers {:choose (fn [p] (reset! pending p))
                                  sp/abandoned-site (fn [e] (swap! ends conj [:abandoned (Thread/currentThread)]))
                                  sp/result-site (fn [e] (swap! ends conj [:result (Thread/currentThread)]))}})]
    (sp/start! s #(task (sp/savepoint :choose nil)))
    (is (eventually #(some? @pending)))
    [s pending ends]))

(deftest a-collected-pending-publication-is-abandoned-off-the-collector
  ;; S7 from collection: the publication's run is cancelled by an item the
  ;; world's drainer runs, never the collector
  (let [acc (atom [])
        w (core/world {:verify? true :hook (recording-hook acc)})
        [s pending ends] (parked-session w)
        r (WeakReference. (::sp/pub @pending))]
    (reset! pending nil)
    (is (cleared? r) "the publication is collected")
    (is (eventually #(seq @ends)))
    (is (= [:abandoned] (mapv first @ends)) "its run ends abandoned (S7)")
    (is (some (fn [[item]] (= :cancel (first item))) @acc) "S7's item committed")
    (is (not-any? (fn [[_ t]] (collector-thread? t)) (concat @acc @ends)) "no item or callback on the collector")
    ((sp/close-op s) identity identity)
    (core/release-world! w)))

(deftest collection-s7-after-t21-is-a-silent-no-op
  ;; T21 cancelled the parked run and ended the publication: a collection
  ;; S7 arriving later submits nothing and journals nothing (no refusal),
  ;; while one before T21 is S7's ordinary item
  (doseq [released? [true false]]
    (testing (if released? "after T21" "before T21")
      (let [w (core/world {:verify? true})
            [s pending ends] (parked-session w)
            pub (::sp/pub @pending)
            act (#'engine/pub-act pub) state (#'engine/pub-state pub)]
        (when released?
          (core/release-world! w)
          (is (true? (core/await-complete w 5000 ::timeout))))
        (let [log-size (count (verify/log w))]
          (is (nil? (#'engine/collected-abandon! w act state)) "does not throw")
          (if released?
            (do (is (hs/mpsc-empty? (aget ^objects w rw/W-INGRESS)) "nothing submitted")
                (is (= log-size (count (verify/log w))) "no entry, not even a refusal"))
            (do (is (eventually #(seq @ends)))
                (is (= [:abandoned] (mapv first @ends)))
                (is (= :abandoned @state)))))
        (hs/fence! pub)
        ((sp/close-op s) identity identity)
        (core/release-world! w)))))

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
  ;; savepoint id is the user's address, whose equality a dissociation of a
  ;; small map calls. The collection action of the counts only submits the
  ;; eviction: it never runs that equality on the collector
  (let [calls (atom [])
        a1 (Address. 1 calls) a2 (Address. 2 calls)
        w (core/world)
        pending (atom nil)
        s (sp/open! w {:handlers {:choose (fn [p] (reset! pending p))}})
        actions (atom [])
        register hs/on-collect!
        fork-of! (fn [p] (with-redefs [hs/on-collect! (fn [x f]
                                                        (if (identical? x w) (swap! actions conj f) (register x f)))]
                           (sp/fork! p)))]
    (sp/start! s #(task (sp/savepoint :choose nil {:id a1}) (sp/savepoint :choose nil {:id a2})))
    (is (eventually #(some? @pending)))
    (let [p1 @pending k1 (fork-of! p1)]
      (sp/resume! p1 1)
      (is (eventually #(not (identical? p1 @pending))))
      (let [k2 (fork-of! @pending)
            fi (.-fork-indices ^org.replikativ.spindel.savepoint.Session s)
            mine #(filter (fn [[wid]] (= wid (core/world-id w))) (keys @fi))]
        (is (= 2 (count (mine))) "two counts of w, at the two addresses")
        (is (= 2 (count @actions)) "one collection action each")
        (reset! calls [])
        ;; the collector: a thread of its own, as the Cleaner's. The second
        ;; count's eviction first: dissociating it from the small map
        ;; compares its key with the first one's, so the user's equality runs
        (let [[first-action second-action] @actions
              collect! (fn [action]
                         (doto (Thread. ^Runnable action "collector") (.start) (.join)))
              c2 (collect! second-action)]
          (is (eventually #(= 1 (count (mine)))) "the second count is evicted")
          (is (seq @calls) "the eviction compared the user's addresses")
          (let [c1 (collect! first-action)]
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

(defn- completed-with-a-stale-drainer
  "A world on a manual executor: a submission without inline turns queues
   its drainer there, then an inline release drains the world and completes
   it, so that drainer stays queued. [weak reference to the world, whether
   the drainer was queued, whether the world completed]. Its own frame."
  [ex q]
  (let [w (core/world {:executor ex})]
    (engine/without-inline-turns #(engine/host! w (fn [] nil)))
    (let [queued (= 1 (.size ^ConcurrentLinkedQueue q))]
      (core/release-world! w)
      [(WeakReference. w) queued (true? (core/await-complete w 5000 ::timeout))])))

(deftest a-completed-world-is-not-kept-by-a-drainer-its-executor-never-runs
  ;; H2: a manual executor must keep pumping; one that stops still must not
  ;; keep a completed world through the drainer it holds
  (let [{:keys [ex q pump!]} (manual-executor)
        [r queued completed] (completed-with-a-stale-drainer ex q)]
    (is queued "a drainer was queued on the manual executor")
    (is completed "the inline release completed the world")
    (is (= 1 (.size ^ConcurrentLinkedQueue q)) "the drainer is still queued")
    (is (cleared? r) "the completed world is collectable")
    (is (= 1 (pump!)) "the stale drainer runs, and does nothing")))

(defn- pending-drop
  "A handle of non-inline `w` made while `pump!` runs its executor, then let
   go: [id weak reference to its carrier]. Its own frame."
  [w pump!]
  (let [stop (atom false)
        pumper (future (while (not @stop) (pump!) (Thread/sleep 1)))]
    (try (make-dropped w)
         (finally (reset! stop true) @pumper (pump!)))))

(deftest a-manual-executor-pumped-later-runs-the-queued-collection-items
  (let [{:keys [ex q pump!]} (manual-executor)
        acc (atom [])
        w (core/world {:verify? true :inline? false :executor ex :hook (recording-hook acc)})
        [id r] (pending-drop w pump!)]
    (is (cleared? r) "the carrier is collected")
    (is (eventually #(pos? (.size ^ConcurrentLinkedQueue q))) "its T19 is queued, with a drainer on the executor")
    (is (not (drop-committed? acc id)) "nothing ran it yet")
    (pump!)
    (is (drop-committed? acc id) "pumped, the drainer runs the T19")
    (is (nil? (hs/mget (aget ^objects w rw/W-REG) id)) "the row retires")
    (core/release-world! w)
    (pump!)))
