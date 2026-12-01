(ns org.replikativ.spindel.tests.fast-path-test
  "Internal fast paths (T1 lone start, T2 quiet turn, T3 single await, B1
   empty release) witness that they ran and are unobservable: the same
   scenario with every fast path refused takes the ordinary paths, and both
   runs produce the same results, verify log, close events and census."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.impl.rows :as rw]))

(def ^:private guards
  "The fast-path guards, by name; each refuses its fast path when false."
  [#'core/quiet-after-item? #'core/start-next? #'core/empty-world? #'core/single-await?])

(defn- counting
  "Runs `f` with every guard wrapped: `mode` :count records how often each
   admitted its fast path; :refuse makes every guard refuse."
  [mode f]
  (let [hits (atom {})]
    (with-redefs-fn
      (into {} (map (fn [v]
                      (let [orig @v k (keyword (:name (meta v)))]
                        [v (fn [& args]
                             (if (= mode :refuse)
                               false
                               (let [r (apply orig args)]
                                 (when r (swap! hits update k (fnil inc 0)))
                                 r)))])))
            guards)
      (fn [] [(f) @hits]))))

(defn- deliveries
  "value-async on `h`, collecting its delivery."
  [h out]
  (core/value-async h (fn [v err?] (swap! out conj [v err?]))))

(defn- scenario
  "Every workload of the G4 lifecycle kinds, a few times, in one verify world;
   all handles stay reachable (no T19 drop depends on GC timing)."
  []
  (let [w (core/world {:verify? true})
        out (atom [])
        keep (atom [])
        pub (volatile! nil)]
    (core/install-handlers! w {:choose (fn [p] (vreset! pub p))})
    (binding [core/*world* w]
      (dotimes [i 3]
        ;; l0: a task that completes in its first slice
        (let [t (task i)] (swap! keep conj t) (deliveries t out))
        ;; task-await: a task parked on a deferred, resumed by its delivery
        (let [d (core/deferred) t (task (inc (await d)))]
          (swap! keep conj d t)
          (deliveries t out)
          (core/deliver! d i))
        ;; task-in-task: a task awaiting its child task
        (let [t (task (let [c (task (* 10 i))] (swap! keep conj c) (inc (await c))))]
          (swap! keep conj t)
          (deliveries t out))
        ;; a value-async before the task completes (a host wait edge)
        (let [d (core/deferred) t (task (await d))]
          (swap! keep conj d t)
          (deliveries t out)
          (core/deliver! d [:late i])))
      ;; particle: instantiate, activate, read in the fork, release
      (let [t (task (inc (core/savepoint :choose nil)))
            _ (core/host-call! w (fn [] nil))
            p @pub]
        (swap! keep conj t)
        (dotimes [i 3]
          (let [c (core/instantiate p)]
            (core/activate! c i)
            (let [h (core/in-world c t)] (swap! keep conj h) (deliveries h out))
            (core/release-world! c)
            (swap! out conj [:complete? (core/complete? c)])))
        (core/dispose! p)))
    (core/host-call! w (fn [] nil))
    (let [result {:out @out
                  :log (mapv :item (aget ^objects w rw/W-LOG))
                  :close-events @(:close-events (aget ^objects w rw/W-FAMILY))
                  :census (dissoc (diag/census w) :worlds :watches)}]
      (core/release-world! w)
      (swap! keep empty)
      result)))

(deftest fast-paths-run-and-match-the-ordinary-paths
  (let [[fast hits] (counting :count scenario)
        [slow refused] (counting :refuse scenario)]
    (testing "each fast path was taken"
      (is (pos? (get hits :quiet-after-item? 0)) "T2")
      (is (pos? (get hits :start-next? 0)) "T1")
      (is (pos? (get hits :single-await? 0)) "T3 single await")
      (is (pos? (get hits :empty-world? 0)) "B1"))
    (is (empty? refused))
    (testing "results, verify log, close events and census are the ordinary paths'"
      (is (= (:out slow) (:out fast)))
      (is (= (:log slow) (:log fast))
          (let [i (first (keep-indexed (fn [i [a b]] (when (not= a b) i)) (map vector (:log slow) (:log fast))))]
            (pr-str {:first-difference i :slow (subvec (:log slow) (or i 0)) :fast (subvec (:log fast) (or i 0))})))
      (is (= (:close-events slow) (:close-events fast)))
      (is (= (:census slow) (:census fast))))))
