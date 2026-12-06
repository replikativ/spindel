(ns org.replikativ.spindel.tests.facade-seq-test
  "JVM witnesses for the facade's sequence functions: a computation re-run
   with the same sources adopts their sequences, a moving reader does not
   retain the input it passed, and source admission checks lineage from
   immutable data without a host turn."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.core.async :as async]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.incremental.interval :as iv]))

(deftest a-rerun-with-the-same-sources-adopts-the-sequences
  (let [w (sp/world)]
    (try
      (sp/with-world w
        (let [p (sp/from-coll [1 2 3])
              q (sp/from-coll [10 20 30])
              r (sp/from-coll [100 200 300])
              xf (sp/comp (sp/map inc) (sp/filter odd?))
              trigger (sp/signal 0)
              c (sp/spin (iv/get-new (sp/track trigger))
                         [(sp/map inc p) (sp/map + p q) (sp/map + p q r) (sp/sequence xf p) (sp/take 2 p) (sp/drop 1 p)
                          (sp/dedupe p) (sp/mapcat list p) (sp/mapcat list p q r) (sp/reductions + p)
                          (sp/reductions + 0 p) (sp/concat p q) (sp/merge p q)])
              seen (atom nil)
              unobserve (sp/observe! c (fn [v _] (reset! seen v)))   ; live: its basis is kept
              heads #(sp/value c 2000 ::timeout)
              before (mapv sp/position-id (heads))]
          (doseq [h (heads)] (sp/value h 2000 ::timeout))           ; one element read
          (sp/write! trigger 1)
          (is (= before (mapv sp/position-id (heads))) "the same heads")
          (is (every? sp/ready? (heads)) "with the element already read")
          (unobserve)))
      (finally (sp/release-world! w)))))

(defn- weak-row [h] (java.lang.ref.WeakReference. (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0)))

(defn- collected? [^java.lang.ref.WeakReference r]
  (loop [n 0] (cond (nil? (.get r)) true (> n 50) false :else (do (System/gc) (Thread/sleep 10) (recur (inc n))))))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 500) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defn- start-reader
  "A task reading `(op head)` from the stream's current position `head`, and
   a weak reference to that same head row; the caller keeps neither the
   head nor the output's head (the task keeps only its cursor once its body
   has started)."
  [s op seen]
  (let [head (sp/position s)
        out (op head)]
    [(weak-row head)
     (sp/task (loop [p out] (when-let [[_ nx] (sp/await p)] (swap! seen inc) (recur nx))))]))

(deftest a-moving-reader-does-not-retain-the-consumed-input
  ;; production retention (no verify registry): rows live by their handles
  (doseq [[label op] [["drop" #(sp/drop 0 %)]
                      ["take" #(sp/take 1000 %)]
                      ["map, two sources" #(sp/map + % (range))]
                      ["map, three sources" #(sp/map + % (range) (range))]
                      ["mapcat" #(sp/mapcat list %)]
                      ["dedupe" sp/dedupe]
                      ["reductions" #(sp/reductions + %)]
                      ["reductions, init" #(sp/reductions + 0 %)]
                      ["concat" #(sp/concat % [])]
                      ["sequence" #(sp/sequence (sp/comp (sp/map inc) (sp/partition-all 1)) %)]]]
    (let [w (sp/world) n 100]
      (try
        (sp/with-world w
          (let [s (sp/stream)
                seen (atom 0)
                [first-row reader] (start-reader s op seen)]
            (dotimes [i n] (sp/append! s i))
            (is (wait-until #(<= n @seen)) (str label ": every element read"))
            (is (collected? first-row) (str label ": the first input row is collected"))
            (sp/close! s)
            (sp/value reader 2000 ::timeout)))
        (finally (sp/release-world! w))))))

(deftest a-changed-seed-is-a-new-sequence
  ;; the stable-head counterpart is a-rerun-with-the-same-sources-adopts-the-sequences
  (let [w (sp/world)]
    (try
      (sp/with-world w
        (let [trigger (sp/signal 1)
              c (sp/spin (let [revision (iv/get-new (sp/track trigger))]
                           [(sp/aseq [s (with-meta [0] {:revision revision})]
                                     (when s [(:revision (meta s)) nil]))
                            (sp/reductions + (with-meta [] {:revision revision}) [])]))
              unobserve (sp/observe! c (fn [_ _]))
              firsts #(mapv (fn [h] (first (sp/value h 2000 ::timeout))) (sp/value c 2000 ::timeout))]
          (let [[v seed] (firsts)]
            (is (= 1 v))
            (is (= 1 (:revision (meta seed)))))
          (sp/write! trigger 2)
          (let [[v seed] (firsts)]
            (is (= 2 v) "an aseq seed is compared by identity")
            (is (= 2 (:revision (meta seed))) "so is an explicit reductions seed"))
          (unobserve)))
      (finally (sp/release-world! w)))))

(deftest take-latest-keeps-only-its-window
  (let [w (sp/world)]
    (try
      (sp/with-world w
        (let [s (sp/stream)
              h (sp/take-latest 1 (sp/position s))
              early (atom (Object.))
              weak (java.lang.ref.WeakReference. @early)]
          (sp/append! s @early)
          (reset! early nil)
          (dotimes [_ 50] (sp/append! s (Object.)))
          (let [window (first (sp/value h 2000 ::timeout))]
            (is (collected? weak) "the window does not keep what it slid past")
            (is (= 1 (count window))))))
      (finally (sp/release-world! w)))))

(deftest take-latest-takes-a-positive-integer-bound
  ;; 0.2 API cut §2.8: no clamp; any other bound throws at construction
  (let [w (sp/world)]
    (try
      (sp/with-world w
        (let [s (sp/stream)
              p (sp/position s)]
          (doseq [x [1 2 3 4 5]] (sp/append! s x))
          (is (= [4 5] (first (sp/value (sp/take-latest 2 p) 2000 ::timeout))))
          (doseq [n [0 -1 2.0 1.5 nil]]
            (is (= [::sp/invalid :window]
                   (try (sp/take-latest n p) nil
                        (catch clojure.lang.ExceptionInfo e ((juxt :type :reason) (ex-data e)))))
                (str "n = " (pr-str n))))))
      (finally (sp/release-world! w)))))

(defn- wrapper-made-in-a-run
  "A task in a non-inline world returns the wrapper `sequence` makes, in its
   slice, of a pending alias the host resolved while that slice held the
   world: the wrapper, unread, and a weak reference to the world, released
   and completed. Nothing else of the run is kept. A timeout on either side
   fails the test instead of letting a stand-in (an empty sequence) pass."
  []
  (let [w (sp/world {:inline? false})
        entered (java.util.concurrent.CountDownLatch. 1)
        alias (promise)
        t (sp/with-world w (sp/task (.countDown entered)
                                    (let [a (deref alias 10000 ::timeout)]
                                      (when (= ::timeout a)
                                        (throw (ex-info "the host did not deliver the alias" {})))
                                      (sp/sequence a))))]
    (try
      (is (.await entered 10000 java.util.concurrent.TimeUnit/MILLISECONDS) "the task holds the world")
      (let [p (sp/with-world w (sp/from-coll [1]))
            a (sp/resolve-ref w (sp/world-ref p))]
        (is (nil? (engine/handle-kind a)) "the alias is pending: its kind is unknown")
        (deliver alias a))
      (let [wrapper (sp/value t 10000 ::timeout)]
        (is (sp/handle? wrapper) (str "the task returned a wrapper, not " wrapper))
        (sp/release-world! w)
        (is (wait-until #(nil? (engine/anchor-world wrapper))) "its world completed")
        [wrapper (java.lang.ref.WeakReference. w)])
      (finally
        (deliver alias ::timeout)
        (sp/release-world! w)))))

(deftest an-unread-wrapper-does-not-keep-its-world
  (let [[wrapper weak-world] (wrapper-made-in-a-run)]
    (is (sp/handle? wrapper))
    (is (collected? weak-world) "the wrapper made in a run holds no world binding")
    ;; the wrapper stays reachable through the collection check
    (java.lang.ref.Reference/reachabilityFence wrapper)))

(deftest a-home-completed-during-admission-reports-the-release
  ;; Facade review round 5: with no world selected, `sequence` of a pending
  ;; alias reads the alias's home twice: `handle-kind`, then the world of the
  ;; wrapper. A completion in between cleared the anchor, and the wrapper's
  ;; creation failed with an `::sp/invalid` `:aseq` refusal (`:actual :nil`) instead of
  ;; the release error callers handle (spec H2, release). Forced: the world
  ;; is released and completes right after `handle-kind` read its home.
  (let [held (java.util.concurrent.LinkedBlockingQueue.)
        run-held! #(loop [] (when-let [t (.poll held)] (.run ^Runnable t) (recur)))
        ex (reify java.util.concurrent.Executor (execute [_ r] (.add held r)))
        w (sp/world {:inline? false :executor ex})
        p (sp/with-world w (sp/from-coll [1]))
        a (sp/resolve-ref w (sp/world-ref p))
        kind engine/handle-kind
        forced (atom false)]
    (is (nil? (engine/handle-kind a)) "the fixture: a pending alias, its kind unknown")
    (with-redefs [engine/handle-kind (fn [h]
                                       (let [k (kind h)]
                                         (when (and (identical? h a) (compare-and-set! forced false true))
                                           (sp/release-world! w)
                                           (run-held!)
                                           (reset! forced (nil? (engine/anchor-world a))))
                                         k))]
      (let [e (try (sp/sequence a) nil (catch clojure.lang.ExceptionInfo e e))]
        (is (true? @forced) "the fixture: the home completed between the two reads")
        (is (= ::sp/released (:type (ex-data e))) (str "the release error, not " (ex-data e)))))))

(deftest a-queued-position-is-its-own-sequence
  (let [hold? (atom true)
        q (java.util.concurrent.LinkedBlockingQueue.)
        ex (reify java.util.concurrent.Executor
             (execute [_ r] (if @hold? (.add q r) (.execute ^java.util.concurrent.Executor @hs/default-executor r))))
        w (sp/world {:inline? false :executor ex})]
    (try
      (let [p (sp/with-world w (sp/from-coll [1]))
            sig (sp/with-world w (sp/signal 1))]
        (is (identical? p (sp/sequence p)) "no world selected: the queued position itself")
        (is (identical? p (sp/with-world w (sp/sequence p))))
        (is (= :signal (:kind (try (sp/sequence sig) nil (catch Exception e (ex-data e)))))
            "a queued signal is refused by the kind its creation records")
        (reset! hold? false)
        (loop [] (when-let [t (.poll q)] (.run ^Runnable t) (recur)))
        (is (= [1] (sp/with-world w (sp/value (sp/into [] (sp/sequence p)) 2000 ::timeout)))))
      (finally (reset! hold? false)
               (loop [] (when-let [t (.poll q)] (.run ^Runnable t) (recur)))
               (sp/release-world! w)))))

(deftest a-handle-of-an-unrelated-world-is-refused
  (let [a (sp/world) b (sp/world)]
    (try
      (let [p (sp/with-world a (sp/from-coll [17]))]
        (doseq [f [#(sp/sequence p) #(sp/map identity p) #(sp/take 0 p)]]
          (is (= :lineage (:reason (try (sp/with-world b (f)) nil (catch Exception e (ex-data e)))))))
        (is (= [17] (sp/with-world a (sp/value (sp/into [] (sp/map identity p)) 2000 ::timeout)))))
      (finally (sp/release-world! a) (sp/release-world! b)))))

(deftest a-released-position-is-refused-without-a-world
  ;; the forks are owned by the root, so they outlive the position's world
  (let [root (sp/world)
        w (sp/fork! root)
        before (sp/fork! w {:owner root})
        p (sp/with-world w (sp/from-coll [1 2]))
        _ (sp/with-world w (sp/value p 2000 ::timeout))
        after (sp/fork! w {:owner root})]
    (try
      (sp/release-world! w)
      (is (wait-until #(nil? (engine/anchor-world p))) "its world completed")
      (is (= ::sp/released (:type (try (sp/sequence p) nil (catch Exception e (ex-data e)))))
          "no world selected: refused at construction")
      (is (= :lineage (:reason (try (sp/with-world before (sp/sequence p)) nil
                                    (catch Exception e (ex-data e)))))
          "a fork made before the position does not inherit it")
      (is (= [2] (sp/with-world after (sp/value (sp/into [] (sp/drop 1 p)) 2000 ::timeout)))
          "a fork made after it inherits it, also once its own world completed")
      (finally (sp/release-world! root)))))

(deftest admission-takes-no-host-turn
  ;; an executor that holds the world's turns: a synchronous host turn at
  ;; construction would wait for it
  (let [hold? (atom false)
        q (java.util.concurrent.LinkedBlockingQueue.)
        ex (reify java.util.concurrent.Executor
             (execute [_ r] (if @hold? (.add q r) (.execute ^java.util.concurrent.Executor @hs/default-executor r))))
        w (sp/world {:inline? false :executor ex})
        p (sp/with-world w (sp/from-coll [1 2]))
        r (sp/with-world w (sp/from-coll [10 20]))
        _ (sp/value p 2000 ::timeout)
        _ (sp/value r 2000 ::timeout)
        c (sp/fork! w)]
    (try
      (reset! hold? true)
      (let [made (future (sp/with-world c (sp/map + p r)))
            h (deref made 2000 ::blocked)]
        (is (sp/handle? h) "constructed without a turn of the child")
        (reset! hold? false)
        (loop [] (when-let [t (.poll q)] (.run ^Runnable t) (recur)))
        (is (= [11 22] (sp/with-world c (sp/value (sp/into [] h) 2000 ::timeout))) "read in the child"))
      (finally (reset! hold? false)
               (loop [] (when-let [t (.poll q)] (.run ^Runnable t) (recur)))
               (sp/release-world! c) (sp/release-world! w)))))

(deftest a-channel-gets-the-channel-hint
  (let [msg (fn [x] (try (sp/sequence x) nil (catch Exception e (ex-message e))))]
    (is (re-find #"take from a channel" (msg (async/chan))))
    (is (not (re-find #"channel" (msg (Object.)))))))
