(ns org.replikativ.spindel.tests.lifetime-test
  "Controlled collection/dispatch fixtures: no dependence on host GC timing."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.lifetime :as lt]
            [org.replikativ.spindel.testing.gate :refer [with-held-gate]]))

(defn- controlled [f]
  (let [refs (atom []) cleaners (atom []) queue (atom clojure.lang.PersistentQueue/EMPTY)
        weak hs/weak
        collect! (fn [target]
                   (let [actions (vec (keep (fn [[r action]] (when (identical? target (hs/deref-weak r)) action)) @cleaners))]
                     (doseq [^java.lang.ref.WeakReference r @refs]
                       (when (identical? target (.get r)) (.clear r)))
                     (doseq [action actions] (action))))
        step! (fn [] (when-let [f (peek @queue)] (swap! queue pop) (f) true))
        drain! (fn [] (loop [n 0]
                        (when (step!)
                          (when (> n 100) (throw (ex-info "maintenance did not quiesce" {})))
                          (recur (inc n)))))
        enqueue! (fn ([f] (swap! queue conj f) nil)
                   ([f _] (swap! queue conj f) nil))]
    (with-redefs [hs/weak (fn [x] (let [r (weak x)] (swap! refs conj r) r))
                  hs/on-collect! (fn [x action] (swap! cleaners conj [(hs/weak x) action]) nil)
                  hs/metadata-later! enqueue!
                  ;; work off the collector (H2) is a step of the same queue
                  hs/off-collector! enqueue!]
      (f {:collect! collect! :step! step! :drain! drain! :queue queue :cleaners cleaners}))))

(deftest collection-sweeps-every-idle-world-with-coalesced-requests
  (controlled
   (fn [{:keys [collect! drain! queue]}]
     (let [p (core/world) a (core/with-world p (core/atom :a))
           b (core/with-world p (core/atom :b))
           c (core/fork! p) d (core/fork! p)]
       (collect! a)
       (is (= 3 (count @queue)))
       (collect! b)
       (is (= 3 (count @queue)) "one pending pass per world")
       (drain!)
       (doseq [w [p c d]]
         (is (empty? (aget ^objects w rw/W-ATOMS)))
         (is (false? (hs/flag? (aget ^objects w rw/W-SWEEP-PENDING))))
         (is (= 2 (aget ^objects w rw/W-SWEEP-GEN))))))))

(deftest maintenance-does-not-activate-dormant-or-unborn-work
  (controlled
   (fn [{:keys [collect! drain!]}]
     (let [p (core/world)
           a (core/with-world p (core/atom :dead))
           t (core/with-world p (task (core/sleep 60000) :later))
           c (core/fork! p) unborn (core/fork! p)
           dormant (aget ^objects c rw/W-DORMANT)
           ready (vec (aget ^objects c rw/W-START))]
       (aset ^objects unborn rw/W-UNBORN true)
       (collect! a) (drain!)
       (is (identical? dormant (aget ^objects c rw/W-DORMANT)))
       (is (= ready (vec (aget ^objects c rw/W-START))))
       (is (true? (aget ^objects unborn rw/W-UNBORN)))
       (is (empty? (aget ^objects unborn rw/W-ATOMS)))
       (core/release-world! unborn)
       (core/release-world! c)
       (core/cancel-task! t)
       (core/release-world! p)))))

(deftest busy-gate-does-not-lose-maintenance
  (controlled
   (fn [{:keys [collect! step! drain! queue]}]
     (let [w (core/world) a (core/with-world w (core/atom 1))
           held (promise) release (promise)
           worker (future (with-held-gate [w] (deliver held true) @release))]
       (is (= true (deref held 2000 false)))
       (collect! a) (step!)
       (is (= 1 (count @queue)))
       (is (true? (hs/flag? (aget ^objects w rw/W-SWEEP-PENDING))))
       (deliver release true) @worker
       (drain!)
       (is (empty? (aget ^objects w rw/W-ATOMS)))))))

(deftest a-fork-registering-after-collection-cannot-miss-the-sweep
  (controlled
   (fn [{:keys [collect! drain!]}]
     (let [p (core/world) a (core/with-world p (core/atom 1))
           register lt/register-world!
           c (with-redefs [lt/register-world! (fn [family w id idx generation request! & collected]
                                                (collect! a)
                                                (apply register family w id idx generation request! collected))]
               (core/fork! p))]
       (drain!)
       (is (empty? (aget ^objects c rw/W-ATOMS)))
       (is (= 1 (aget ^objects c rw/W-SWEEP-GEN)))))))

(deftest collection-during-a-scan-queues-the-next-generation
  (controlled
   (fn [{:keys [collect! drain! queue step!]}]
     (let [w (core/world) a (core/with-world w (core/atom :a))
           b (core/with-world w (core/atom :b))
           ref (first (get (aget ^objects w rw/W-ATOMS) (.-id ^org.replikativ.spindel.impl.engine.RAtom b)))
           deref-weak hs/deref-weak fired? (atom false)]
       (collect! a)
       (with-redefs [hs/deref-weak (fn [r]
                                     (when (and (identical? ref r) (compare-and-set! fired? false true))
                                       (collect! b))
                                     (deref-weak r))]
         (step!))
       (is @fired?)
       (is (= 1 (count @queue)))
       (drain!)
       (is (= 2 (aget ^objects w rw/W-SWEEP-GEN)))
       (is (empty? (aget ^objects w rw/W-ATOMS)))))))

(deftest aliases-share-home-watches-without-owner-membership-history
  (controlled
   (fn [_]
     (doseq [verify? [false true]]
       (let [w (core/world {:verify? verify?}) s (core/with-world w (core/signal 0))
             alias (core/in-world w s) seen (atom [])
             token (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle s) 1)]
         (add-watch s :k (fn [k _ o n] (swap! seen conj [k o n])))
         (dotimes [_ 100]
           (let [h (core/resolve-ref w (core/world-ref s))]
             (is (identical? token (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 1)))))
         (is (= 0 (hs/msize (:owners token))))
         (reset! alias 1)
         (is (= [[:k 0 1]] @seen))
         (remove-watch alias :k)
         (is (empty? (.getWatches ^clojure.lang.IRef s)))
         (core/release-world! w))))))

(deftest foreign-slice-watches-are-owned-by-the-invoking-handle
  (controlled
   (fn [{:keys [collect!]}]
     (let [p (core/world) s (core/with-world p (core/signal 0))
           c (core/fork! p) seen (atom [])
           t (core/with-world c
               (task (add-watch s :foreign (fn [_ _ o n] (swap! seen conj [o n])))
                     (reset! s 1)))
           o (:foreign-owner (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle s) 2))]
       (is (= 1 (core/value t)))
       (is (= [[0 1]] @seen))
       (is (= 1 (hs/msize (:capsules o))))
       (is (empty? (.getWatches ^clojure.lang.IRef s)) "parent callbacks are independent")
       (collect! c)
       (is (= 0 (hs/msize (:capsules o))))
       (is (= 0 (hs/msize (:weak-capsules o))))
       (reset! s 2)
       (is (= [[0 1]] @seen))))))

(deftest world-cleanup-detaches-live-atoms-and-delayed-capsule-cleaners-are-exact
  (controlled
   (fn [{:keys [collect! cleaners]}]
     (let [p (core/world) a (core/with-world p (core/atom 1)) c (core/fork! p)
           o (.-watch-owner ^org.replikativ.spindel.impl.engine.RAtom a)]
       (core/with-world c (add-watch a :k (fn [& _])))
       (is (= 1 (hs/msize (:capsules o))))
       (collect! c)
       (is (= 0 (hs/msize (:capsules o))))
       (core/with-world p (is (= 1 @a))))
     (let [idx (lt/index) cell (object-array 3) old (lt/source-token! idx 1 cell)
           action (some (fn [[r f]] (when (identical? old (hs/deref-weak r)) f)) @cleaners)]
       (.clear ^java.lang.ref.WeakReference (hs/mget idx 1))
       (let [replacement (lt/source-token! idx 1 (object-array 3))]
         (action)
         (is (identical? replacement (hs/deref-weak (hs/mget idx 1)))))))))

(deftest atom-state-survives-release-until-finalizers-join
  (controlled
   (fn [_]
     (let [w (core/world) a (core/with-world w (core/atom 0))
           entered (promise) finish (promise)
           t (core/with-world w
               (task (try
                       (core/offload #(do (deliver entered true)
                                          (loop []
                                            (when-not (realized? finish)
                                              (try (Thread/sleep 5) (catch InterruptedException _))
                                              (recur)))))
                       (finally (swap! a inc)))))]
       (is (= true (deref entered 2000 false)))
       (core/release-world! w)
       (is (= 1 (count (aget ^objects w rw/W-ATOMS))))
       (deliver finish true)
       (loop [n 0]
         (when (and (< n 500) (not (aget ^objects w rw/W-META-CLOSED)))
           (Thread/sleep 5) (recur (inc n))))
       (is (true? (aget ^objects w rw/W-META-CLOSED)))
       (is (empty? (aget ^objects w rw/W-ATOMS)))
       (is (zero? (hs/msize (:worlds (aget ^objects w rw/W-FAMILY)))))
       (hs/fence! t)))))

(deftest ordinary-handles-allocate-no-watch-tokens-or-cleaners
  (controlled
   (fn [{:keys [cleaners]}]
     (let [w (core/world) before (count @cleaners)]
       (core/with-world w
         (let [t (task :task) c (core/spin :comp) d (core/deferred)]
           (doseq [h [t c d]]
             (is (nil? (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 1))))
           (is (= before (count @cleaners)))
           (is (= 0 (hs/msize (aget ^objects w rw/W-WATCHES))))
           (let [s (core/signal 0) n (count @cleaners)]
             (is (= (+ 2 before) n) "a source capsule (watches) and a generation carrier")
             (dotimes [_ 20] (core/in-world w s))
             (is (= n (count @cleaners)) "aliases share their home capsule and carrier"))))))))

(deftest collected-foreign-alias-owners-leave-no-membership-history
  (controlled
   (fn [{:keys [collect!]}]
     (let [p (core/world) s (core/with-world p (core/signal 0))
           c (core/fork! p)]
       (dotimes [_ 100]
         (let [h (core/in-world p s)
               t (core/with-world c (task (add-watch h :k (fn [& _]))))
               o (:foreign-owner (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 2))
               cap (hs/mget (:capsules o) (aget ^objects c rw/ID))]
           (is (some? (core/value t)))
           (is (= 1 (hs/msize (:owners cap))))
           (collect! o)
           (is (= 0 (hs/msize (:owners cap))))))
       (core/release-world! c) (core/release-world! p)))))

(deftest source-token-collection-cannot-run-a-forks-dormant-work-or-hook
  (controlled
   (fn [{:keys [collect! drain!]}]
     (let [hooks (atom 0) p (core/world {:verify? true :hook (fn [& _] (swap! hooks inc))})
           s (core/with-world p (core/signal 0))
           t (core/with-world p (task (core/sleep 60000)))
           c (core/fork! p)
           alias (core/in-world c s)
           token (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle alias) 1)
           dormant (aget ^objects c rw/W-DORMANT)
           before @hooks]
       (collect! token) (drain!)
       (is (= before @hooks))
       (is (identical? dormant (aget ^objects c rw/W-DORMANT)))
       (is (empty? (aget ^objects c rw/W-ARMED)))
       (core/release-world! c) (core/cancel-task! t) (core/release-world! p)))))

(deftest world-refs-carry-only-row-binding-not-watch-ownership
  (controlled
   (fn [_]
     (let [w (core/world) h (core/with-world w (core/signal 1))
           r (core/world-ref h)]
       (is (= 1 (alength ^objects (.-cell ^org.replikativ.spindel.impl.engine.Ref r))))
       ;; the row holds its generation, which holds its carrier weakly
       (is (instance? java.lang.ref.WeakReference
                      (aget ^objects (aget ^objects (engine/row-of h) rw/HREF) 5)))
       (core/release-world! w)))))

(deftest pending-world-ref-receives-the-bound-row-without-owning-the-wrapper
  (controlled
   (fn [_]
     (let [queued (atom clojure.lang.PersistentQueue/EMPTY)
           executor (reify java.util.concurrent.Executor
                      (execute [_ f] (swap! queued conj f)))
           w (core/world {:inline? false :executor executor})
           h (core/with-world w (core/signal :value))
           r (core/world-ref h)]
       (is (nil? (engine/row-of h)))
       (loop []
         (when-let [^Runnable f (peek @queued)]
           (swap! queued pop) (.run f) (recur)))
       (let [alias (core/resolve-ref w r)]
         (is (identical? (engine/row-of h) (engine/row-of alias)))
         (is (= :value (aget ^objects (engine/row-of alias) rw/X-VALUE))))
       (core/release-world! w)
       (loop []
         (when-let [^Runnable f (peek @queued)]
           (swap! queued pop) (.run f) (recur)))))))

(deftest a-pending-world-ref-resolves-to-a-handle-bound-at-creation
  ;; S5: the ref is resolved before its creating item runs. The alias is
  ;; bound when the item commits, as the creation's own handle is; a world
  ;; that existed before the creation can never inherit the row, so the
  ;; pending ref fails lineage there (and so does an unbound handle's in-world)
  (let [queued (atom clojure.lang.PersistentQueue/EMPTY)
        executor (reify java.util.concurrent.Executor
                   (execute [_ f] (swap! queued conj f)))
        drain! #(loop []
                  (when-let [^Runnable f (peek @queued)]
                    (swap! queued pop) (.run f) (recur)))
        w (core/world {:executor executor})
        sibling (core/fork! w)
        lineage? (fn [f] (= :lineage (:reason (ex-data (try (f) nil (catch clojure.lang.ExceptionInfo e e))))))
        h (engine/no-inline (core/with-world w (core/signal :value)))
        r (core/world-ref h)
        alias (core/resolve-ref w r)
        alias' (core/in-world w h)]
    (is (nil? (engine/row-of h)) "the creating item is still queued")
    (is (lineage? #(core/resolve-ref sibling r)) "a world older than the row never inherits it")
    (is (lineage? #(core/in-world sibling h)))
    (drain!)
    (is (some? (engine/row-of h)))
    (is (identical? (engine/row-of h) (engine/row-of alias)) "the resolved alias is bound")
    (is (identical? (engine/row-of h) (engine/row-of alias')) "and so is the in-world alias")
    (is (= :value (core/value alias)))
    (core/write! alias :written)
    (is (= :written (core/value h) (core/value alias')))
    (core/release-world! sibling)
    (core/release-world! w)
    (drain!)))

(defn- carrier [h] (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 3))

(deftest source-aliases-share-one-generation-carrier
  ;; Z#29 (fork = snapshot): the aliases of a row in its creating world share
  ;; one generation's carrier; its collection ends the generation once, and
  ;; a late action does nothing
  (controlled
   (fn [{:keys [collect! drain!]}]
     (let [w (core/world {:verify? true})
           original (core/with-world w (core/signal 0))
           alias (core/in-world w original)
           row (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle original) 0)
           c (carrier original)]
       (is (identical? c (carrier alias)))
       (is (= 1 (aget ^objects row rw/HANDLES)))
       (collect! c) (drain!)
       (is (zero? (aget ^objects row rw/HANDLES)))
       (is (nil? (hs/mget (aget ^objects w rw/W-REG) (aget ^objects row rw/ID))))
       (collect! c) (drain!)
       (is (zero? (aget ^objects row rw/HANDLES)) "a late action ends nothing")))))

(deftest delayed-carrier-job-cannot-end-a-successor-generation
  ;; B3: the carrier is collected, its job is still queued, and a ref starts
  ;; a new generation (the gate applies the dead predecessor first); the
  ;; late job then finds its generation applied
  (controlled
   (fn [{:keys [collect! drain! queue]}]
     (let [w (core/world {:verify? true})
           original (core/with-world w (core/signal 0))
           ref (core/world-ref original)
           row (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle original) 0)
           id (aget ^objects row rw/ID)]
       (core/pin! original)
       (collect! (carrier original))
       (is (pos? (count @queue)) "the drop job is pending")
       (let [alias (core/resolve-ref w ref)]
         (is (= 0 (core/value alias)))
         (is (= 1 (aget ^objects row rw/HANDLES)))
         (drain!)
         (is (= 1 (aget ^objects row rw/HANDLES)) "the late job ended nothing")
         (is (= [[:handle-drop id] [:handle-new id]]
                (filterv #{[:handle-drop id] [:handle-new id]} (map :item (aget ^objects w rw/W-LOG)))))
         (core/release! alias)
         (is (zero? (aget ^objects row rw/HANDLES))))))))

(deftest source-alias-after-collection-owns-nothing-and-reaches-no-removed-row
  (controlled
   (fn [{:keys [collect! drain!]}]
     (let [w (core/world {:verify? true})
           original (core/with-world w (core/signal :value))
           ref (core/world-ref original)
           row (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle original) 0)]
       (collect! (carrier original)) (drain!)
       ;; A Ref is not an allowance (A4). The collection ended the last
       ;; generation, so Rule R removed the unreferenced source: the alias
       ;; reaches no removed row. Its world-local watch capsule is its own.
       (let [alias (core/resolve-ref w ref)]
         (is (zero? (aget ^objects row rw/HANDLES)))
         (is (true? (aget ^objects row rw/REMOVED)))
         (is (= ::core/released (:type (ex-data (try (core/value alias) nil (catch Exception e e))))))
         (add-watch alias :k (fn [& _]))
         (is (= #{:k} (set (keys (.getWatches ^clojure.lang.IRef alias))))))))))
