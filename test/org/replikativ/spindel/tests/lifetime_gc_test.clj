(ns org.replikativ.spindel.tests.lifetime-gc-test
  "Real host reachability supplements the deterministic lifetime fixtures."
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]))

(defn- eventually [f]
  (loop [n 0]
    (cond (f) true
          (= n 200) false
          :else (do (System/gc) (Thread/sleep 25) (recur (inc n))))))

(defn- self-watches [w]
  (core/with-world w
    (let [a (core/atom :value) s (core/signal :value)]
      (add-watch a :self (fn [_ _ _ _] (hs/fence! a)))
      (add-watch s :self (fn [_ _ _ _] (hs/fence! s)))
      [(hs/weak a) (hs/weak s)])))

(deftest self-capturing-watches-do-not-root-their-objects
  (doseq [verify? [false true]]
    (let [w (core/world {:verify? verify?}) refs (self-watches w)]
      (try
        (is (eventually #(every? (comp nil? hs/deref-weak) refs)))
        (is (eventually #(and (empty? (aget ^objects w rw/W-ATOMS))
                              (zero? (hs/msize (aget ^objects w rw/W-WATCHES))))))
        (finally (core/release-world! w))))))

(defn- atoms-in-idle-forks [p]
  (core/with-world p
    (let [a (core/atom :a) b (core/atom :b)
          worlds [(core/fork! p) (core/fork! p)]]
      {:atoms [(hs/weak a) (hs/weak b)] :worlds worlds})))

(deftest dead-atoms-are-pruned-from-multiple-idle-forks
  (let [p (core/world) {:keys [atoms worlds]} (atoms-in-idle-forks p)]
    (try
      (is (eventually #(every? (comp nil? hs/deref-weak) atoms)))
      (is (eventually #(every? (fn [w] (empty? (aget ^objects w rw/W-ATOMS))) (cons p worlds))))
      (finally (doseq [w worlds] (core/release-world! w)) (core/release-world! p)))))

(defn- atom-watch-in-dropped-world [p a]
  (let [c (core/fork! p)]
    (core/with-world c (add-watch a :child (fn [& _])))
    (hs/weak c)))

(deftest live-atom-does-not-retain-dead-world-capsules
  (let [p (core/world) a (core/with-world p (core/atom 0))
        wc (atom-watch-in-dropped-world p a)
        owner (.-watch-owner ^org.replikativ.spindel.impl.engine.RAtom a)]
    (try
      (is (eventually #(nil? (hs/deref-weak wc))))
      (is (eventually #(zero? (hs/msize (:capsules owner)))))
      (is (eventually #(= 1 (hs/msize (:worlds (aget ^objects p rw/W-FAMILY))))))
      (finally (core/release-world! p)))))

(defn- make-alias [w s]
  (core/in-world w s))

(deftest surviving-alias-keeps-watches-after-registration-alias-collection
  (let [w (core/world {:verify? true})
        s (core/with-world w (core/signal 0))
        alias (make-alias w s) seen (atom [])
        registered (let [other (make-alias w s)]
                     (add-watch other :k (fn [_ _ o n] (swap! seen conj [o n])))
                     (hs/weak other))]
    (try
      (is (eventually #(nil? (hs/deref-weak registered))))
      (reset! alias 1)
      (is (= [[0 1]] @seen))
      (remove-watch alias :k)
      (is (empty? (.getWatches ^clojure.lang.IRef s)))
      (finally (core/release-world! w)))))

(deftest user-value-reachability-is-intentionally-strong
  (let [w (core/world)
        holder (core/with-world w
                 (let [a (core/atom nil)] (reset! a a) (hs/weak a)))]
    ;; This is the documented boundary: W-ATOMS values own arbitrary user data.
    (dotimes [_ 3] (System/gc))
    (is (some? (hs/deref-weak holder)))
    (core/release-world! w)
    (is (eventually #(nil? (hs/deref-weak holder))))))

(defn- foreign-watch [p s]
  (let [c (core/fork! p)]
    (core/with-world c
      (core/task (add-watch s :foreign (fn [& _]))))
    (hs/weak c)))

(deftest live-invoking-handle-does-not-retain-its-foreign-world
  (let [p (core/world) s (core/with-world p (core/signal 0))
        wc (foreign-watch p s)
        o (:foreign-owner (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle s) 2))]
    (try
      (is (eventually #(nil? (hs/deref-weak wc))))
      (is (eventually #(zero? (hs/msize (:capsules o)))))
      (is (core/handle? s))
      (finally (core/release-world! p)))))

(defn- foreign-alias-churn [p c s]
  (dotimes [_ 100]
    (let [h (core/in-world p s)]
      (core/with-world c (core/task (add-watch h :k (fn [& _])))))))

(deftest weak-owner-memberships-shrink-after-alias-churn
  (let [p (core/world) s (core/with-world p (core/signal 0))
        c (core/fork! p) child-source (core/in-world c s)
        token (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle child-source) 1)]
    (try
      (foreign-alias-churn p c s)
      (is (eventually #(zero? (hs/msize (:owners token)))))
      (is (= #{:k} (set (keys (.getWatches ^clojure.lang.IRef child-source)))))
      (finally (core/release-world! c) (core/release-world! p)))))

(defn- self-valued-source-world []
  (let [w (core/world {:verify? true}) s (core/with-world w (core/signal nil))]
    (reset! s s)
    [(hs/weak w) (hs/weak s)]))

(deftest collection-actions-do-not-root-a-self-valued-source-world
  (let [refs (self-valued-source-world)]
    (is (eventually #(every? (comp nil? hs/deref-weak) refs)))))

(defn- child-alias-of-self-watched-parent [p]
  (let [s (core/with-world p (core/signal :value))
        token (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle s) 1)
        c (core/fork! p)]
    (add-watch s :self (fn [& _] (hs/fence! s)))
    {:alias (core/in-world c s) :refs [(hs/weak s) (hs/weak token)] :child c}))

(deftest child-alias-does-not-own-the-parents-callback-map
  (doseq [verify? [false true]]
    (let [p (core/world {:verify? verify?})
          {:keys [alias refs child]} (child-alias-of-self-watched-parent p)]
      (try
        (is (eventually #(every? (comp nil? hs/deref-weak) refs)))
        (is (empty? (.getWatches ^clojure.lang.IRef alias)))
        (is (= :value (core/value alias)))
        (finally (core/release-world! child) (core/release-world! p))))))

(defn- ref-to-self-watched-source [p]
  (let [s (core/with-world p (core/signal :value))]
    (add-watch s :self (fn [& _] (hs/fence! s)))
    {:ref (core/world-ref s) :wrapper (hs/weak s)}))

(deftest world-neutral-ref-does-not-retain-a-source-watch-cycle
  ;; A4: a Ref is not an allowance. Once the only wrapper is collected, its
  ;; generation is over (whether or not its drop job ran): the ref resolves
  ;; to an alias whose first operation fails ::released, deterministically
  (let [p (core/world) {:keys [ref wrapper]} (ref-to-self-watched-source p)]
    (try
      (is (eventually #(nil? (hs/deref-weak wrapper))))
      (let [alias (core/resolve-ref p ref)]
        (is (= ::core/released (:type (ex-data (try (core/value alias) nil (catch Exception e e)))))))
      (finally (core/release-world! p)))))

(defn- pinned-ref-to-self-watched-source [p]
  (let [s (core/with-world p (core/signal :value))]
    (add-watch s :self (fn [& _] (hs/fence! s)))
    (core/pin! s)
    {:ref (core/world-ref s) :wrapper (hs/weak s)}))

(deftest world-neutral-ref-reacquires-a-pinned-source
  ;; A4: an engine reason (a pin) keeps the row; a ref then starts a new
  ;; generation at its alias's first operation
  (let [p (core/world) {:keys [ref wrapper]} (pinned-ref-to-self-watched-source p)]
    (try
      (is (eventually #(nil? (hs/deref-weak wrapper))))
      (let [alias (core/resolve-ref p ref)]
        (is (= :value (core/value alias)))
        (is (empty? (.getWatches ^clojure.lang.IRef alias))))
      (finally (core/release-world! p)))))

(defn- temporary-computation-alias [alias c parent-handle]
  (let [h (alias c parent-handle)]
    (core/value h)
    (hs/weak h)))

(deftest collected-fork-alias-preserves-parent-and-sibling-handles
  ;; Actual weak-unreachability complements handle-collection-test's injected
  ;; callbacks. Keep the parent's handle and sibling alias fenced throughout.
  (doseq [alias [core/in-world (fn [w h] (core/resolve-ref w (core/world-ref h)))]]
    (let [p (core/world {:verify? true})
          h (core/with-world p (core/spin :kept))
          _ (core/value h)
          id (aget ^objects (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0) rw/ID)
          c (core/fork! p) sibling (core/fork! p)
          sh (core/in-world sibling h) target (temporary-computation-alias alias c h)]
      (try
        (is (eventually #(nil? (hs/deref-weak target))))
        ;; fork = snapshot: the fork's alias carried nothing; it keeps the row
        (Thread/sleep 50)
        (doseq [w [c p sibling]]
          (is (= 1 (aget ^objects (hs/mget (aget ^objects w rw/W-REG) id) rw/HANDLES))))
        (is (= :kept (core/value h)))
        (is (= :kept (core/value sh)))
        (finally
          (hs/fence! [h sh])
          (doseq [w [c sibling p]] (core/release-world! w)))))))

(defn- merged-and-released []
  (let [p (core/world) s (core/signal p 0) c (core/fork! p {:mergeable? true})]
    (core/write! (core/in-world c s) 1)
    (core/seal! c)
    (core/merge! p c)
    (core/release-world! p)
    (core/await-complete p 5000 nil)
    (hs/weak p)))

(deftest a-merge-batch-does-not-retain-its-parent
  ;; §3.1: the thread's merge batches and installations (context slots
  ;; `ctx-batches` and `ctx-installs`) end as they began
  (let [slots #(let [^objects c (#'engine/ctx)] [(aget c @#'engine/ctx-batches) (aget c @#'engine/ctx-installs)])
        before (slots)
        wp (merged-and-released)]
    (let [w (core/world)] (engine/install-handlers! w {:k identity}) (core/release-world! w))
    (is (every? true? (map identical? before (slots))))
    (is (eventually #(nil? (hs/deref-weak wp))))))
