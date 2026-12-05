(ns org.replikativ.spindel.tests.owned-test
  "C1c stage B (spec Z#72): a fork made by the `(fork)` effect is counted on the
   forking run's scope (W-OWNED-N) until it completes or is collected; the
   count keeps the scope, so the task joins only after its forks. A fork,
   savepoint basis or instance inherits the parent's counts as W-NORMALIZE and
   drains them at its first turn (activation). A world completes only with no
   count and nothing to normalize."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.verify :as verify]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- stubborn
  "Host work that ignores interruption until `stop` is delivered."
  [stop started]
  (fn []
    (deliver started true)
    (loop [] (when-not (realized? stop) (try (Thread/sleep 5) (catch InterruptedException _)) (recur)))
    :stopped))

(defn- under-gate
  "`(f)` holding `w`'s gate without a turn (a host item would be a fork's first
   turn and drain it)."
  [^objects w f]
  (let [lk (aget w rw/W-LOCK)]
    (hs/lock! lk)
    (try (f) (finally (hs/unlock! lk) (#'engine/handoff! w)))))

(defn- counts [^objects w]
  (under-gate w (fn [] {:owned (into {} (map (fn [[sid [_ n]]] [sid n])) (aget w rw/W-OWNED-N))
                        :normalize (set (keys (aget w rw/W-NORMALIZE)))})))

(defn- items [w] (mapv :item (verify/log w)))

(defn- eventually [f]
  (loop [n 0] (cond (f) true (> n 200) false :else (do (Thread/sleep 10) (recur (inc n))))))

(defmacro ^:private forking-task
  "A task whose `(fork)` child runs `child-body`; the parent hands the child to
   `kid` as `(wrap child)`, awaits `pgate` and returns :parent."
  [kid wrap pgate child-body]
  `(task (let [[side# child#] (core/fork)]
           (if (= side# :child)
             ~child-body
             (do (deliver ~kid (~wrap child#)) (await ~pgate) :parent)))))

(deftest a-counted-fork-keeps-its-owner-scope
  (checked
   (let [w (vworld) kid (promise) stop (promise) started (promise)]
     (core/with-world w
       (let [pgate (core/deferred)
             t (forking-task kid identity pgate (core/offload (stubborn stop started)))
             child (deref kid 2000 nil)
             joined (promise)]
         (is (deref started 2000 false))
         (is (= 1 (count (:owned (counts w)))) "counted on the run's scope")
         (is (empty? (:normalize (counts child))) "the child does not inherit its own count")
         (core/on-joined t #(deliver joined true))
         (core/deliver! pgate :go)
         (is (= :parent (core/value t 2000 ::timeout)))
         (Thread/sleep 50)
         (is (not (realized? joined)) "the task returned, but its fork still runs: not complete")
         (is (= 1 (count (:owned (counts w)))))
         (deliver stop true)
         (is (true? (deref joined 2000 ::timeout)) "the fork completed: [:owned-done], the task joins")
         (is (= {:owned {} :normalize #{}} (counts w)))
         (is (= 1 (count (filter #(= :owned-done (first %)) (items w)))))
         (core/release-world! w)
         (is (true? (core/await-complete w 2000 ::timeout))))))))

(deftest a-collected-counted-fork-ends-its-count
  ;; the child parks on an external operation that ignores cancellation and
  ;; whose complete! is dropped: once released, nothing holds it, it is
  ;; collected (C1 R2) and its owner runs [:owned-done]
  (checked
   (let [w (vworld) kid (promise) parked (promise)]
     (core/with-world w
       (let [pgate (core/deferred)
             t (forking-task kid (fn [c] (java.lang.ref.WeakReference. c)) pgate
                             (core/external (fn [_complete!] (deliver parked true) nil)))
             ^java.lang.ref.WeakReference probe (deref kid 2000 nil)
             joined (promise)]
         (is (deref parked 2000 false))
         (core/on-joined t #(deliver joined true))
         (core/deliver! pgate :go)
         (is (= :parent (core/value t 2000 ::timeout)))
         (Thread/sleep 50)
         (is (not (realized? joined)) "the released fork cannot finish")
         (is (loop [n 0] (cond (nil? (.get probe)) true (> n 80) false
                               :else (do (System/gc) (Thread/sleep 25) (recur (inc n)))))
             "the stuck fork is collected")
         (is (true? (deref joined 2000 ::timeout)) "its collection ends the count")
         (is (zero? (hs/kids-count (aget ^objects w rw/W-KIDS))) "owner ingress consumes the world debt")
         (is (= {:owned {} :normalize #{}} (counts w))))))))

(deftest a-host-fork-inherits-and-drains-counts
  (checked
   (let [w (vworld) kid (promise) stop (promise) started (promise)]
     (core/with-world w
       (let [pgate (core/deferred)
             t (forking-task kid identity pgate (core/offload (stubborn stop started)))
             _ (deref kid 2000 nil)
             _ (deref started 2000 nil)
             _ (core/deliver! pgate :go)
             _ (core/value t 2000 ::timeout)
             [sid] (keys (:owned (counts w)))
             touched (core/fork! w)
             untouched (core/fork! w)]
         (is (some? sid) "the closed run scope is kept by the count")
         (is (= #{sid} (:normalize (counts touched)) (:normalize (counts untouched))) "inherited")
         (is (= {} (:owned (counts touched))) "the counts are the parent's, not the fork's")
         (testing "a host item first: the first turn drains"
           (core/host-call! touched (fn [] nil))
           (is (= #{} (:normalize (counts touched))))
           (is (= [[:normalize]] (items touched)))
           (is (true? (core/await-joined (core/in-world touched t) 2000 ::timeout)) "the fork's copy of the task joins"))
         (testing "released before its first turn (Q15): the release, then the drain, then completion"
           (core/release-world! untouched)
           (is (true? (core/await-complete untouched 2000 ::timeout)))
           (is (= [[:release-world] [:normalize]] (items untouched))))
         (is (= #{sid} (set (keys (:owned (counts w))))) "the parent's own count is untouched")
         (deliver stop true)
         (is (eventually #(empty? (:owned (counts w)))))
         (core/release-world! touched)
         (core/release-world! w)
         (is (true? (core/await-complete w 2000 ::timeout))))))))

(deftest completion-waits-for-owned-done
  ;; Q16: the owner is released and its child completes (acknowledgement queued)
  ;; while the owner's last run holds the gate; the run retires and the release
  ;; runs before [:owned-done], which alone may complete the world
  (checked
   (let [w (vworld) kid (promise) go (promise) spinning (promise)]
     (core/with-world w
       (let [pg (core/deferred)
             _t (task (let [[side child] (core/fork)]
                        (if (= side :child)
                          (await (core/deferred))
                          (do (deliver kid child)
                              (await pg)
                              (deliver spinning true)
                              (loop [] (when-not (realized? go) (Thread/sleep 5) (recur)))
                              :parent))))
             child (deref kid 2000 nil)
             done (promise)]
         (future (core/deliver! pg 1))
         (is (deref spinning 2000 false))
         (core/on-complete w #(deliver done (counts w)))
         (core/release-world! w)
         (core/release-world! child)
         (is (true? (core/await-complete child 2000 ::timeout)))
         (is (= 1 (hs/kids-count (aget ^objects w rw/W-KIDS))) "debt remains until owner ingress runs")
         (deliver go true)
         (is (true? (core/await-complete w 2000 ::timeout)))
         (is (= {:owned {} :normalize #{}} (deref done 2000 ::timeout)) "complete only with no count")
         (is (= [:complete :release-world :owned-done]
                (take-last 3 (map first (items w))))
             "the retirement and the release ran before [:owned-done]"))))))

(deftest an-instance-drains-at-activation
  (checked
   (let [w (vworld) kid (promise) stop (promise) started (promise) pubs (atom {})]
     (core/install-handlers! w {:default (fn [p] (swap! pubs assoc (:payload p) p))})
     (core/with-world w
       (let [pgate (core/deferred)
             t (forking-task kid identity pgate (core/offload (stubborn stop started)))
             _ (deref kid 2000 nil)
             _ (deref started 2000 nil)
             _ (core/deliver! pgate :go)
             _ (core/value t 2000 ::timeout)
             [sid] (keys (:owned (counts w)))
             b (task (inc (core/savepoint :choose :b)))
             _ (eventually #(get @pubs :b))
             p (get @pubs :b)
             i (core/instantiate p)]
         (is (= #{sid} (:normalize (counts i))) "the basis, and so the instance, inherits the count")
         (core/activate! i 1)
         (is (= 2 (core/with-world i (core/value (core/in-world i b) 2000 ::timeout))))
         (is (= #{} (:normalize (counts i))))
         (is (some #{[:normalize]} (items i)))
         (is (true? (core/await-joined (core/in-world i t) 2000 ::timeout)))
         (deliver stop true)
         (core/abandon! p)
         (core/release-world! i)
         (core/release-world! w)
         (is (true? (core/await-complete w 2000 ::timeout))))))))

(deftest host-forks-and-instances-are-not-counted
  ;; F2: they are owned weakly by the root scope, which is never removed
  (checked
   (let [w (vworld) pubs (atom {})]
     (core/install-handlers! w {:default (fn [p] (swap! pubs assoc (:payload p) p))})
     (core/with-world w
       (let [c (core/fork! w)
             _ (task (core/savepoint :choose :b))
             _ (eventually #(get @pubs :b))
             i (doto (core/instantiate (get @pubs :b)) (core/activate! 1))]
         (is (= {:owned {} :normalize #{}} (counts w)))
         (is (= {:owned {} :normalize #{}} (counts c) (counts i)))
         (core/abandon! (get @pubs :b))
         (doseq [x [c i w]] (core/release-world! x))
         (is (true? (core/await-complete w 2000 ::timeout))))))))
