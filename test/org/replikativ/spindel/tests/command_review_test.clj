(ns org.replikativ.spindel.tests.command-review-test
  "Witnesses for the review of the command-outcome change (#451): each
   failed before its fix."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task await]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defn- queued [w] (count (seq (rw/g w rw/W-INGRESS))))

(defn- instance
  "An unborn instance of a savepoint of a fresh world, and a handle in it of
   a signal the world made before the savepoint."
  []
  (let [w (core/world {:verify? true}) pubs (atom [])
        s (core/signal w 0)]
    (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
    (core/with-world w (task (core/savepoint :s nil)))
    (assert (wait-until #(seq @pubs)))
    (let [i (core/instantiate (first @pubs))]
      [w i (core/in-world i s)])))

(defn- released? [e] (= ::core/released (:type (ex-data e))))

(deftest t21-routes-before-the-operand-of-value-async
  (testing "the calling thread processes its own item behind the release: it throws"
    (let [[w i h] (instance)
          lk (rw/g i rw/W-LOCK)
          calls (atom 0)]
      (hs/lock! lk)
      (try (future (core/release-world! i))
           (is (wait-until #(= 1 (queued i))) "the release is queued")
           (finally (hs/unlock! lk)))
      (is (= ::core/released (try (core/value-async h (fn [_ _] (swap! calls inc))) :returned
                                  (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))
      (Thread/sleep 30)
      (is (zero? @calls))
      (core/release-world! w)))
  (testing "another drainer decides: value-async's callback and demand!'s :on-error get ::released"
    (let [[w i h] (instance)
          lk (rw/g i rw/W-LOCK)
          got (promise) err (promise)]
      (hs/lock! lk)
      (try (future (core/release-world! i))
           (is (wait-until #(= 1 (queued i))))
           (is (fn? (deref (future (core/value-async h (fn [v _] (deliver got v)))) 2000 ::timeout)))
           (deref (future (comb/demand! h {:on-error #(deliver err %)})) 2000 ::timeout)
           (is (wait-until #(= 3 (queued i))))
           (finally (hs/unlock! lk)))
      (#'engine/process! i)
      (is (released? (deref got 2000 nil)))
      (is (released? (deref err 2000 nil)))
      (core/release-world! w)))
  (testing "a registration behind T21 whose handle is released before its item"
    (let [[w i h] (instance)
          lk (rw/g i rw/W-LOCK)
          got (promise)]
      (hs/lock! lk)
      (try (future (core/release-world! i))
           (is (wait-until #(= 1 (queued i))))
           (deref (future (core/value-async h (fn [v _] (deliver got v)))) 2000 ::timeout)
           (is (wait-until #(= 2 (queued i))))
           (core/release! h)
           (finally (hs/unlock! lk)))
      (#'engine/process! i)
      (is (released? (deref got 2000 nil)))
      (core/release-world! w))))

(deftest on-joined-across-the-completion-cut
  ;; JVM: completion may clear the handle's anchor between two reads; the
  ;; anchor is read once (simulated: the first read sees the world, every
  ;; later one sees it let go)
  (let [w (core/world) t (core/with-world w (task :done))]
    (is (= :done (core/value t 2000 ::timeout)))
    (core/release-world! w)
    (is (true? (core/await-complete w 2000 ::timeout)))
    (let [n (atom 0) joined (promise)]
      (with-redefs [engine/anchor-world (fn [_] (when (= 1 (swap! n inc)) w))]
        (is (= :returned (try (core/on-joined t #(deliver joined true)) :returned
                              (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))))
      (is (true? (deref joined 2000 false)) "joined: the task is complete"))))
