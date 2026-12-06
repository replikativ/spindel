(ns org.replikativ.spindel.tests.port.rate-control-test
  "Port of spin/rate_control_test.cljc (M6 phase A)."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin]]
            [org.replikativ.spindel.combinators :refer [debounce throttle sample relieve timeout timer accumulate]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(use-fixtures :each (fn [f] (core/with-world (core/world) (f))))

(defn- elapsed-ms [f]
  (let [start (System/currentTimeMillis) v (f)]
    [v (- (System/currentTimeMillis) start)]))

(deftest test-timeout-fast-spin-wins
  (is (= 42 @(timeout (spin 42) 1000 :fallback))))

(deftest test-timeout-fallback-on-slow-spin
  (is (= :fallback @(timeout (timer 1000 :slow) 50 :fallback))))

(deftest test-sample-returns-value-after-interval
  (let [[v ms] (elapsed-ms #(deref (sample (spin 42) 100)))]
    (is (= 42 v))
    (is (>= ms 90))))

(deftest test-relieve-returns-value
  (is (= :value @(relieve (spin :value))))
  (is (= :immediate @(relieve (spin :immediate)))))

(deftest test-debounce-delays-value
  (let [[v ms] (elapsed-ms #(deref (debounce (spin :debounced) 100)))]
    (is (= :debounced v))
    (is (>= ms 90))))

(deftest test-throttle-returns-value-through-merge
  (is (= :value @(throttle (spin :value) 100 (fn [_ new] new))))
  (is (= [:merged 10] @(throttle (spin 10) 100 (fn [_ new] [:merged new]))))
  (let [[v ms] (elapsed-ms #(deref (throttle (spin :throttled) 10 (fn [_ new] new))))]
    (is (= :throttled v))
    (is (>= ms 90) "10 Hz waits ~100ms")))

(deftest test-timeout-with-deferreds
  (let [d (core/deferred)
        t (timeout d 1000 :fallback)]
    (d :delivered)
    (is (= :delivered @t)))
  (is (= :fallback @(timeout (core/deferred) 50 :fallback))))

(deftest test-merge-intervals
  ;; engine-independent algebra, unchanged
  (testing "nil accumulator"
    (let [r (iv/merge-intervals nil (iv/interval :a :b [{:delta :add :path [0] :value 1}]))]
      (is (= [:a :b 1] [(:old r) (:new r) (count (:deltas r))]))))
  (testing "combines old from acc, new from new"
    (let [r (iv/merge-intervals (iv/interval :a :b [{:delta :add :path [0] :value 1}])
                                (iv/interval :b :c [{:delta :add :path [1] :value 2}]))]
      (is (= [:a :c 2] [(:old r) (:new r) (count (:deltas r))]))))
  (testing "preserves shallow operation order"
    ;; one junction value: equal but distinct ones do not carry deltas (D-V3)
    (let [mid [1]
          r (iv/merge-intervals (iv/interval nil mid [{:delta :add :path [0] :value 1}])
                                (iv/interval mid [] [{:delta :remove :path [0] :old-value 1}]))]
      (is (= [nil [] [:add :remove]] [(:old r) (:new r) (mapv :delta (:deltas r))]))))
  (testing "associative"
    (let [a (iv/interval nil :a [{:delta :add :path [0] :value 1}])
          b (iv/interval :a :b [{:delta :add :path [1] :value 2}])
          c (iv/interval :b :c [{:delta :add :path [2] :value 3}])
          l (iv/merge-intervals (iv/merge-intervals a b) c)
          r (iv/merge-intervals a (iv/merge-intervals b c))]
      (is (= [(:old l) (:new l) (count (:deltas l))] [(:old r) (:new r) (count (:deltas r))])))))

(deftest test-accumulate
  (let [sig (core/signal [1 2 3])
        acc (accumulate sig iv/merge-intervals)]
    (let [r @acc]
      (is (satisfies? iv/PInterval r))
      (is (= [1 2 3] (iv/get-new r)))))
  (let [sig (core/signal [1 2 3])]
    (swap! sig conj 4)
    (is (= [1 2 3 4] (iv/get-new @(accumulate sig iv/merge-intervals))))))

(deftest accumulate-inherits-and-then-isolates-history
  (let [s (core/signal 0)
        history (accumulate s (fn [vs interval] (conj (or vs []) (iv/get-new interval))))
        stop (core/observe! history (fn [_ _]))
        child (core/fork! (core/current-world))]
    (try
      (let [ch (core/in-world child history)
            cs (core/in-world child s)
            unobserve (core/observe! ch (fn [_ _]))]
        (try
          (core/write! cs :child)
          (is (= [0 :child] (core/value ch 2000 ::timeout)))
          (core/write! s :parent)
          (is (= [0 :parent] (core/value history 2000 ::timeout)))
          (finally (unobserve))))
      (finally (core/release-world! child) (stop)))))

(deftest relieve-ignores-a-replaced-runs-late-delivery
  (let [older (core/deferred) newer (core/deferred) choice (core/signal false)
        source (spin (if (iv/get-new (core/track choice)) (core/await newer) (core/await older)))
        seen (atom []) latest (relieve source)
        stop (core/observe! latest (fn [v err?] (swap! seen conj [v err?])))]
    (try
      (core/write! choice true)
      (core/deliver! newer :new)
      (core/deliver! older :old)
      (is (= [[:new false]] @seen))
      (is (= :new (core/value latest 2000 ::timeout)))
      (finally (stop)))))

(deftest overlapping-relief-in-two-worlds-publishes-each-worlds-value
  ;; Force a switch between a host atom write and the continuation's next
  ;; instruction. The observation also releases the child when the parent
  ;; publishes its result directly without an intermediate atom write.
  (let [source (core/deferred)
        latest (relieve source)
        child (core/fork! (core/current-world))
        child-source (core/in-world child source)
        parent-value (Object.) child-value (Object.)
        parent-published (promise) child-finished (promise)
        parent-result (promise) child-result (promise)
        stop-parent (core/observe! latest (fn [v _]
                                            (deliver parent-result v)
                                            (deliver parent-published true)))
        stop-child (core/observe! (core/in-world child latest) (fn [v _] (deliver child-result v)))
        worker (future
                 (try
                   (when (= true (deref parent-published 5000 ::timeout))
                     (core/deliver! child-source child-value))
                   (finally (deliver child-finished true))))
        publish! reset!]
    (try
      (with-redefs [clojure.core/reset!
                    (fn [a v]
                      (let [ret (publish! a v)]
                        (when (and (instance? clojure.lang.Atom a) (identical? parent-value v))
                          (deliver parent-published true)
                          (is (= true (deref child-finished 5000 ::timeout))))
                        ret))]
        (core/deliver! source parent-value))
      (is (identical? parent-value (deref parent-result 5000 ::timeout)))
      (is (identical? child-value (deref child-result 5000 ::timeout)))
      (finally (deliver parent-published true)
               (deref worker 5000 ::timeout)
               (stop-child) (stop-parent) (core/release-world! child)))))
