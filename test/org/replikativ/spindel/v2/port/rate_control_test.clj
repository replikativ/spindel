(ns org.replikativ.spindel.v2.port.rate-control-test
  "Port of spin/rate_control_test.cljc to v2 (M6 phase A)."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.v2.core :as v2 :refer [spin]]
            [org.replikativ.spindel.v2.combinators :refer [debounce throttle sample relieve timeout sleep accumulate]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(use-fixtures :each (fn [f] (binding [v2/*world* (v2/world)] (f))))

(defn- elapsed-ms [f]
  (let [start (System/currentTimeMillis) v (f)]
    [v (- (System/currentTimeMillis) start)]))

(deftest test-timeout-fast-spin-wins
  (is (= 42 @(timeout (spin 42) 1000 :fallback))))

(deftest test-timeout-fallback-on-slow-spin
  (is (= :fallback @(timeout (sleep 1000 :slow) 50 :fallback))))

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
  (let [d (v2/deferred)
        t (timeout d 1000 :fallback)]
    (d :delivered)
    (is (= :delivered @t)))
  (is (= :fallback @(timeout (v2/deferred) 50 :fallback))))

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
    (let [r (iv/merge-intervals (iv/interval nil [1] [{:delta :add :path [0] :value 1}])
                                (iv/interval [1] [] [{:delta :remove :path [0] :old-value 1}]))]
      (is (= [nil [] [:add :remove]] [(:old r) (:new r) (mapv :delta (:deltas r))]))))
  (testing "associative"
    (let [a (iv/interval nil :a [{:delta :add :path [0] :value 1}])
          b (iv/interval :a :b [{:delta :add :path [1] :value 2}])
          c (iv/interval :b :c [{:delta :add :path [2] :value 3}])
          l (iv/merge-intervals (iv/merge-intervals a b) c)
          r (iv/merge-intervals a (iv/merge-intervals b c))]
      (is (= [(:old l) (:new l) (count (:deltas l))] [(:old r) (:new r) (count (:deltas r))])))))

(deftest test-accumulate
  (let [sig (v2/signal [1 2 3])
        acc (accumulate sig iv/merge-intervals)]
    (let [r @acc]
      (is (satisfies? iv/PInterval r))
      (is (= [1 2 3] (iv/get-new r)))))
  (let [sig (v2/signal [1 2 3])]
    (swap! sig conj 4)
    (is (= [1 2 3 4] (iv/get-new @(accumulate sig iv/merge-intervals))))))

(deftest accumulate-inherits-and-then-isolates-history
  (let [s (v2/signal 0)
        history (accumulate s (fn [vs interval] (conj (or vs []) (iv/get-new interval))))
        stop (v2/observe! history (fn [_ _]))
        child (v2/fork! v2/*world*)]
    (try
      (let [ch (v2/in-world child history)
            cs (v2/in-world child s)
            unobserve (v2/observe! ch (fn [_ _]))]
        (try
          (v2/write! cs :child)
          (is (= [0 :child] (v2/value ch 2000 ::timeout)))
          (v2/write! s :parent)
          (is (= [0 :parent] (v2/value history 2000 ::timeout)))
          (finally (unobserve))))
      (finally (v2/release-world! child) (stop)))))

(deftest relieve-ignores-a-replaced-runs-late-delivery
  (let [older (v2/deferred) newer (v2/deferred) choice (v2/signal false)
        source (spin (if (iv/get-new (v2/track choice)) (v2/await newer) (v2/await older)))
        seen (atom []) latest (relieve source)
        stop (v2/observe! latest (fn [v err?] (swap! seen conj [v err?])))]
    (try
      (v2/write! choice true)
      (v2/deliver! newer :new)
      (v2/deliver! older :old)
      (is (= [[:new false]] @seen))
      (is (= :new (v2/value latest 2000 ::timeout)))
      (finally (stop)))))

(deftest overlapping-relief-in-two-worlds-publishes-each-worlds-value
  ;; Force a switch between a host atom write and the continuation's next
  ;; instruction. The observation also releases the child when the parent
  ;; publishes its result directly without an intermediate atom write.
  (let [source (v2/deferred)
        latest (relieve source)
        child (v2/fork! v2/*world*)
        child-source (v2/in-world child source)
        parent-value (Object.) child-value (Object.)
        parent-published (promise) child-finished (promise)
        parent-result (promise) child-result (promise)
        stop-parent (v2/observe! latest (fn [v _]
                                          (deliver parent-result v)
                                          (deliver parent-published true)))
        stop-child (v2/observe! (v2/in-world child latest) (fn [v _] (deliver child-result v)))
        worker (future
                 (try
                   (when (= true (deref parent-published 5000 ::timeout))
                     (v2/deliver! child-source child-value))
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
        (v2/deliver! source parent-value))
      (is (identical? parent-value (deref parent-result 5000 ::timeout)))
      (is (identical? child-value (deref child-result 5000 ::timeout)))
      (finally (deliver parent-published true)
               (deref worker 5000 ::timeout)
               (stop-child) (stop-parent) (v2/release-world! child)))))
