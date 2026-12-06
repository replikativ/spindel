(ns org.replikativ.spindel.tests.incremental.swap-test
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.incremental :as ic]
            [org.replikativ.spindel.incremental.deltaable :as d]
            [org.replikativ.spindel.incremental.interval :as iv]))

(deftest source-writes-carry-the-chosen-deltas
  (let [w (core/world {:slice-ms 0})]
    (core/with-world w
      (let [s (core/signal [])
            last-interval (atom nil)
            root (spin (track s))
            stop (core/observe! root (fn [i _] (reset! last-interval i)))]
        (try
          (is (= [:a] (swap! s conj :a)))
          (is (nil? (:deltas @last-interval)))
          (is (= [:a :b] (ic/swap-recording-deltas! s conj :b)))
          (is (= [{:delta :add :path [1] :value :b}] (:deltas @last-interval)))
          (is (= [] (core/swap-deltas! s (fn [_] [[] [:clear]]))))
          (is (= [:clear] (:deltas @last-interval)))
          (finally (stop) (core/release-world! w)))))))

(deftest source-baselines-and-recording-origin
  (let [w (core/world {:slice-ms 0})]
    (core/with-world w
      (let [s (core/signal nil)
            deliveries (atom [])
            root (spin (track s))
            stop (core/observe! root (fn [i _] (swap! deliveries conj i)))
            ops #(-> @deliveries peek :deltas)]
        (try
          (is (nil? (ops)))
          (core/write! s [])
          (is (nil? (ops)))
          (is (= 9 (:old (ic/ireduce + 9 (peek @deliveries)))))
          (ic/swap-recording-deltas! s identity)
          (is (= [] (ops)))
          (ic/swap-recording-deltas! s (constantly (pop (conj (d/deltaable-vector []) :foreign))))
          (is (nil? (ops)))
          (core/host-call! w #(dotimes [i (inc engine/delta-bound)] (ic/swap-recording-deltas! s conj i)))
          (is (nil? (ops)))
          (is (= [] (:old (peek @deliveries))))
          (ic/swap-recording-deltas! s conj :next)
          (is (= [{:delta :add :path [(inc engine/delta-bound)] :value :next}] (ops)))
          (let [before (count @deliveries)]
            (doseq [bad [nil [[]] [[] nil :extra] (list [] nil) [[] '()] [[] {}]]]
              (is (thrown? #?(:clj clojure.lang.ExceptionInfo :cljs js/Error)
                           (core/swap-deltas! s (constantly bad)))))
            (is (= before (count @deliveries))))
          (is (= :next (peek (:new (peek @deliveries)))))
          (core/swap-deltas! s (fn [_] [[] [:clear]]))
          (is (= [:clear] (ops)))
          (finally (stop) (core/release-world! w)))))))

(deftest a-delivery-spanning-a-trailing-no-op-reports-the-change
  ;; a missed advisory no-op: the last write recorded no operations, but the
  ;; delivery spans an earlier change, so it must not certify no change
  (let [w (core/world {:slice-ms 0})]
    (core/with-world w
      (let [s (core/signal [])
            seen (atom [])
            stop (core/observe! (spin (track s)) (fn [i _] (swap! seen conj i)))]
        (try
          (core/host-call! w #(do (ic/swap-recording-deltas! s conj :a) (ic/swap-recording-deltas! s identity)))
          (let [i (peek @seen)]
            (is (= [[] [:a]] [(:old i) (:new i)]))
            (is (= [{:delta :add :path [0] :value :a}] (:deltas i)))
            (is (iv/has-deltas? i))
            (is (false? (iv/no-change? i))))
          (ic/swap-recording-deltas! s identity)
          (let [[i j] (take-last 2 @seen)]
            (is (iv/baseline? j))
            (is (= (:version i) (:old-version j)) "consecutive deliveries chain by version")
            (is (iv/no-change? j))
            (is (false? (iv/has-deltas? j))))
          (let [n (count @seen)]
            (ic/swap-recording-deltas! s identity)
            (is (= n (count @seen))
                "an equal interval at later versions is cut off as before"))
          (finally (stop) (core/release-world! w)))))))

(deftest a-refused-update-leaves-value-and-log-intact
  (let [w (core/world {:slice-ms 0})]
    (core/with-world w
      (let [s (core/signal [])
            seen (atom [])
            stop (core/observe! (spin (track s)) (fn [i _] (swap! seen conj i)))
            refused (atom nil)]
        (try
          (core/host-call! w #(do (ic/swap-recording-deltas! s conj 1)
                                  (try (core/swap-deltas! s (constantly [[:bad] '()]))
                                       (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e
                                         (reset! refused (ex-data e))))
                                  (ic/swap-recording-deltas! s conj 2)))
          (is (= {:type ::core/invalid :reason :delta :op :swap-deltas :expected '[new ops-or-nil]} @refused))
          (is (= [1 2] (:new (peek @seen))))
          (is (= [{:delta :add :path [0] :value 1} {:delta :add :path [1] :value 2}]
                 (:deltas (peek @seen)))
              "the refused update wrote neither a value nor an unknown log entry")
          (finally (stop) (core/release-world! w)))))))

(deftest only-the-invocations-own-wrapper-records
  (let [w (core/world {:slice-ms 0})]
    (core/with-world w
      (let [s (core/signal [:a])
            seen (atom [])
            stop (core/observe! (spin (track s)) (fn [i _] (swap! seen conj i)))
            ops #(:deltas (peek @seen))
            stale (atom nil)]
        (try
          (ic/swap-recording-deltas! s (fn [v] (reset! stale v) (conj v :b)))
          (is (= [{:delta :add :path [1] :value :b}] (ops)) "derived edits record")
          (ic/swap-recording-deltas! s (fn [_] (conj @stale :b)))
          (is (= [:a :b] (:new (peek @seen))))
          (is (nil? (ops)) "an equal-valued wrapper from an earlier invocation records unknown")
          (ic/swap-recording-deltas! s (fn [_] [:a :b :c]))
          (is (nil? (ops)) "a plain replacement records unknown")
          (ic/swap-recording-deltas! s (fn [v] (-> v (conj :d) (with-meta {:m 1}) pop)))
          (is (= [:add :remove] (mapv :delta (ops))) "metadata keeps the recording identity")
          (finally (stop) (core/release-world! w)))))))

(defn- deltas-describe-endpoints?
  "Unknown deltas, or operations that turn the delivered old into new."
  [i]
  (or (nil? (:deltas i))
      (= (:new i) (reduce d/apply-delta (:old i) (:deltas i)))))

(deftest a-write-inside-the-updater-leaves-the-outer-deltas-unknown
  ;; The updater runs inline in the world, so it can write the source it
  ;; updates. Its operations then describe its stale input, not the value
  ;; the write replaces: the outer write records unknown deltas, as a plain
  ;; swap! (whose nested update is lost the same way) always does.
  (let [w (core/world {:slice-ms 0})]
    (core/with-world w
      (let [s (core/signal [])
            seen (atom [])
            stop (core/observe! (spin (track s)) (fn [i _] (swap! seen conj i)))]
        (try
          (doseq [[label outer]
                  [[:swap #(swap! s (fn [v] (ic/swap-recording-deltas! s conj :x) (conj v :y)))]
                   [:incremental-swap #(ic/swap-recording-deltas! s (fn [v] (ic/swap-recording-deltas! s conj :x) (conj v :y)))]
                   [:swap-deltas #(core/swap-deltas! s (fn [v]
                                                         (ic/swap-recording-deltas! s conj :x)
                                                         [(conj v :y) [{:delta :add :path [(count v)] :value :y}]]))]
                   [:nested-swap-deltas #(core/swap-deltas! s (fn [v]
                                                                (core/swap-deltas! s (fn [u] [(conj u :x) [{:delta :add :path [(count u)] :value :x}]]))
                                                                [(conj v :y) [{:delta :add :path [(count v)] :value :y}]]))]]]
            (core/write! s [])
            (outer)
            (let [i (peek @seen)]
              (is (= [[] [:y]] [(:old i) (:new i)]) (str label))
              (is (deltas-describe-endpoints? i) (str label))
              (is (nil? (:deltas i)) (str label))))
          (testing "an updater that writes another source still records"
            (let [other (core/signal 0)]
              (ic/swap-recording-deltas! s (fn [v] (core/write! other 1) (conj v :z)))
              (is (= [{:delta :add :path [1] :value :z}] (:deltas (peek @seen))))))
          (finally (stop) (core/release-world! w)))))))
