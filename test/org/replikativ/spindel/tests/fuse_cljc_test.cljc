(ns org.replikativ.spindel.tests.fuse-cljc-test
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as sp #?@(:cljs [:include-macros true])]
            [org.replikativ.spindel.experimental :as exp #?(:clj :refer :cljs :refer-macros) [fuse]]))

(defn- result [h]
  #?(:clj (sp/value h 100 ::waiting)
     :cljs (let [r (atom ::waiting)]
             (sp/value-async h (fn [v failed?] (reset! r (if failed? ::failed v))))
             @r)))

(deftest fused-paths
  (let [w (sp/world {:slice-ms 0})
        xs (vec (range 2051))
        expected (into [] (comp (filter odd?) (map inc)) xs)
        pages (atom 0)
        batches (atom 0)
        reductions (atom 0)
        reduce-fold exp/fold-reduce
        fold exp/fold-pages
        generate exp/fold-generator]
    (try
      (sp/with-world w
        (with-redefs [exp/fold-pages (fn [rf a v] (swap! pages inc) (fold rf a v))
                      exp/fold-reduce (fn [f a project step init] (swap! reductions inc) (reduce-fold f a project step init))
                      exp/fold-generator (fn [rf a f s] (swap! batches inc) (generate rf a f s))]
          (is (= expected (result (fuse (sp/into [] (sp/for [x xs :when (odd? x)] (inc x)))))))
          (is (= expected (result (fuse (sp/into [] (sp/map inc (sp/filter odd? xs)))))))
          (is (= 2 @pages))
          (is (= (reduce + 0 expected) (result (fuse (sp/reduce + 0 (sp/map inc (sp/filter odd? xs)))))))
          (is (= 1 @reductions))
          (is (= 2 @pages))
          (let [seen (atom [])
                visit (fn [x] (swap! seen conj x) x)
                h (fuse (sp/into [] (sp/take 129 (sp/aseq [i 0] [(visit i) (inc i)]))))]
            (is (= 1 @batches))
            (is (empty? @seen))
            (is (= (range 129) (result h) (result h) @seen)))
          (is (= [1] (result (fuse (sp/into [] (sp/for [x [0]] (sp/await (sp/task (inc x)))))))))
          (is (= 2 @pages))))
      (finally (sp/release-world! w)))))

(deftest existing-reader-forks-at-park
  (let [w (sp/world {:slice-ms 0})]
    (try
      (sp/with-world w
        (let [gate (sp/deferred)
              calls (atom 0)
              p (sp/aseq [i 0] (when (zero? i)
                                 (swap! calls inc)
                                 [(sp/await gate) 1]))
              h (fuse (sp/into [] (sp/map inc p)))]
          (is (= ::waiting (result h)))
          (let [child (sp/fork! w)]
            (try
              (sp/deliver! (sp/in-world child gate) 11)
              (is (= [12] (result (sp/in-world child h))))
              (is (= 11 (first (result (sp/in-world child p)))))
              (is (= ::waiting (result h)))
              (sp/deliver! gate 21)
              (is (= [22] (result h)))
              (is (= 21 (first (result p))))
              (is (= 1 @calls))
              (finally (sp/release-world! child))))))
      (finally (sp/release-world! w)))))

(deftest existing-filter-survives-reader-cancellation
  (let [w (sp/world {:slice-ms 0})]
    (try
      (sp/with-world w
        (let [gate (sp/deferred)
              starts (atom [])
              p (sp/aseq [i 0]
                         (when (< i 2)
                           (swap! starts conj i)
                           [(+ i (sp/await gate)) (inc i)]))
              h (fuse (sp/into [] (sp/take 1 (sp/filter odd? p))))
              reader (sp/task (sp/await h))]
          (is (= [0] @starts))
          (sp/cancel-task! reader)
          (sp/deliver! gate 2)
          ;; The filter realizer finishes its first demand independently.
          (is (= [0 1] @starts))
          (is (= [3] (result h)))
          (is (= [0 1] @starts))))
      (finally (sp/release-world! w)))))

(defn- outcome [h]
  #?(:clj (try (result h) (catch clojure.lang.ExceptionInfo _ ::failed))
     :cljs (result h)))

(deftest failed-projection-is-cached
  (doseq [sink [:into :take :reduce]]
    (let [w (sp/world {:slice-ms 0})
          seen (atom [])
          xs (vec (range 1030))
          project (fn [x]
                    (swap! seen conj x)
                    (when (= 1026 x) (throw (ex-info "projection" {})))
                    x)]
      (try
        (sp/with-world w
          (let [h (case sink
                    :into (fuse (sp/into [] (sp/map project xs)))
                    :take (fuse (sp/into [] (sp/take 1029 (sp/map project xs))))
                    :reduce (fuse (sp/reduce + 0 (sp/map project xs))))]
            (is (= ::failed (outcome h)))
            (sp/rerun! h)
            (is (= ::failed (outcome h)))
            (is (= (range 1027) @seen))))
        (finally (sp/release-world! w))))))

(deftest retry-reducer-in-fork
  (doseq [generator? [true false]]
    (let [w (sp/world {:slice-ms 0})
          stop (if generator? 130 1026)
          seen (atom [])
          attempts (atom 0)
          project (fn [x] (swap! seen conj x) (when (< x stop) x))
          rf (fn [a x]
               (cond
                 (some? x) (+ a x)
                 (= 1 (swap! attempts inc)) (throw (ex-info "reducer" {}))
                 :else (reduced a)))]
      (try
        (sp/with-world w
          (let [h (if generator?
                    (fuse (sp/reduce rf 0 (sp/map project (sp/aseq [i 0] [i (inc i)]))))
                    (fuse (sp/reduce rf 0 (sp/map project (vec (range 1030))))))
                expected (reduce + (range stop))]
            (is (= ::failed (outcome h)))
            (let [child (sp/fork! w)]
              (try
                (let [ch (sp/in-world child h)]
                  (sp/rerun! ch)
                  (is (= expected (result ch)))
                  (is (= ::failed (outcome h))))
                (finally (sp/release-world! child))))
            (sp/rerun! h)
            (is (= expected (result h)))
            (is (= 3 @attempts))
            (is (= (range (inc stop)) @seen))))
        (finally (sp/release-world! w))))))

(deftest fallback-keeps-distinct-creation-sites
  ;; Pin across invalidations so the engine can reuse the previous branch.
  ;; The source and captures coincide. Only the source sites distinguish them.
  (let [w (sp/world {:slice-ms 0})]
    (try
      (sp/with-world w
        (let [xs [1 2 3]
              flag (sp/signal true)
              rows (sp/spin
                    (if (:new (sp/track flag))
                      (sp/await (fuse (sp/into [] (sp/for [x xs] (inc x)))))
                      (sp/await (fuse (sp/into [] (sp/for [x xs] (dec x)))))))
              generated (sp/spin
                         (if (:new (sp/track flag))
                           (sp/await (fuse (sp/into [] (sp/aseq [i 0] (when (< i 3) [(inc i) (inc i)])))))
                           (sp/await (fuse (sp/into [] (sp/aseq [i 0] (when (< i 3) [(dec i) (inc i)])))))))]
          (sp/pin! rows)
          (sp/pin! generated)
          (doseq [on? [true false true false]]
            (reset! flag on?)
            (is (= (mapv (if on? inc dec) xs) (result rows)))
            (is (= (mapv (if on? inc dec) (range 3)) (result generated))))))
      (finally (sp/release-world! w)))))
