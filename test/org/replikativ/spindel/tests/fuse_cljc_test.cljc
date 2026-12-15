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
        fold exp/fold-pages
        generate exp/fold-generator]
    (try
      (sp/with-world w
        (with-redefs [exp/fold-pages (fn [rf a v] (swap! pages inc) (fold rf a v))
                      exp/fold-generator (fn [rf a f s] (swap! batches inc) (generate rf a f s))]
          (is (= expected (result (fuse (sp/into [] (sp/for [x xs :when (odd? x)] (inc x)))))))
          (is (= expected (result (fuse (sp/into [] (sp/map inc (sp/filter odd? xs)))))))
          (is (= 2 @pages))
          (is (= (reduce + 0 expected) (result (fuse (sp/reduce + 0 (sp/map inc (sp/filter odd? xs)))))))
          (is (= 3 @pages))
          (let [seen (atom [])
                visit (fn [x] (swap! seen conj x) x)
                h (fuse (sp/into [] (sp/take 129 (sp/aseq [i 0] [(visit i) (inc i)]))))]
            (is (= 1 @batches))
            (is (empty? @seen))
            (is (= (range 129) (result h) (result h) @seen)))
          (is (= [1] (result (fuse (sp/into [] (sp/for [x [0]] (sp/await (sp/task (inc x)))))))))
          (is (= 3 @pages))))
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
