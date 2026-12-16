(ns spindel.oracle.traversal-test
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.experimental :refer [fuse]]
            [spindel.traversal :as t]))

(defn- model [xs quota]
  (let [pull (fn [i] (t/->Pull (if (< i (count xs)) [0 (nth xs i)] [3]) (inc i) i))
        step (partial t/walk-step pull (partial t/staged-row odd? inc))
        w (t/walk-run step (range (inc (count xs))) (t/->Walk 0 quota nil nil nil))]
    [(mapv :event (reverse (:history w))) (reverse (:output w))]))

(defn- live [xs quota]
  (let [seen (atom [])]
    (letfn [(source [i]
              (lazy-seq
               (swap! seen conj i)
               (when (< i (count xs))
                 (cons (nth xs i) (source (inc i))))))]
      (let [ys (sp/for [x (source 0) :when (odd? x)] (inc x))
            out (sp/value (sp/into [] (sp/take quota ys)) 2000 ::timeout)]
        [@seen out]))))

(deftest demand-prefix
  (let [w (sp/world {:slice-ms 0})]
    (try
      (sp/with-world w
        (doseq [size [0 1 2 31 32 33 65]
                quota [0 1 2 15 16 17 32 33 66]]
          (let [xs (vec (range size))]
            (is (= (model xs quota) (live xs quota)) [size quota]))))
      (finally (sp/release-world! w)))))

(defn- expected-prefix [xs quota bad-p bad-f]
  (let [pull (fn [i] (t/->Pull (if (< i (count xs)) [0 (nth xs i)] [3]) (inc i) i))
        p #(cond (= % bad-p) [2 41] (odd? %) [1] :else [0])
        f #(if (= % bad-f) [1 42] [0 (inc %)])
        step (partial t/walk-step pull (partial t/staged-partial p f))
        w (t/walk-run step (range (inc (count xs))) (t/->Walk 0 quota nil nil nil))]
    [(mapv :event (filter #(= 0 (first (:reply %))) (reverse (:history w))))
     (if (= 2 (first (:stop w))) (second (:stop w)) (reverse (:output w)))]))

(defn- fused-prefix [kind xs quota bad-p bad-f]
  (let [seen (atom [])
        p (fn [x]
            (swap! seen conj x)
            (if (= x bad-p) (throw (ex-info "predicate" {:code 41})) (odd? x)))
        f (fn [x] (if (= x bad-f) (throw (ex-info "projection" {:code 42})) (inc x)))
        h (case kind
            :take (fuse (sp/into [] (sp/take quota (sp/for [x xs :when (p x)] (f x)))))
            :vector (fuse (sp/into [] (sp/for [x xs :when (p x)] (f x))))
            :generator (fuse (sp/into [] (sp/map f (sp/filter p (sp/aseq [i 0]
                                                                    (when (< i (count xs))
                                                                      [(nth xs i) (inc i)])))))))
        result (try (sp/value h 5000 ::timeout)
                    (catch Exception e (:code (ex-data e))))]
    [@seen result]))

(deftest ordered-failure
  (let [w (sp/world {:slice-ms 0})
        xs (vec (range 1030))]
    (try
      (sp/with-world w
        (doseq [[kind quota] [[:take 1] [:take 511] [:take 512] [:take 513] [:take 600]
                                [:vector 600] [:generator 600]]
                [bad-p bad-f] [[0 1] [2 1] [127 129] [128 127] [nil 129] [1023 1023] [1024 1023] [1024 1025]
                               [nil 1025] [nil 1024] [nil nil]]]
          (is (= (expected-prefix xs quota bad-p bad-f)
                 (fused-prefix kind xs quota bad-p bad-f))
              [kind quota bad-p bad-f])))
      (finally (sp/release-world! w)))))

(deftest retry-observations
  (let [w (sp/world {:slice-ms 0})]
    (try
      (sp/with-world w
        (doseq [generator? [true false]
                source-error? [true false]
                bad [1 127 128 129 1023 1024 1025]]
          (let [before (reduce + (range bad))
                mark (if source-error?
                       [3 41]
                       (t/read-link (fn [_] (fn [_] [2])) before bad (inc bad)))
                expected (t/resume-fold (fn [a] (fn [x] [1 (+ a x)])) mark)
                seen (atom [])
                project (fn [x]
                          (swap! seen conj x)
                          (when (and source-error? (= x bad))
                            (throw (ex-info "source" {:code 41})))
                          x)
                first? (atom true)
                rf (fn [a x]
                     (cond
                       (< x bad) (+ a x)
                       (compare-and-set! first? true false) (throw (ex-info "reduce" {:code 42}))
                       :else (reduced (+ a x))))
                h (if generator?
                    (fuse (sp/reduce rf 0 (sp/map project (sp/aseq [i 0] [i (inc i)]))))
                    (fuse (sp/reduce rf 0 (sp/map project (vec (range 1030))))))
                observe #(try [1 (sp/value h 5000 ::timeout)]
                              (catch Exception e [3 (:code (ex-data e))]))]
            (is (= [3 (if source-error? 41 42)] (observe)))
            (sp/rerun! h)
            (is (= expected (observe)))
            (is (= (range (inc bad)) @seen)))))
      (finally (sp/release-world! w)))))

(defn check []
  (let [{:keys [fail error] :as result} (clojure.test/run-tests 'spindel.oracle.traversal-test)]
    (assoc result :status (if (zero? (+ fail error)) :pass :divergence))))
