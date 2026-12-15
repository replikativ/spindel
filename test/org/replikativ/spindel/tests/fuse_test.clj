(ns org.replikativ.spindel.tests.fuse-test
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.experimental :refer [fuse]]))

(defmacro in-world [& body]
  `(let [w# (sp/world {:slice-ms 0})]
     (try (sp/with-world w# ~@body)
          (finally (sp/release-world! w#)))))

(defn- read-result [h] (sp/value h 5000 ::timeout))

(deftest vector-pipelines
  (in-world
   (doseq [size [0 1 2 31 32 33 127 128 129 513 1023 1024 1025 2051]]
     (let [xs (vec (range size))
           expected (into [] (for [x xs :when (odd? x)] (inc x)))]
       (is (= expected (read-result (fuse (sp/into [] (sp/for [x xs :when (odd? x)] (inc x)))))))
       (is (= expected (read-result (fuse (sp/into [] (sp/map inc (sp/filter odd? xs)))))))
       (is (= expected (read-result (fuse (sp/into [] (sp/filter even? (sp/map inc xs)))))))
       (is (= (reduce + 0 expected)
              (read-result (fuse (sp/reduce + 0 (sp/map inc (sp/for [x xs :when (odd? x)] x)))))))
       (doseq [n [-1 0 1 31 128 140]]
         (is (= (take n expected)
                (read-result (fuse (sp/into [] (sp/take n (sp/map inc (sp/filter odd? xs)))))))))))
   (is (= [nil false] (read-result (fuse (sp/into [] (sp/for [x [nil false]] x))))))
   (is (= [] (read-result (fuse (sp/into [] (sp/for [x [1 2] :when false] x))))))
   (is (= [1 2] (read-result (fuse (sp/into [] (sp/map deref (sp/map reduced [1 2])))))))))

(deftest demand-and-order
  (in-world
   (let [seen (atom [])
         mark (fn [tag v] (swap! seen conj tag) v)
         result (fuse (sp/into [] (sp/take (mark :n 2)
                                           (sp/filter (mark :pred odd?)
                                                      (sp/map (mark :f #(mark % (inc %)))
                                                              (mark :src [0 1 2 3]))))))]
     (is (= [:n :pred :f :src] @seen))
     (is (= [1 3] (read-result result) (read-result result)))
     (is (= [:n :pred :f :src 0 1 2] @seen)))
   (let [project #(if (> % 2) (throw (ex-info "past end" {})) %)
         rf (fn [a x] (if (= x 2) (reduced a) (conj a x)))]
     (is (= [1] (read-result (fuse (sp/reduce rf [] (sp/map project [1 2 3]))))))
     (is (= [1 2] (read-result (fuse (sp/into [] (sp/take 2 (sp/map project [1 2 3]))))))))))

(deftest same-first-failure
  (in-world
   (doseq [stage [:predicate :projection :reducer] i [0 127 128 130 1023 1024 1025]]
     (let [xs (vec (range 1027))
           run (fn [fast?]
                 (let [calls (atom [])
                       visit (fn [k x]
                               (swap! calls conj [k x])
                               (when (and (= x i) (= stage k))
                                 (throw (ex-info "failed" {:k k :x x})))
                               x)
                       p #(visit :predicate %)
                       f #(visit :projection %)
                       rf (fn [a x] (+ a (visit :reducer x)))
                       h (if fast? (fuse (sp/reduce rf 0 (sp/map f (sp/filter p xs))))
                             (sp/reduce rf 0 (sp/map f (sp/filter p xs))))]
                   (try (read-result h)
                        (catch Exception e [(ex-data e) @calls]))))]
       (let [reference (run false)]
         (is (= {:k stage :x i} (first reference)))
         (is (= reference (run true))))))))

(deftest preserve-realizers
  (in-world
   (let [seen (atom [])]
     (letfn [(xs [i] (lazy-seq (swap! seen conj i) (cons i (xs (inc i)))))]
       (is (= [1 3] (read-result (fuse (sp/into [] (sp/take 2 (sp/filter odd? (xs 0))))))))
       (is (= [0 1 2 3] @seen))))
   (let [s (sp/stream {:capacity 1 :backpressure :subscribers})
         p (sp/subscribe s)
         h (fuse (sp/into [] (sp/take 1 (sp/for [x p] (inc x)))))]
     (is (= :waiting (sp/value h 10 :waiting)))
     (sp/append! s 2)
     (is (= [3] (read-result h)))
     (sp/close! s))
   (let [gate (sp/deferred)
         h (fuse (sp/into [] (sp/for [x [1 2]] (+ x (sp/await gate)))))]
     (is (= :waiting (sp/value h 10 :waiting)))
     (sp/deliver! gate 7)
     (is (= [8 9] (read-result h))))
   (is (= [2 3 4] (read-result (fuse (sp/into [] (sp/for [x [1 2] y [1 2] :when (<= x y)] (+ x y)))))))))

(deftest eligibility
  (in-world
   (let [calls (atom 0)
         fold org.replikativ.spindel.experimental/fold-pages]
     (with-redefs [org.replikativ.spindel.experimental/fold-pages
                   (fn [rf seed xs] (swap! calls inc) (fold rf seed xs))]
       (is (= [2] (read-result (fuse (sp/into [] (sp/map inc [1]))))))
       (is (= [2] (read-result (fuse (sp/into [] (sp/for [x [1]] (inc x)))))))
       (is (= 2 @calls))
       (is (= [2] (read-result (fuse (sp/into [] (sp/map inc '(1)))))))
       (is (= [2] (read-result (fuse (sp/into [] (sp/for [x [1]] (sp/await (sp/task (inc x)))))))))
       (is (= [2] (read-result (sp/spin (sp/await (fuse (sp/into [] (sp/map inc [1]))))))))
       (is (= 2 @calls))))))

(deftest across-pages
  (in-world
   (let [xs (vec (range 4097))
         f (fn [x] (if (> x 1024) (throw (ex-info "overread" {})) x))]
     (is (= (range 1025) (read-result (fuse (sp/into [] (sp/take 1025 (sp/map f xs)))))))
     (is (= 1024 (read-result (fuse (sp/reduce (fn [_ x] (if (= 1024 x) (reduced x) x))
                                               nil (sp/map f xs)))))))))

(deftest parked-comprehension-retains-world-ownership
  (in-world
   (let [gate (sp/deferred)
         h (fuse (sp/into [] (sp/for [x [1 2]] (+ x (sp/await gate)))))]
     (is (= :waiting (sp/value h 10 :waiting)))
     (let [child (sp/fork! (sp/current-world))]
       (try
         (sp/deliver! (sp/in-world child gate) 10)
         (is (= [11 12] (read-result (sp/in-world child h))))
         (is (= :waiting (sp/value h 10 :waiting)))
         (sp/deliver! gate 20)
         (is (= [21 22] (read-result h)))
         (finally (sp/release-world! child)))))))

(deftest private-generator-bounds
  (in-world
   (doseq [n [0 1 127 128 129 256 257]]
     (let [calls (atom [])
           visit (fn [i] (swap! calls conj i) i)
           result (fuse (sp/into [] (sp/take n (sp/map inc (sp/aseq [i 0] [(visit i) (inc i)])))))]
       (is (empty? @calls))
       (is (= (range 1 (inc n)) (read-result result) (read-result result)))
       (is (= (range n) @calls)))
     (is (= (range n) (read-result (fuse (sp/into [] (sp/aseq [i 0] (when (< i n) [i (inc i)]))))))))
   (let [step (fn [i] (if (> i 128) (throw (Exception. "overread")) [i (inc i)]))
         rf (fn [a x] (if (= x 128) (reduced a) (+ a x)))]
     (is (= (reduce + (range 128)) (read-result (fuse (sp/reduce rf 0 (sp/aseq [i 0] (step i))))))))
   (let [step (fn [i] (if (= i 129) (throw (ex-info "stop" {:i i})) [i (inc i)]))
         h (fuse (sp/into [] (sp/aseq [i 0] (step i))))]
     (is (= {:i 129} (try (read-result h) (catch Exception e (ex-data e))))))
   (let [calls (atom [])
         step (fn [x] (swap! calls conj x) x)
         p (sp/aseq [i 0] [(step i) (inc i)])]
     (is (= [1 3] (read-result (fuse (sp/into [] (sp/take 2 (sp/filter odd? p)))))))
     (is (= [0 1 2 3] (read-result (sp/into [] (sp/take 4 p))) @calls)))))

(deftest parked-source-and-fused-consumer
  (in-world
   (let [gate (sp/deferred)
         starts (atom 0)
         h (fuse (sp/into [] (sp/map inc (sp/aseq [i 0]
                                                  (when (zero? i)
                                                    (swap! starts inc)
                                                    [(sp/await gate) 1])))))]
     (is (= :waiting (sp/value h 10 :waiting)))
     (let [child (sp/fork! (sp/current-world))]
       (try
         (sp/deliver! (sp/in-world child gate) 10)
         (is (= [11] (read-result (sp/in-world child h))))
         (is (= :waiting (sp/value h 10 :waiting)))
         (sp/deliver! gate 20)
         (is (= [21] (read-result h)))
         (is (= 1 @starts))
         (finally (sp/release-world! child)))))))

(deftest generator-eligibility
  (in-world
   (let [calls (atom 0)
         fold org.replikativ.spindel.experimental/fold-generator]
     (with-redefs [org.replikativ.spindel.experimental/fold-generator
                   (fn [& args] (swap! calls inc) (apply fold args))]
       (is (= [1 3] (read-result (fuse (sp/into [] (sp/for [x (sp/aseq [i 0] (when (< i 4) [i (inc i)]))
                                                            :when (odd? x)] x))))))
       (is (= 1 @calls))
       (is (= [1] (read-result (fuse (sp/into [] (sp/aseq [i 0] (when (zero? i) [(sp/await (sp/task 1)) 1])))))))
       (is (= [] (read-result (fuse (sp/into [] (sp/take 0 (sp/aseq [i 0] (throw (Exception. "unread")))))))))
       (is (= 1 @calls))))))

(deftest vector-page-isolation
  (in-world
   (let [xs (vec (range 8201))
         expected (into [] (comp (filter odd?) (map inc)) xs)
         h (fuse (sp/into ^{:source :test} [] (sp/for [x xs :when (odd? x)] (inc x))))
         child (sp/fork! (sp/current-world))]
     (try
       (let [left (read-result (sp/in-world child h))
             right (read-result h)]
         (is (= expected left right))
         (is (= {:source :test} (meta left) (meta right)))
         (is (= (conj expected :extra) (conj left :extra)))
         (is (= expected (read-result h))))
       (finally (sp/release-world! child))))
   (let [items [nil false (reduced :data) [1 2] {:a 3}]]
     (is (= items (read-result (fuse (sp/into [] (sp/map identity items)))))))
   (let [xs (vec (range 5000))
         f (fn [x] (if (= x 4097) (throw (ex-info "projection" {:index x})) x))
         h (fuse (sp/into [] (sp/map f xs)))]
     (dotimes [_ 2]
       (is (= {:index 4097} (try (read-result h) (catch Exception e (ex-data e)))))))))

(deftest deep-pipelines-fall-back
  (binding [*ns* (the-ns 'org.replikativ.spindel.tests.fuse-test)]
    (doseq [depth [32 33 256]]
      (let [pipe (nth (iterate #(list 'sp/map 'inc %) [1]) depth)
            form (list 'sp/into [] pipe)]
        (is (= (> depth 32) (= form (macroexpand-1 (list 'fuse form)))))))))
