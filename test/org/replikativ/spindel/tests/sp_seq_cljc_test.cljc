(ns org.replikativ.spindel.tests.sp-seq-cljc-test
  "The sequence functions of the facade under their Clojure names, on both
   platforms: agreement with clojure.core over collections, the coercion of
   source arguments, lockstep multi-source `map`, `reductions` and `reduce`
   with Clojure semantics."
  (:require [clojure.test :refer [deftest is testing]]
            [is.simm.partial-cps.sequence :as pseq]
            [org.replikativ.spindel.core :as sp]))

(defn- now
  "The settled outcome of `h`; [:err message data] for an error. CLJS inline
   worlds without a time slice settle synchronously."
  [h]
  #?(:clj (try (sp/value h 2000 ::timeout) (catch Exception e [:err (ex-message e) (ex-data e)]))
     :cljs (let [a (atom ::pending)]
             (sp/value-async h (fn [v err?] (reset! a (if err? [:err (ex-message v) (ex-data v)] v))))
             @a)))

(defn- in-world [f]
  (let [w (sp/world {:slice-ms 0})]
    (try (sp/with-world w (f)) (finally (sp/release-world! w)))))

(defn- all [p] (now (sp/into [] p)))

(defn- odd-double [x] (when (odd? x) (* 2 x)))
(defn- self-repeat [x] (repeat x x))
(defn- odd-index [i x] (when (odd? i) [i x]))
(defn- even-num [x] (when (and (number? x) (even? x)) x))

(deftest clojure-names-agree-with-clojure-core
  (in-world
   #(doseq [[label sp-result core-result]
            [["map" (sp/map inc [1 2 3]) (map inc [1 2 3])]
             ["map, lockstep" (sp/map vector [1 2 3] [:a :b]) (map vector [1 2 3] [:a :b])]
             ["map, three" (sp/map + [1 2] [10 20] [100 200 300]) (map + [1 2] [10 20] [100 200 300])]
             ["filter" (sp/filter even? (range 7)) (filter even? (range 7))]
             ["keep" (sp/keep odd-double [1 2 3]) (keep odd-double [1 2 3])]
             ["mapcat" (sp/mapcat self-repeat [0 1 2 3]) (mapcat self-repeat [0 1 2 3])]
             ["mapcat, two" (sp/mapcat list [1 2] [:a :b]) (mapcat list [1 2] [:a :b])]
             ["take" (sp/take 3 (range)) (take 3 (range))]
             ["take 0" (sp/take 0 [1]) (take 0 [1])]
             ["drop" (sp/drop 2 [1 2 3]) (drop 2 [1 2 3])]
             ["take-while" (sp/take-while neg? [-1 -2 0 -3]) (take-while neg? [-1 -2 0 -3])]
             ["partition-all" (sp/partition-all 2 [1 2 3]) (partition-all 2 [1 2 3])]
             ["dedupe" (sp/dedupe [1 1 nil nil 2 1]) (dedupe [1 1 nil nil 2 1])]
             ["concat" (sp/concat [1] nil "ab" '(2)) (concat [1] nil "ab" '(2))]
             ["reductions" (sp/reductions + [1 2 3]) (reductions + [1 2 3])]
             ["reductions, init" (sp/reductions + 10 [1 2]) (reductions + 10 [1 2])]
             ["reductions, empty" (sp/reductions + []) (reductions + [])]
             ["reductions, empty with init" (sp/reductions + 5 []) (reductions + 5 [])]
             ["reductions, reduced"
              (sp/reductions (fn [a x] (if (> a 2) (reduced a) (+ a x))) 1 [2 3 4])
              (reductions (fn [a x] (if (> a 2) (reduced a) (+ a x))) 1 [2 3 4])]
             ["reductions, reduced init" (sp/reductions + (reduced 7) [1]) (reductions + (reduced 7) [1])]
             ["nil elements" (sp/map identity [nil false nil]) (map identity [nil false nil])]
             ["remove" (sp/remove even? (range 7)) (remove even? (range 7))]
             ["drop-while" (sp/drop-while neg? [-1 -2 0 -3]) (drop-while neg? [-1 -2 0 -3])]
             ["drop-while, all" (sp/drop-while neg? [-1 -2]) (drop-while neg? [-1 -2])]
             ["take-nth" (sp/take-nth 3 (range 10)) (take-nth 3 (range 10))]
             ["take-nth 1" (sp/take-nth 1 [1 2]) (take-nth 1 [1 2])]
             ["interpose" (sp/interpose :x [1 2 3]) (interpose :x [1 2 3])]
             ["interpose, one" (sp/interpose :x [1]) (interpose :x [1])]
             ["interpose, empty" (sp/interpose :x []) (interpose :x [])]
             ["map-indexed" (sp/map-indexed vector [:a :b]) (map-indexed vector [:a :b])]
             ["keep-indexed" (sp/keep-indexed odd-index [:a :b :c :d]) (keep-indexed odd-index [:a :b :c :d])]
             ["distinct" (sp/distinct [1 2 1 nil 3 nil 2]) (distinct [1 2 1 nil 3 nil 2])]
             ["partition-by" (sp/partition-by nil? [1 3 nil nil 5 false]) (partition-by nil? [1 3 nil nil 5 false])]
             ["partition-by, empty" (sp/partition-by odd? []) (partition-by odd? [])]
             ["replace" (sp/replace {1 :one nil :none} [1 2 nil 1]) (replace {1 :one nil :none} [1 2 nil 1])]
             ["replace, vector" (sp/replace [:a :b] [0 1 2]) (replace [:a :b] [0 1 2])]
             ["take-last" (sp/take-last 2 (range 5)) (take-last 2 (range 5))]
             ["take-last, more" (sp/take-last 9 [1 2]) (take-last 9 [1 2])]
             ["take-last 0" (sp/take-last 0 [1 2]) (take-last 0 [1 2])]
             ["drop-last" (sp/drop-last [1 2 3]) (drop-last [1 2 3])]
             ["drop-last 2" (sp/drop-last 2 (range 6)) (drop-last 2 (range 6))]
             ["drop-last, more" (sp/drop-last 5 [1 2]) (drop-last 5 [1 2])]
             ["drop-last 0" (sp/drop-last 0 [1 2]) (drop-last 0 [1 2])]
             ["interleave" (sp/interleave [1 2 3] [:a :b :c :d]) (interleave [1 2 3] [:a :b :c :d])]
             ["interleave, three" (sp/interleave [1 2] "ab" [nil nil]) (interleave [1 2] "ab" [nil nil])]
             ["interleave, one" (sp/interleave [1 2]) (interleave [1 2])]
             ["interleave, none" (sp/interleave) (interleave)]
             ["cycle" (sp/take 7 (sp/cycle [1 2 3])) (take 7 (cycle [1 2 3]))]
             ["cycle, empty" (sp/cycle []) (cycle [])]
             ["cycle, nil" (sp/cycle nil) (cycle nil)]
             ["cycle in a lockstep map"
              (sp/map vector (range 5) (sp/cycle [:even :odd]))
              (map vector (range 5) (cycle [:even :odd]))]]]
      (is (sp/handle? sp-result) (str label ": a position"))
      (is (= (vec core-result) (all sp-result)) label))))

(deftest partitions-agree-with-clojure-core
  (in-world
   #(doseq [n [1 2 3]
            step [1 2 3 5]
            xs [[] [1] [1 2] (vec (range 7)) (vec (range 9))]
            :let [label (pr-str n step xs)]]
      (is (= (vec (partition n step xs)) (all (sp/partition n step xs))) (str "partition " label))
      (is (= (vec (partition n step [:p] xs)) (all (sp/partition n step [:p] xs))) (str "partition, pad " label))
      (is (= (vec (partition n step [] xs)) (all (sp/partition n step [] xs))) (str "partition, empty pad " label))
      (is (= (vec (partition-all n step xs)) (all (sp/partition-all n step xs))) (str "partition-all " label))
      (when (= n step)
        (is (= (vec (partition n xs)) (all (sp/partition n xs))) (str "partition, n " label))))))

(deftest terminal-operations-are-computations-with-clojure-semantics
  (in-world
   #(doseq [xs [[] [nil] [1] [1 2 3 4] [false 2 nil 4]]
            :let [label (pr-str xs)]]
      (is (= (first xs) (now (sp/first xs))) (str "first " label))
      (is (= (last xs) (now (sp/last xs))) (str "last " label))
      (is (= (count xs) (now (sp/count xs))) (str "count " label))
      (is (= (some identity xs) (now (sp/some identity xs))) (str "some " label))
      (is (= (some even-num xs) (now (sp/some even-num xs))) (str "some even " label))
      (is (= (every? some? xs) (now (sp/every? some? xs))) (str "every? " label))
      (is (= (group-by boolean xs) (now (sp/group-by boolean xs))) (str "group-by " label))
      (is (= (count xs) (now (sp/count (sp/sequence xs)))) (str "count of a position " label)))))

(deftest new-operations-read-on-demand
  (in-world
   #(let [reads (atom [])
          src (fn [] (reset! reads []) (sp/aseq [n 0] (swap! reads conj n) [n (inc n)]))]
      (is (= 0 (now (sp/first (src)))))
      (is (= [0] @reads) "first reads one element")
      (is (= 3 (now (sp/some (fn [x] (when (= x 3) x)) (src)))))
      (is (= [0 1 2 3] @reads) "some stops at the first truthy value")
      (is (false? (now (sp/every? neg? (src)))))
      (is (= [0] @reads) "every? stops at the first falsy value")
      (is (= [0 3] (all (sp/take 2 (sp/take-nth 3 (src))))))
      (is (= [0 1 2 3] @reads) "take-nth reads the skipped elements of a later read only then")
      (is (= [0 :x 1] (all (sp/take 3 (sp/interpose :x (src))))))
      (is (= [0 1] @reads) "interpose reads an element only for the separator before it")
      (is (= [0 1] (all (sp/take 2 (sp/drop-last 3 (src))))))
      (is (= [0 1 2 3 4] @reads) "drop-last reads n elements ahead")
      (is (= [[0 1 2] [2 3 4]] (all (sp/take 2 (sp/partition 3 2 (src))))))
      (is (= [0 1 2 3 4] @reads) "an overlapping partition reads each element once")
      (is (= [0] (all (sp/take 1 (sp/distinct (src))))))
      (is (= [0] (all (sp/take 1 (sp/remove odd? (src))))))
      (is (= [0 :a 1 :b] (all (sp/take 4 (sp/interleave (src) (sp/cycle [:a :b])))))))))

(deftest cycle-reads-its-source-once
  (in-world
   #(let [reads (atom 0)
          src (sp/aseq [n 0] (swap! reads inc) (when (< n 3) [n (inc n)]))
          c (sp/cycle src)]
      (is (= [0 1 2 0 1 2 0 1] (all (sp/take 8 c))))
      (is (= 4 @reads) "three elements and the end, each read once")
      (is (= [0 1 2 0] (all (sp/take 4 c))) "a position: every reader sees the same elements")
      (is (= 4 @reads)))))

(deftest folds-are-computations-with-clojure-semantics
  (in-world
   #(do
      (is (= [1 2 3] (now (sp/into [] [1 2 3]))) "a fold over a vector is a computation too")
      (is (= #{1 2} (now (sp/into #{} [1 2 1]))))
      (is (= 6 (now (sp/reduce + [1 2 3]))))
      (is (= 0 (now (sp/reduce + []))) "(f) for an empty source")
      (is (= 5 (now (sp/reduce + [5]))))
      (is (= 16 (now (sp/reduce + 10 [1 2 3]))))
      (let [f (fn [a x] (if (= x 2) (reduced (* 100 a)) (+ a x)))]
        (is (= (reduce f 0 [1 2 3]) (now (sp/reduce f 0 [1 2 3]))) "reduced stops and is unwrapped")
        (is (= (reduce f [1 2 3]) (now (sp/reduce f [1 2 3]))))))))

(deftest sources-are-read-lazily
  (in-world
   #(let [realized (atom 0)
          xs (map (fn [x] (swap! realized inc) x) (range 3))
          reads (atom 0)
          counted (sp/aseq [n 0] (swap! reads inc) (when (< n 3) [n (inc n)]))
          p (sp/map inc xs)]
      (is (zero? @realized) "construction realizes nothing")
      (is (= [1 2 3] (all p)))
      (is (= [] (all (sp/take 0 counted))))
      (is (zero? @reads) "(take 0 src) never reads src")
      (is (= [0 1 2] (all (sp/take 3 (sp/map identity (range)))))) "an infinite lazy seq")))

(defn- refusal
  "The ex-data with which reading `(f)` fails: at construction, or at the
   first read of the position it returns."
  [f]
  (try (let [p (f) r (now (sp/take 1 p))]
         (when (and (vector? r) (= :err (first r))) (nth r 2)))
       (catch #?(:clj Exception :cljs :default) e (ex-data e))))

(defrecord Foreign [] pseq/PAsyncSeq (anext [_] (fn [resolve _] (resolve nil))))

(deftest sources-that-are-not-sequences-are-refused
  (in-world
   #(let [s (sp/stream)]
      (doseq [[label x kind] [["signal" (sp/signal 1) :signal]
                              ["deferred" (sp/deferred) :deferred]
                              ["mailbox" (sp/mailbox) :mailbox]
                              ["semaphore" (sp/semaphore 1) :semaphore]
                              ["stream" s :stream]
                              ["computation" (sp/spin 1) :computation]
                              ["task" (sp/task 1) :task]]]
        (let [data (refusal (fn [] (sp/map inc x)))]
          (is (= :sequence (:reason data)) label)
          (is (= kind (:kind data)) label)))
      (is (= :sequence (:reason (refusal (fn [] (sp/map inc (->Foreign))))))
          "a record implementing PAsyncSeq is not read as map entries")
      (doseq [x [42 :k (atom 1) #?(:clj (Object.) :cljs #js {})]]
        (is (= :sequence (:reason (refusal (fn [] (sp/filter any? x))))) (pr-str x)))
      (let [unprintable (reify Object (toString [_] (throw (ex-info "printed" {}))))]
        (is (= :sequence (:reason (refusal (fn [] (sp/map inc unprintable)))))
            "the refusal names the type, it does not print the value")
        (is (= ::sp/unsafe-transducer
               (:type (try (sp/comp unprintable) nil (catch #?(:clj Exception :cljs :default) e (ex-data e)))))))
      (let [p (sp/position s)]
        (sp/append! s 1) (sp/append! s 2) (sp/close! s)
        (is (= [2 3] (all (sp/map inc p))) "a stream's position is read")))))

(deftest multi-source-map-decides-in-input-order
  (doseq [a-first? [true false]]
    (in-world
     #(let [sa (sp/stream)
            a (sp/position sa)
            gate (sp/deferred)
            b (sp/aseq [n 0] (if (zero? n) [n 1] (do (sp/await gate) (throw (ex-info "b failed" {})))))
            ;; both read before either source settles
            ab (sp/task (sp/await (sp/into [] (sp/map vector a b))))
            ba (sp/task (sp/await (sp/into [] (sp/map vector b a))))]
        (sp/append! sa :a0)
        (if a-first?
          (do (sp/close! sa) (sp/deliver! gate :go))
          (do (sp/deliver! gate :go) (sp/close! sa)))
        (testing (if a-first? "a ends before b fails" "b fails before a ends")
          (is (= [[:a0 0]] (now ab)) "a, read first, ends the result")
          (is (= "b failed" (second (now ba))) "b, read first, fails it"))))))

(deftest for-agrees-with-core
  (in-world
   (fn []
     (let [orders [{:id :a :xs [0 1 4 2]} {:id :b :xs []} {:id :c :xs [2 0]}]
           expected (for [{:keys [id xs]} orders
                          [i x] (map-indexed vector xs)
                          :while (< x 4)
                          :let [n (+ i x)]
                          :when (pos? n)
                          y (range n)]
                      [id x y])]
       (is (= (vec expected)
              (all (sp/for [{:keys [id xs]} orders
                            [i x] (map-indexed vector xs)
                            :while (< x 4)
                            :let [n (+ i x)]
                            :when (pos? n)
                            y (range n)]
                     [id x y])))))
     (is (= [nil false 1] (all (sp/for [x [nil false 1]] x))))
     (is (= [] (all (sp/for [x nil] x))))
     (is (= [1] (all (sp/for [x [1 3 2] :while (< x 3)] x))))
     (is (= [2 3] (all (sp/for [x [1 2] :let [x (inc x)] x [x]] x))))
     (is (= [[1 0] [2 0]]
            (all (sp/for [x [1 2 3 1] :while (< x 3)
                          y [0 2 1] :while (< y 2)] [x y])))))))

(deftest for-pulls-only-on-demand-and-shares-its-results
  (in-world
   (fn []
     (let [steps (atom [])
           xs (sp/for [x (do (swap! steps conj :outer) (range))
                       :when (odd? x)
                       y (do (swap! steps conj x) [10 20])]
                (do (swap! steps conj [x y]) [x y]))]
       (is (= [:outer] @steps))
       (is (= [[1 10]] (all (sp/take 1 xs))))
       (is (= [:outer 1 [1 10]] @steps))
       (is (= [[1 10] [1 20] [3 10]] (all (sp/take 3 xs))))
       (is (= [:outer 1 [1 10] [1 20] 3 [3 10]] @steps))
       (is (= [[1 10]] (all (sp/take 1 xs))))))))

(deftest for-vector-demand-and-nested-resumption
  (in-world
   (fn []
     (let [seen (atom [])
           xs (sp/for [x (do (swap! seen conj :source) [nil false 1])
                       :let [v (do (swap! seen conj x) x)]
                       y [0 1]]
                [v y])]
       (is (= [:source] @seen))
       (is (= [[nil 0]] (all (sp/take 1 xs))))
       (is (= [:source nil] @seen))
       (is (= [[nil 0] [nil 1] [false 0] [false 1] [1 0] [1 1]] (all xs)))
       (is (= [:source nil false 1] @seen)))
     (is (= [4999] (all (sp/for [x (vec (range 5000)) :when (= x 4999)] x)))))))

(deftest for-collection-and-mixed-page-boundaries
  (in-world
   (fn []
     (doseq [src [(list 1 nil false 3) "EDN" {:a 1 :b nil} #{1 2 3}
                  (zipmap (range 50) (range 50)) (sorted-set 1 3 2)]]
       (is (= (vec src) (all (sp/for [x src] x)))))
     (let [vs [[0 1] [nil false] []]]
       (is (= vs (all (sp/for [x (sp/from-coll vs)] x)))))
     (doseq [n [0 1 31 32 33 127 128 129]]
       (let [src (concat (list -1) (map identity (range n)) (take 3 (iterate inc n)))]
         (is (= (vec (for [x src :when (odd? x) y [0 1] :while (< y 1)] [x y]))
                (all (sp/for [x src :when (odd? x) y [0 1] :while (< y 1)] [x y])))))))))

(deftest for-chunked-input-does-not-prefetch-effects
  (in-world
   (fn []
     (let [seen (atom [])
           body (atom [])
           src (concat (range 65) (lazy-seq (throw (ex-info "past last chunk" {}))))
           p (sp/for [x src :let [n (do (swap! seen conj x) x)] :when (odd? n)]
               (do (swap! body conj n) (sp/await (sp/task n))))]
       (is (empty? @seen))
       (doseq [n [1 16 17 32]]
         (is (= (vec (range 1 (* n 2) 2)) (all (sp/take n p))))
         (is (= (vec (range (* n 2))) @seen)))
       (is (= [1] (all (sp/take 1 p))))
       (is (= (vec (range 64)) @seen))
       (is (= (vec (range 1 64 2)) @body))))))

(deftest for-forks-in-the-middle-of-an-input-page
  (in-world
   (fn []
     (let [gate (sp/deferred)
           p (sp/for [x (range 70) :when (>= x 14) :while (< x 34)]
               (if (= x 15) (sp/await gate) x))
           result (sp/task (sp/await (sp/into [] p)))
           child (sp/fork! (sp/current-world))]
       (try
         (sp/deliver! (sp/in-world child gate) :child)
         (is (= (assoc (vec (range 14 34)) 1 :child) (now (sp/in-world child result))))
         (sp/deliver! gate :parent)
         (is (= (assoc (vec (range 14 34)) 1 :parent) (now result)))
         (finally (sp/release-world! child)))))))

(deftest for-effects-in-sources-modifiers-and-body
  (in-world
   (fn []
     (let [xs (sp/task
               (sp/for [x (sp/await (sp/task [1 2 3 4]))
                        :let [n (sp/await (sp/task (inc x)))]
                        :while (sp/await (sp/task (< n 5)))
                        :when (sp/await (sp/task (even? n)))
                        y (sp/await (sp/task (range n)))]
                 (sp/await (sp/task [x y]))))]
       (is (= [[1 0] [1 1] [3 0] [3 1] [3 2] [3 3]] (all (now xs))))))))

(deftest for-suspended-in-an-inner-binding-forks-with-its-tail
  (in-world
   (fn []
     (let [gate (sp/deferred)
           xs (sp/for [x [1 2] y [3 4]] (+ x y (sp/await gate)))
           result (sp/task (sp/await (sp/into [] xs)))
           child (sp/fork! (sp/current-world))]
       (try
         (sp/deliver! (sp/in-world child gate) 10)
         (is (= [14 15 15 16] (now (sp/in-world child result))))
         (is (false? (sp/ready? xs)))
         (sp/deliver! gate 0)
         (is (= [4 5 5 6] (now result)))
         (finally (sp/release-world! child)))))))

(defn- offer! [s v]
  ;; Test capacity and delivery at the commit point. An unrelated ingress
  ;; (including GC) can make a host offer return :busy without writing.
  (sp/host-call! (sp/current-world) #(sp/offer! s v)))

(deftest for-preserves-the-source-subscription
  (in-world
   (fn []
     (let [s (sp/stream {:capacity 1 :backpressure :subscribers})
           a (sp/subscribe s)
           b (sp/subscribe s)
           prices (fn [p] (sp/for [n p] (* 10 n)))
           passive (prices (sp/position s))
           left (prices a)
           right (sp/for [factor [10] n b] (* factor n))]
       (try
         (is (= :accepted (offer! s 1)))
         (is (= 10 (first (now passive))))
         (is (= :full (offer! s 2)))
         (is (= 10 (first (now left))))
         (is (= :full (offer! s 2)))
         (is (= 10 (first (now right))))
         (is (= :accepted (offer! s 2)))
         (sp/close! s)
         (is (= [10 20] (all left)))
         (is (= [10 20] (all right)))
         (finally (sp/unsubscribe! a) (sp/unsubscribe! b)))))))

(deftest for-reuses-unchanged-inputs-and-replaces-changed-captures
  (in-world
   (fn []
     (doseq [p [(sp/from-coll [1 2]) [1 2] (range 1 3) (map identity (range 1 3))]]
       (let [refresh (sp/signal 0)
             factor (sp/signal 2)
             calls (atom 0)
             result (sp/spin
                     (sp/track refresh)
                     (let [k (:new (sp/track factor))]
                       (sp/for [x p y [x]]
                         (do (swap! calls inc) (* k y)))))]
         (sp/pin! result)
         (try
           (is (= [2 4] (all (now result))))
           (reset! refresh 1)
           (is (= [2 4] (all (now result))))
           (is (= 2 @calls))
           (reset! factor 3)
           (is (= [3 6] (all (now result))))
           (is (= 4 @calls))
           (finally (sp/unpin! result))))))))

#?(:jolt nil
   :default
   (deftest for-reuses-custom-chunk-reads
     (in-world
      (fn []
        (let [reads (atom 0)
              read-item (fn [] (swap! reads inc) 2)
              c #?(:clj (reify clojure.lang.IChunk
                          (count [_] 1)
                          (nth [_ _] (read-item))
                          (nth [_ _ _] (read-item)))
                   :cljs (reify ICounted
                           (-count [_] 1)
                           IIndexed
                           (-nth [_ _] (read-item))
                           (-nth [_ _ _] (read-item))))
              src (chunk-cons c ())
              factor (sp/signal 2)
              result (sp/spin
                      (let [k (:new (sp/track factor))]
                        (sp/for [x src] (* k x))))]
          (sp/pin! result)
          (try
            (is (= [4] (all (now result))))
            (reset! factor 3)
            (is (= [6] (all (now result))))
            (is (= 1 @reads))
            (finally (sp/unpin! result))))))))

#?(:cljs
   (deftest for-wide-integer-ranges
     (in-world
      (fn []
        (let [n 9007199254740990]
          (is (= [(- n) 0 n] (all (sp/for [x (range (- n) (inc n) n)] x))))
          (is (= [n 0 (- n)] (all (sp/for [x (range n (- (inc n)) (- n))] x)))))))))

(deftest for-large-resident-inputs
  (in-world
   (fn []
     (let [xs (vec (range 513))]
       (doseq [src [xs (set xs) (zipmap xs xs) (apply list xs) (apply str xs)]]
         (is (= (vec src) (all (sp/for [x src] x))))
         (is (= [] (all (sp/for [x src :when false] x)))))))))

#?(:jolt nil
   :default
   (deftest for-rejected-rows-yield-to-other-work
     (in-world
      (fn []
        (let [xs (vec (range 1000))]
          (doseq [src [xs (set xs) (zipmap xs xs) (apply list xs) (apply str xs)]]
            (let [seen (atom 0)
                  observed (atom nil)
                  p (sp/for [x src
                             :when (do
                                     (when (= 1 (swap! seen inc))
                                       (sp/task (reset! observed @seen)))
                                     false)]
                      x)]
              (is (= [] (all p)))
              (is (= (count src) @seen))
              (is (and @observed (< @observed @seen))))))))))

(deftest for-stops-at-the-first-error-and-memoizes-it
  (in-world
   (fn []
     (let [seen (atom [])
           xs (sp/for [x [1 2 3]]
                (do (swap! seen conj x)
                    (if (= x 2) (throw (ex-info "failed" {:x x})) x)))]
       (is (= [1] (all (sp/take 1 xs))))
       (is (= [:err "failed" {:x 2}] (all xs)))
       (is (= [:err "failed" {:x 2}] (all xs)))
       (is (= [1 2] @seen))))))

(deftest for-waits-for-stream-input-and-ends-on-close
  (in-world
   (fn []
     (let [s (sp/stream)
           xs (sp/for [x (sp/position s) :when (odd? x)] (* 2 x))
           result (sp/task (sp/await (sp/into [] xs)))]
       (is (= :stream (:kind (refusal #(sp/for [x s] x)))))
       (is (false? (sp/ready? xs)))
       (is (= :accepted (offer! s 2)))
       (is (false? (sp/ready? xs)))
       (is (= :accepted (offer! s 3)))
       (sp/close! s)
       (is (= [6] (now result)))))))

#?(:clj
   (deftest for-rejects-invalid-bindings-at-expansion
     (doseq [bindings ['(x xs) [] '[x] '[:when x] '[x xs :unless false]]]
       (is (thrown? Exception
                    (macroexpand (list 'org.replikativ.spindel.core/for bindings 'x)))
           (pr-str bindings)))))

(deftest vector-terminal-boundaries
  (in-world
   (fn []
     (doseq [n [0 1 31 32 33 63 64 65 127 128 129 255 256 257]]
       (let [xs (vec (range n))]
         (is (= (reduce + xs) (now (sp/reduce + xs))))
         (is (= xs (all xs)))
         (is (= (into [] (comp (mapcat list) (filter odd?) (partition-all 7)) xs)
                (now (sp/into [] (sp/comp (sp/mapcat list) (sp/filter odd?) (sp/partition-all 7)) xs))))))
     (is (= [nil false [1 2]] (all [nil false [1 2]])))
     (let [v (reduced 42)]
       (is (identical? v (now (sp/reduce + [v])))))
     (doseq [limit [1 31 32 33 63 64 65 127 128 129 255 256 257]]
       (let [xs (vec (range 300))
             check (fn [x] (if (< x limit) x (throw (ex-info "read past limit" {}))))
             f (fn [a x] (let [v (conj a (check x))] (if (= limit (count v)) (reduced v) v)))]
         (is (= (vec (range limit)) (now (sp/reduce f [] xs))))
         (is (= (vec (range limit)) (now (sp/transduce (sp/map check) (completing f) [] xs))))
         (is (= (into [] (comp (take limit) (partition-all 5)) xs)
                (now (sp/into [] (sp/comp (sp/map check) (sp/take limit) (sp/partition-all 5)) xs))))))
     (is (= [0 1 2] (now (sp/into [] (sp/take 3) (range))))))))

(deftest vector-terminal-forks-and-completion
  (in-world
   (fn []
     (let [xs (vec (range 297))
           xf (sp/comp (sp/filter odd?) (sp/map inc) (sp/keep #(when (< % 70) %)))
           rf (fn ([] []) ([a] (conj a :done)) ([a x] (conj a x)))
           h (sp/transduce xf rf xs)
           parts (sp/into [] (sp/partition-all 17) xs)
           child (sp/fork! (sp/current-world))]
       (try
         (doseq [w [child (sp/current-world)]]
           (is (= (conj (vec (range 2 70 2)) :done) (now (sp/in-world w h))))
           (is (= (into [] (partition-all 17) xs) (now (sp/in-world w parts)))))
         (finally (sp/release-world! child))))
     (is (= [81] (now (sp/into [] (apply sp/comp (repeat 80 (sp/map inc))) [1])))))))

(deftest terminal-folds-follow-the-realized-seq
  (in-world
   (fn []
     (doseq [xs [(seq (vec (range 101))) (range 97 -15 -3)
                 (map inc (vec (range 103))) (concat '(nil false) (vec (range 93)) '(:end))
                 (list 1 2 3) "abc" (sorted-set 3 5 2)]]
       (is (= (vec xs) (all xs)))
       (is (= (into [] (partition-all 11) xs)
              (now (sp/into [] (sp/partition-all 11) xs)))))
     (is (= [0 1 2] (now (sp/into [] (sp/take 3) (iterate inc 0)))))
     (let [seen (atom [])
           src (lazy-seq
                (swap! seen conj :head)
                (concat (vec (range 64))
                        (lazy-seq (throw (ex-info "read past last requested chunk" {})))))
           h (sp/into [] (sp/take 64) src)]
       (is (= [] @seen))
       (is (= (vec (range 64)) (now h)))
       (is (= [:head] @seen))))))

#?(:jolt nil
   :default
   (deftest native-chunks-can-exceed-the-checkpoint-size
     (in-world
      (fn []
        (let [b (chunk-buffer 297)
              _ (dotimes [i 297] (chunk-append b i))
              src (chunk-cons (chunk b) (list 297 298))]
          (is (= 44551 (now (sp/reduce + src))))
          (is (= (vec (range 299)) (all src)))
          (is (= [0 127 128 129 255 256 296 297 298]
                 (all (sp/for [x src :when (#{0 127 128 129 255 256 296 297 298} x)] x))))
          (is (= (into [] (comp (take 270) (partition-all 13)) (range 299))
                 (now (sp/into [] (sp/comp (sp/take 270) (sp/partition-all 13)) src))))
          (is (= (vec (range 130))
                 (now (sp/reduce (fn [a x]
                                   (cond
                                     (< x 129) (conj a x)
                                     (= x 129) (reduced (conj a x))
                                     :else (throw (ex-info "read past reduced" {}))))
                                 [] src)))))))))

(deftest unchunked-fold-reruns
  (in-world
   (fn []
     (doseq [fold [(fn [rf xs] (sp/reduce rf 0 xs))
                   (fn [rf xs] (sp/transduce (sp/map identity) (completing rf) 0 xs))
                   (fn [rf xs] (sp/transduce (sp/take 4) (completing rf) 0 xs))]]
       (let [seen (atom [])
             source (map (fn [x] (if (= x 3) (throw (ex-info "source" {:x x})) x))
                         (take 5 (iterate inc 0)))
             h (fold (fn [a x] (swap! seen conj x) (+ a x)) source)]
         (is (= [:err "source" {:x 3}] (now h)))
         (sp/rerun! h)
         (is (= [:err "source" {:x 3}] (now h)))
         (is (= [0 1 2] @seen)))
       (let [seen (atom [])
             h (fold (fn [a x]
                       (swap! seen conj x)
                       (if (and (= x 2) (= 3 (count @seen)))
                         (throw (ex-info "step" {:x x}))
                         (+ a x)))
                     (take 4 (iterate inc 0)))]
         (is (= [:err "step" {:x 2}] (now h)))
         (sp/rerun! h)
         (is (= 6 (now h)))
         (is (= [0 1 2 2 3] @seen))))
     (let [seeds (atom 0)
           h (sp/reduce #(swap! seeds inc) [])]
       (is (= 1 (now h)))
       (sp/rerun! h)
       (is (= 1 (now h)))))))

(deftest unchunked-fold-stops-on-demand
  (in-world
   (fn []
     (doseq [n [1 127 128 129 256 257]]
       (let [src (map (fn [x] (if (< x n) x (throw (ex-info "read too far" {})))) (iterate inc 0))]
         (is (= (vec (range n)) (now (sp/into [] (sp/take n) src))))
         (is (= (vec (range n))
                (now (sp/reduce (fn [a x]
                                  (let [a (conj a x)] (if (= n (count a)) (reduced a) a)))
                                [] src)))))))))

(deftest a-readopted-source-keeps-its-prefix-and-failure
  (in-world
   (fn []
     (let [xf (sp/map identity)
           rf (completing +)]
       (doseq [fold [(fn [n xs] (sp/reduce + n xs))
                     (fn [n xs] (sp/transduce xf rf n xs))]]
         (let [seen (atom [])
               xs (map (fn [x]
                         (swap! seen conj x)
                         (if (= 3 x) (throw (ex-info "source" {:x x})) x))
                       (take 5 (iterate inc 0)))
               trigger (sp/signal 0)
               parent (sp/spin (fold (:new (sp/track trigger)) xs))
               stop (sp/observe! parent (fn [_ _]))]
           (try
             (is (= [:err "source" {:x 3}] (now (now parent))))
             (sp/write! trigger 1)
             (is (= [:err "source" {:x 3}] (now (now parent))))
             (is (= [0 1 2 3] @seen))
             (finally (stop)))))))))

(deftest retrying-completion-keeps-the-final-batch
  (in-world
   (fn []
     (doseq [[xf expected] [[(sp/map identity) (vec (range 130))]
                            [(sp/take 130) (vec (range 130))]
                            [(sp/partition-all 3) (mapv vec (partition-all 3 (range 130)))]]]
       (let [calls (atom 0)
             completions (atom 0)
             rf (fn ([a] (if (= 1 (swap! completions inc))
                           (throw (ex-info "completion" {}))
                           a))
                  ([a x] (swap! calls inc) (conj a x)))
             h (sp/transduce xf rf [] (take 130 (iterate inc 0)))]
         (is (= [:err "completion" {}] (now h)))
         (sp/rerun! h)
         (is (= expected (now h)))
         (is (= 2 @completions))
         (is (= (count expected) @calls)))))))

(deftest retrying-a-stage-flush-keeps-the-final-batch
  (in-world
   (fn []
     (let [seen (atom [])
           rf (fn ([a] a)
                ([a xs]
                 (swap! seen conj xs)
                 (if (and (= [6] xs) (= 3 (count @seen)))
                   (throw (ex-info "flush" {}))
                   (conj a xs))))
           h (sp/transduce (sp/partition-all 3) rf [] (take 7 (iterate inc 0)))]
       (is (= [:err "flush" {}] (now h)))
       (sp/rerun! h)
       (is (= [[0 1 2] [3 4 5] [6]] (now h)))
       (is (= [[0 1 2] [3 4 5] [6] [6]] @seen))))))

(deftest host-eductions-as-sources
  (in-world
   (fn []
     (let [xf (sp/comp (sp/map inc) (sp/partition-all 2))
           xs (eduction xf [1 2 3])]
       (is (= [[2 3] [4]] (into [] xs)))
       (is (= [[2 3] [4]] (all xs)))
       (is (= [2 1] (all (sp/map count xs))))
       (is (= [2 4] (all (sp/for [pair xs] (first pair))))))
     (let [calls (atom 0)
           xs (eduction (map (fn [x] (swap! calls inc) x)) [nil false 2])
           position (sp/sequence xs)]
       (is (zero? @calls))
       (is (= [nil false 2] (all position) (all position)))
       (is (= 3 @calls) "one position shares realized results")
       (is (= [nil false 2] (all xs)))
       (is (= 6 @calls) "a fresh traversal reruns the host transformations"))
     (is (= [] (all (eduction (map inc) []))))
     (is (= [1 3 5] (all (sp/take 3 (eduction (filter odd?) (range)))))))))

#?(:clj
   (deftest a-forked-stateful-sequence-continues-on-its-own-input
     ;; Each world appends its own elements after the fork: a state shared
     ;; between them, or one that missed a world's input, gives a result
     ;; other than clojure.core's over that world's elements.
     (let [before [1 1 3 2] parent-input [5 3 6] child-input [4 2 1 7]]
       (doseq [[label make core-f]
               [["distinct, partition-by" #(sp/partition-by odd? (sp/distinct %))
                 #(vec (partition-by odd? (distinct %)))]
                ["the same as Stages" #(sp/sequence (sp/comp (sp/distinct) (sp/partition-by odd?)) %)
                 #(into [] (comp (distinct) (partition-by odd?)) %)]
                ["map-indexed, interpose, take-nth"
                 #(sp/sequence (sp/comp (sp/map-indexed vector) (sp/interpose :s) (sp/take-nth 2)) %)
                 #(into [] (comp (map-indexed vector) (interpose :s) (take-nth 2)) %)]
                ["drop-last" #(sp/drop-last 2 %) #(vec (drop-last 2 %))]
                ["partition, overlapping and padded" #(sp/partition 3 1 [:p] %) #(mapv vec (partition 3 1 [:p] %))]
                ["take-last" #(sp/take-last 2 %) #(vec (take-last 2 %))]]]
         (let [w (sp/world)]
           (try
             (let [s (sp/with-world w (sp/stream {:capacity :unbounded}))
                   p (sp/with-world w (make (sp/position s)))
                   read-first (sp/with-world w (sp/task (sp/await p)))
                   result (sp/with-world w (sp/task (sp/await (sp/into [] p))))]
               (doseq [x before] (sp/append! s x))
               ;; settled on the elements before the fork (take-last ends
               ;; only with its source, so it has nothing to give yet)
               (when-not (= "take-last" label)
                 (is (some? (sp/value read-first 2000 ::timeout)) label))
               (let [c (sp/fork! w)]
                 (try
                   (let [cs (sp/in-world c s)]
                     (doseq [x child-input] (sp/append! cs x))
                     (sp/close! cs))
                   (doseq [x parent-input] (sp/append! s x))
                   (sp/close! s)
                   (is (= (core-f (concat before parent-input)) (sp/value result 2000 ::timeout)) (str label ": the parent"))
                   (is (= (core-f (concat before child-input)) (sp/value (sp/in-world c result) 2000 ::timeout))
                       (str label ": the child"))
                   (finally (sp/release-world! c)))))
             (finally (sp/release-world! w))))))))

#?(:clj
   (deftest a-rerun-adopts-folds-and-replace-over-the-same-inputs
     ;; A computation re-run by an unrelated signal: a fold or sequence made
     ;; again from the same function and source is adopted, so its function
     ;; is not called again.
     (let [calls (atom 0)
           counted (fn [x] (swap! calls inc) x)
           three? (fn [x] (swap! calls inc) (= x 3))
           not-three? (fn [x] (swap! calls inc) (not= x 3))
           smap {1 :one}
           src [1 2 3]]
       (doseq [[label make expected]
               [["replace" #(sp/into [] (sp/map counted (sp/replace smap src))) [:one 2 3]]
                ["some" #(sp/some three? src) true]
                ["some over a position" #(sp/some three? (sp/map identity src)) true]
                ["every?" #(sp/every? not-three? (sp/map identity src)) false]
                ["group-by" #(sp/group-by counted src) {1 [1] 2 [2] 3 [3]}]
                ["count" #(sp/count (sp/map counted src)) 3]
                ["first" #(sp/first (sp/map counted src)) 1]]]
         (reset! calls 0)
         (let [w (sp/world)]
           (try
             (sp/with-world w
               (let [a (sp/signal 1)
                     c (sp/spin (do (sp/track a) (sp/await (make))))
                     stop (sp/observe! c (fn [_ _]))]
                 (is (= expected (sp/value c 2000 ::timeout)) label)
                 (let [n @calls]
                   (sp/write! a 2)
                   (is (= expected (sp/value c 2000 ::timeout)) label)
                   (is (= n @calls) (str label ": adopted, its function not called again")))
                 (stop)))
             (finally (sp/release-world! w))))))))
