(ns org.replikativ.spindel.tests.seq-cljc-test
  "C0 async sequences on both platforms: pull sequences, streams,
   combinators and pub/sub."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as core :refer [task await aseq]]
            [org.replikativ.spindel.seq :as as]
            [org.replikativ.spindel.pubsub :as ps])
  #?(:cljs (:require-macros [org.replikativ.spindel.core :refer [task aseq]])))

(def ^:dynamic *x* :root)
(core/convey *x*)

(defn- now
  "The settled outcome of `h`. CLJS inline worlds without a time
   slice settle synchronously."
  [h]
  #?(:clj (try (core/value h 2000 ::timeout) (catch Exception e [:err (ex-message e)]))
     :cljs (let [a (atom ::pending)]
             (core/value-async h (fn [v err?] (reset! a (if err? [:err (ex-message v)] v))))
             @a)))

;; no time slice: an inline operation completes before it returns however
;; slow the host is (#363's default 5 ms slice can spill a slow turn, and a
;; synchronous read would see it pending)
(defn- in-world [f]
  (let [w (core/world {:slice-ms 0})]
    (try (core/with-world w (f)) (finally (core/release-world! w)))))

(deftest pull-sequences-realize-once
  (in-world
   #(let [calls (atom 0)
          xs (aseq [n 0] (swap! calls inc) (when (< n 3) [n (inc n)]))]
      (is (= [0 1 2] (now (as/into [] xs))))
      (is (= [0 1 2] (now (as/into [] xs))))
      (is (= 4 @calls)))))

(deftest errors-are-memoized
  (in-world
   #(let [xs (aseq [n 0] (if (= n 1) (throw (ex-info "boom" {})) [n (inc n)]))]
      (is (= [:err "boom"] (now (as/into [] xs))))
      (is (= 0 (first (now xs)))))))

(deftest creation-bindings-reach-the-realizer
  (in-world
   #(let [xs (binding [*x* :created] (aseq [n 0] (when (zero? n) [*x* 1])))]
      (is (= [:created] (now (as/into [] xs)))))))

(deftest streams-and-combinators
  (in-world
   #(let [s (core/stream)
          p (core/position s)
          evens (as/into [] (as/filter even? (as/map inc p)))]
      (dotimes [i 6] (core/append! s i))
      (core/close! s)
      (is (= [2 4 6] (now evens)))
      (is (= [[0 1] [2 3] [4 5]] (now (as/into [] (as/partition-all 2 p))))))))

(deftest a-task-reads-a-stream
  (in-world
   #(let [s (core/stream)
          t (task (loop [p (core/position s) acc []]
                    (if-let [[v nx] (await p)] (recur nx (conj acc v)) acc)))]
      (core/append! s :a)
      (core/append! s :b)
      (core/close! s)
      (is (= [:a :b] (now t))))))

(deftest pub-sub
  (in-world
   #(let [bus (core/stream)
          p (ps/pub (core/position bus) :topic)
          a (now (ps/sub p :a))
          r (as/into [] (as/map :v a))]
      (core/append! bus {:topic :a :v 1})
      (core/append! bus {:topic :b :v 2})
      (core/append! bus {:topic :a :v 3})
      (core/close! bus)
      (is (= [1 3] (now r))))))

(deftest vector-positions-share-demand-and-respect-start-order
  (in-world
   (fn []
     (doseq [vector-first? [false true]]
       (let [a (aseq [s nil] [:task nil])
             b (core/from-coll [:vector])
             arms (if vector-first? [b a] [a b])]
         (is (= (if vector-first? :vector :task)
                (now (task (first (core/await-any arms))))))))
     (let [p (core/from-coll [nil false 1])
           seen (atom [])]
       (core/host-call! (core/current-world)
                        (fn []
                          (let [withdraw (core/value-async p (fn [_ _] (swap! seen conj :withdrawn)))]
                            (core/value-async p (fn [v err?] (swap! seen conj [err? (first v)])))
                            (is (false? (core/ready? p)))
                            (withdraw))))
       (is (= [nil false 1] (now (as/into [] p))))
       (is (= [[false nil]] @seen))))))
