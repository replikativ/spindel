(ns org.replikativ.spindel.tests.seq-lib-test
  "C0 library: state-passing sequence combinators and pub/sub over streams."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.seq :as as]
            [org.replikativ.spindel.pubsub :as ps]))

(defmacro in-world [& body]
  `(let [w# (core/world)]
     (try (core/with-world w# ~@body)
          (finally (core/release-world! w#)))))

(defn- all [src] (core/value (as/into [] src) 3000 ::timeout))

(deftest pull-combinators
  (in-world
   (let [xs (as/from-coll (range 10))]
     (is (= (range 10) (all xs)))
     (is (= [0 2 4 6 8] (all (as/filter even? xs))))
     (is (= [1 2 3] (all (as/take 3 (as/map inc xs)))))
     (is (= [7 8 9] (all (as/drop 7 xs))))
     (is (= [0 1 2] (all (as/take-while #(< % 3) xs))))
     (is (= [[0 1 2 3] [4 5 6 7] [8 9]] (all (as/partition-all 4 xs))))
     (is (= [1 2 3 1] (all (as/dedupe (as/from-coll [1 1 2 3 3 3 1])))))
     (is (= [0 0 1 3] (all (as/take 4 (as/reductions + 0 xs)))) "init is the first element")
     (is (= [:a :a :b :b] (all (as/mapcat #(repeat 2 %) (as/from-coll [:a :b])))))
     (is (= [:x 1 2] (all (as/concat (as/from-coll [:x]) (as/from-coll []) (as/from-coll [1 2])))))
     (is (= ["0" "2"] (all (as/keep #(when (even? %) (str %)) (as/take 3 xs)))))
     (is (= 45 (core/value (as/reduce + 0 xs) 3000 ::timeout)))
     (is (= (range 10) (all xs)) "the source was never consumed"))))

(deftest merge-by-readiness
  (in-world
   (let [a (core/stream) b (core/stream)
         m (as/merge (core/position a) (core/position b))
         r (as/into [] m)]
     (core/append! a 1) (core/append! b :x) (core/append! a 2)
     (core/close! a) (core/append! b :y) (core/close! b)
     (let [res (core/value r 3000 ::timeout)]
       (is (= #{1 2 :x :y} (set res)))
       (is (= [1 2] (filter number? res)) "per-source order is kept")))))

(deftest latest-skips-to-the-newest
  (in-world
   (let [s (core/stream) p (core/position s)]
     (dotimes [i 5] (core/append! s i))
     (let [[v nx] (core/value (as/latest p) 3000 ::timeout)]
       (is (= 4 v))
       (core/append! s 5) (core/append! s 6)
       (is (= 6 (first (core/value nx 3000 ::timeout)))))
     (is (= [4 5 6] (first (core/value (as/take-latest 3 p) 3000 ::timeout)))))))

(deftest pub-routes-by-topic
  (in-world
   (let [bus (core/stream)
         by-type (ps/pub (core/position bus) :type)
         by-to (ps/pub (core/position bus) :to {:multi? true})
         msgs (core/value (ps/sub by-type :msg) 3000 ::timeout)
         alice (core/value (ps/sub by-to :alice) 3000 ::timeout)
         bob (core/value (ps/sub by-to :bob) 3000 ::timeout)
         ra (as/into [] alice) rb (as/into [] bob) rm (as/into [] (as/map :n msgs))]
     (core/append! bus {:type :msg :to #{:alice} :n 1})
     (core/append! bus {:type :tick :to #{} :n 2})
     (core/append! bus {:type :msg :to #{:alice :bob} :n 3})
     (core/close! bus)
     (is (= [1 3] (core/value rm 3000 ::timeout)))
     (is (= [1 3] (mapv :n (core/value ra 3000 ::timeout))))
     (is (= [3] (mapv :n (core/value rb 3000 ::timeout))))
     (is (nil? (core/value (core/value (ps/sub by-type :late) 3000 ::timeout) 3000 ::timeout))
         "a topic subscribed after the source ended is ended"))))

(deftest a-subscriber-task-in-a-body
  (in-world
   (let [bus (core/stream)
         p (ps/pub (core/position bus) first)
         got (core/deferred)
         subscriber (task (let [pos (await (ps/sub p :a))]
                            (core/deliver! got :subscribed)
                            (loop [pos pos acc []]
                              (if-let [[v nx] (await pos)] (recur nx (conj acc (second v))) acc))))]
     (is (= :subscribed (core/value got 3000 ::timeout)))
     (core/append! bus [:a 1]) (core/append! bus [:b 2]) (core/append! bus [:a 3])
     (core/close! bus)
     (is (= [1 3] (core/value subscriber 3000 ::timeout))))))

;; ---------------------------------------------------------------------------
;; Review findings (c0-review-sol.md)

(defn- weak-row [h] (java.lang.ref.WeakReference. (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0)))

(defn- collected? [^java.lang.ref.WeakReference r]
  (loop [n 0] (cond (nil? (.get r)) true (> n 50) false :else (do (System/gc) (Thread/sleep 10) (recur (inc n))))))

(deftest a-sub-before-the-router-starts-is-served
  (in-world
   (let [s (core/stream)
         t (task (let [p (ps/pub (core/position s) identity)] (await (ps/sub p :a))))]
     (is (core/handle? (core/value t 2000 ::timeout))))))

(deftest a-long-running-task-does-not-retain-the-head-it-captured
  (in-world
   (let [s (core/stream)
         head (core/position s)
         first-row (weak-row head)
         seen (atom 0)
         reader (task (loop [p head] (when-let [[_ nx] (await p)] (swap! seen inc) (recur nx))))]
     (dotimes [i 100] (core/append! s i))
     (is (= 100 @seen))
     (is (collected? first-row) "the task's captures go once its body has started")
     (core/close! s)
     (core/value reader 2000 ::timeout))))

(deftest the-pub-router-keeps-only-tails
  (in-world
   (let [s (core/stream)
         head (core/position s)
         first-row (weak-row head)
         p (ps/pub head :t)
         a (core/value (ps/sub p :a) 2000 ::timeout)
         r (as/into [] a)]
     (dotimes [i 100] (core/append! s {:t :a :i i}))
     (core/close! s)
     (is (= 100 (count (core/value r 2000 ::timeout))))
     (is (collected? first-row) "the router does not hold the source history"))))

(deftest markers-never-collide-with-elements
  (in-world
   (is (= [[:org.replikativ.spindel.seq/end :ok] 1]
          (all (as/merge (as/from-coll [[:org.replikativ.spindel.seq/end :ok] 1])))))
   (is (= [:org.replikativ.spindel.seq/none 1]
          (all (as/dedupe (as/from-coll [:org.replikativ.spindel.seq/none 1])))))
   (let [bus (core/stream)
         p (ps/pub (core/position bus) (constantly :all))
         r (as/into [] (core/value (ps/sub p :all) 2000 ::timeout))]
     (core/append! bus :org.replikativ.spindel.pubsub/end)
     (core/append! bus :after)
     (core/close! bus)
     (is (= [:org.replikativ.spindel.pubsub/end :after] (core/value r 2000 ::timeout))))))

(deftest sliding-reads-keep-their-values-before-a-failure
  (in-world
   (let [s (core/stream) pos (core/position s)]
     (core/append! s 1) (core/append! s 2)
     (core/close! s (ex-info "bad" {}))
     (let [[v nx] (core/value (as/latest pos) 2000 ::timeout)]
       (is (= 2 v))
       (is (thrown-with-msg? Exception #"bad" (core/value nx 2000 ::timeout)) "the error is the next read"))
     (is (= [1 2] (first (core/value (as/take-latest 2 pos) 2000 ::timeout)))))))
