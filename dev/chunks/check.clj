;; clojure -M:chunk-experiment dev/chunks/check.clj
(ns check
  (:require [clojure.test :refer [deftest is run-tests]]
            [is.simm.partial-cps.sequence :as ps]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.experiment.chunks :as c]))

(defmacro with-world [[w expr] & body]
  `(let [~w ~expr]
     (try
       (sp/with-world ~w ~@body)
       (finally
         (sp/release-world! ~w)
         (is (true? (sp/await-complete ~w 5000 ::timeout)))))))

(defn source [op]
  (reify
    ps/PAsyncSeq
    (anext [_] (throw (ex-info "unexpected element read" {})))
    ps/PAsyncChunkedSeq
    (achunk-next [_] op)))

(defn result [x] (sp/value x 5000 ::timeout))

(deftest elements-and-pages
  (with-world [w (sp/world)]
    (doseq [xs [[] [nil false 1 2 3] (vec (range 100))]]
      (let [pages (c/vector-pages xs 2)]
        (is (= xs (result (c/fold-pages conj [] pages))))
        (is (= xs (result (sp/reduce conj [] (c/elements pages)))))))))

(deftest early-stop-and-shared-read
  (with-world [w (sp/world)]
    (let [reads (atom 0)
          more (source (fn [ok _] (swap! reads inc) (ok [[3] '(4 5)])))
          pages (c/external-pages (source (fn [ok _] (ok [[nil false 2] more]))))]
      (is (= [nil] (result (c/fold-pages (fn [a x] (reduced (conj a x))) [] pages))))
      (is (zero? @reads))
      (dotimes [_ 2]
        (is (= [nil false 2 3 4 5] (result (c/fold-pages conj [] pages)))))
      (is (= 1 @reads)))))

(deftest failure-is-shared
  (with-world [w (sp/world)]
    (let [reads (atom 0)
          pages (c/external-pages
                 (source (fn [_ fail] (swap! reads inc) (fail (ex-info "read failed" {})))))]
      (dotimes [_ 2]
        (is (thrown-with-msg? Exception #"read failed" (result (c/fold-pages conj [] pages)))))
      (is (= 1 @reads)))))

(deftest fork-during-read
  (with-world [w (sp/world)]
    (let [calls (atom 0)
          a (promise) b (promise)
          pages (c/external-pages
                 (source (fn [ok _] (deliver (if (= 1 (swap! calls inc)) a b) ok))))
          reader (c/fold-pages conj [] pages)
          parent-result (promise)
          _ (sp/value-async reader (fn [v err?] (deliver parent-result [v err?])))
          parent-ok (deref a 5000 nil)]
      (is (fn? parent-ok))
      (with-world [child (sp/fork! w)]
        (let [child-result (promise)]
          (sp/value-async (sp/in-world child reader) (fn [v err?] (deliver child-result [v err?])))
          (let [child-ok (deref b 5000 nil)]
            (is (fn? child-ok))
            (when child-ok (child-ok [[:child] nil]))
            (is (= [[:child] false] (deref child-result 5000 ::timeout)))
            (when parent-ok (parent-ok [[1 2] nil]))
            (is (= [[1 2] false] (deref parent-result 5000 ::timeout)))
            (is (= 2 @calls))))))))

(deftest withdrawing-one-consumer-preserves-the-shared-read
  (with-world [w (sp/world)]
    (let [calls (atom 0)
          started (promise)
          page (source (fn [ok _] (swap! calls inc) (deliver started ok) nil))
          pages (c/external-pages page)
          abandoned (promise)
          remaining (promise)
          withdraw (sp/value-async (c/fold-pages conj [] pages)
                                   (fn [v _] (deliver abandoned v)))
          ok (deref started 5000 nil)]
      (sp/value-async (c/fold-pages conj [] pages) (fn [v err?] (deliver remaining [v err?])))
      (withdraw)
      (is (fn? ok))
      (when ok (ok [[nil false] nil]))
      (is (= [[nil false] false] (deref remaining 5000 ::timeout)))
      (is (not (realized? abandoned)))
      (is (= 1 @calls)))))

(deftest closing-world-waits-for-started-page
  (doseq [reject? [false true]]
    (let [w (sp/world)
          started (promise)
          closed (promise)
          pulls (atom 0)
          tail (source (fn [ok _] (swap! pulls inc) (ok nil)))
          page (source (fn [ok fail] (deliver started [ok fail]) nil))
          reader (sp/with-world w (c/fold-pages conj [] (c/external-pages page)))]
      (sp/on-complete w #(deliver closed true))
      (sp/value-async reader (fn [_ _]))
      (let [[ok fail] (deref started 5000 nil)]
        (sp/release-world! w)
        (is (fn? ok))
        (is (not (realized? closed)))
        (when ok
          (if reject?
            (fail (ex-info "late read failure" {}))
            (ok [[1] tail])))
        (is (true? (deref closed 5000 ::timeout)))
        (is (zero? @pulls))))))

(deftest bounded-host-input
  (with-world [w (sp/world)]
    (doseq [size [1 2 32 128] n [0 1 31 32 33 127 128 129 256 257]]
      (is (= (vec (range n))
             (result (c/bounded-reduce conj [] (take n (iterate inc 0)) size)))))
    (is (= [nil false] (result (c/bounded-reduce conj [] (list nil false) 1))))
    (doseq [n [1 127 128 129 256 257]]
      (let [seen (atom [])
            input (map (fn [x]
                         (when (>= x n) (throw (ex-info "over-read" {})))
                         (swap! seen conj x)
                         x)
                       (iterate inc 0))
            fold (c/bounded-reduce
                  (fn [a x] (if (= (inc x) n) (reduced (conj a x)) (conj a x)))
                  [] input 128)]
        (is (empty? @seen))
        (is (= (vec (range n)) (result fold) (result fold) @seen))))))

(deftest direct-map-shares-demand-and-errors
  (with-world [w (sp/world)]
    (let [seen (atom [])
          p (c/direct-map (fn [x]
                            (swap! seen conj x)
                            (if (= x 2) (throw (ex-info "stop" {})) x))
                          (iterate inc 0))]
      (is (= [] @seen))
      (is (= [0 1] (result (sp/into [] (sp/take 2) p))))
      (is (= [0 1] @seen))
      (dotimes [_ 2]
        (is (thrown-with-msg? Exception #"stop" (result (sp/into [] p)))))
      (is (= [0 1 2] @seen)))))

(deftest synchronous-traversal-in-a-fork
  (with-world [parent (sp/world)]
    (let [xs (take 257 (iterate inc 0))
          calls (atom 0)
          fold (c/bounded-reduce (fn [a x] (swap! calls inc) (+ a x)) 0 xs 128)
          p (c/direct-map inc xs)
          [v tail] (result p)]
      (is (= 1 v))
      (is (zero? @calls))
      (with-world [child (sp/fork! parent)]
        (is (= (reduce + xs) (result (sp/in-world child fold))))
        (is (= 257 @calls))
        (is (= 2 (first (result (sp/in-world child tail))))))
      (is (= (reduce + xs) (result fold) (result fold)))
      (is (= 514 @calls))
      (is (= 2 (first (result tail)))))))

(let [{:keys [fail error]} (run-tests 'check)]
  (when (pos? (+ fail error)) (System/exit 1)))
