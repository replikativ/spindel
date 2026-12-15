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
            (when child-ok (child-ok [[1 2] nil]))
            (is (= [[1 2] false] (deref child-result 5000 ::timeout)))
            (when parent-ok (parent-ok [[1 2] nil]))
            (is (= [[1 2] false] (deref parent-result 5000 ::timeout)))
            (is (= 2 @calls))))))))

(let [{:keys [fail error]} (run-tests 'check)]
  (when (pos? (+ fail error)) (System/exit 1)))
