(ns org.replikativ.spindel.tests.facade-seq-test
  "JVM witnesses for the facade's sequence functions: a computation re-run
   with the same sources adopts their sequences, and a handle of an
   unrelated world is refused at construction."
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.incremental.interval :as iv]))

(deftest a-rerun-with-the-same-sources-adopts-the-sequences
  (let [w (sp/world)]
    (try
      (sp/with-world w
        (let [p (sp/from-coll [1 2 3])
              q (sp/from-coll [10 20 30])
              xf (sp/comp (sp/map inc) (sp/filter odd?))
              trigger (sp/signal 0)
              c (sp/spin (iv/get-new (sp/track trigger))
                         [(sp/map inc p) (sp/map + p q) (sp/sequence xf p) (sp/take 2 p) (sp/drop 1 p)
                          (sp/dedupe p) (sp/mapcat list p) (sp/reductions + p) (sp/reductions + 0 p)])
              seen (atom nil)
              unobserve (sp/observe! c (fn [v _] (reset! seen v)))   ; live: its basis is kept
              ids #(mapv sp/position-id (sp/value c 2000 ::timeout))
              before (ids)]
          (sp/write! trigger 1)
          (is (= before (ids)))
          (unobserve)))
      (finally (sp/release-world! w)))))

(deftest a-handle-of-an-unrelated-world-is-refused
  (let [a (sp/world) b (sp/world)]
    (try
      (let [p (sp/with-world a (sp/from-coll [17]))]
        (doseq [f [#(sp/sequence p) #(sp/map identity p) #(sp/take 0 p)]]
          (is (= :lineage (:spindel/invalid (try (sp/with-world b (f)) nil (catch Exception e (ex-data e)))))))
        (is (= [17] (sp/with-world a (sp/value (sp/into [] (sp/map identity p)) 2000 ::timeout)))))
      (finally (sp/release-world! a) (sp/release-world! b)))))
