(ns org.replikativ.spindel.experiment.workload
  (:require [is.simm.partial-cps.sequence :as ps]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.experiment.chunks :as c]))

(def xs (vec (range 5000)))
(defn step [acc x] (if (odd? x) (conj acc (inc x)) acc))
(def expected (reduce step [] xs))

;; The vector source is entirely resident. Fail if this baseline ever suspends.
(defn- warm-fold []
  (let [result (volatile! ::pending)]
    ((ps/transduce identity (completing step) [] xs)
     #(vreset! result %) (fn [err] (throw err)))
    @result))

(defn- unchunked [] (take (count xs) (iterate inc 0)))
(defn- chunked [] (map identity xs))

;; A handle is read by the host outside the algorithm under test.
(def cases
  [[:core :value #(reduce step [] xs)]
   [:partial-cps :value warm-fold]
   [:sp-single :handle #(sp/reduce step [] xs)]
   [:sp-32 :handle #(c/fold-pages step [] (c/vector-pages xs 32))]
   [:sp-128 :handle #(c/fold-pages step [] (c/vector-pages xs 128))]
   [:positions-128 :handle #(sp/reduce step [] (c/elements (c/vector-pages xs 128)))]
   [:lazy-core :value #(reduce step [] (chunked))]
   [:lazy-sp :handle #(sp/reduce step [] (chunked))]
   [:lazy-bounded :handle #(c/bounded-reduce step [] (chunked) 128)]
   [:single-core :value #(reduce step [] (unchunked))]
   [:single-sp :handle #(sp/reduce step [] (unchunked))]
   [:single-bounded :handle #(c/bounded-reduce step [] (unchunked) 128)]
   [:single-map :handle #(sp/into [] (sp/filter even?) (sp/map inc (unchunked)))]
   [:single-direct-map :handle #(sp/into [] (sp/filter even?) (c/direct-map inc (unchunked)))]
   [:external-32 :handle #(c/fold-pages step [] (c/external-pages xs))]])
