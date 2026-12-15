(ns org.replikativ.spindel.experiment.chunks
  "Prototype. Only immutable, replayable reads are appropriate here.
  A fork may repeat an outstanding external read. The source must arrange
  for every operation to settle even if a reader is cancelled."
  (:require [is.simm.partial-cps.sequence :as ps]
            [org.replikativ.spindel.core :as sp]))

(defn vector-pages [xs size]
  {:pre [(vector? xs) (pos-int? size)]}
  (sp/aseq [v xs]
    (when (seq v)
      (let [n (min size (count v))]
        [(subvec v 0 n) (subvec v n)]))))

(defn external-pages [src]
  (sp/aseq [p src]
    (when p
      (if (satisfies? ps/PAsyncChunkedSeq p)
        (sp/await-op (ps/achunk-next p))
        (when-let [[v tail] (sp/await-op (ps/anext p))]
          [[v] tail])))))

(defn fold-pages
  "Fold a sequence of pages with a pure step and persistent accumulator.
  Preserve reduced across the page boundary so the next read never starts."
  [f init pages]
  (sp/reduce
   (fn [acc page]
     (let [n (count page)]
       (when (zero? n) (throw (ex-info "Empty page" {})))
       (loop [i 0 acc acc]
         (let [next-acc (f acc (nth page i))]
           (if (or (reduced? next-acc) (= (inc i) n))
             next-acc
             (recur (inc i) next-acc))))))
   init pages))

(defn elements
  "Expose a position per element, retaining the current page until exhausted."
  [pages]
  (sp/aseq [state [pages nil 0]]
    (let [[p page i] state]
      (if (< i (count page))
        [(nth page i) [p page (inc i)]]
        (when-let [[chunk tail] (sp/await p)]
          [(nth chunk 0) [tail chunk 1]])))))
