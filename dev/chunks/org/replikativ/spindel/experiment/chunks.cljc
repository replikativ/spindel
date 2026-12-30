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
  (sp/reduce (partial ps/reduce-chunk f) init pages))

(defn elements
  "Expose a position per element, retaining the current page until exhausted."
  [pages]
  (sp/aseq [state [pages nil 0]]
           (let [[p page i] state]
             (if (< i (count page))
               [(nth page i) [p page (inc i)]]
               (when-let [[chunk tail] (sp/await p)]
                 [(nth chunk 0) [tail chunk 1]])))))

(defn- advance
  "Pull only as far as the reducer requests. Never call next or rest after
  reduced. At the boundary leave the remaining seq unforced."
  [f size [acc xs]]
  (loop [a acc p xs left size]
    (if (zero? left)
      [a [a p]]
      (if-let [s (seq p)]
        (let [r (f a (first s))]
          (if (reduced? r)
            [r nil]
            (recur r (rest s) (dec left))))
        (when (< left size) [a nil])))))

(defn bounded-reduce
  "Experiment for replayable host collections and a pure, synchronous step.
  Each private realization produces an accumulator. Unlike sp/reduce, f runs
  in the root-owned realizer and may finish a batch after reader withdrawal.
  No Spindel positions, external reads or effectful callbacks."
  [f init xs size]
  {:pre [(pos-int? size)]}
  (let [partials (sp/aseq [state [init xs]]
                         (when state (advance f size state)))]
    (sp/reduce (fn [_ a] a) init partials)))

(defn direct-map
  "One observable position per result. Fuse a private synchronous source
  read with its pure mapping step. No input position or speculative mapping."
  [f xs]
  (sp/aseq [p xs]
           (when-let [s (seq p)]
             [(f (first s)) (rest s)])))
