(ns org.replikativ.spindel.tests.basis-cycle-test
  "Witness for spec §10.10: a computation C whose body creates a child
   computation K (a creation in C's basis) that awaits C, a dep back-edge
   from K to C. Rule R is reference counting with no cycle tracer, so this
   checks that the world returns to its root-scope census once the host lets
   go: C observed and settled, then unobserved and every handle dropped.
   The variant re-runs C so that K is adopted across the run.

   Both tests are ^:gap: they fail on the engine as built. After the host
   lets go the census stays at {:scope 1 :source 1 :computation 2 :edge 2}
   instead of {:scope 1}: K's dep edge keeps C's reference count above 0, so
   C is never queued for Rule R, never demoted, and its basis keeps K. The
   spec reclaims both (§3.2 least `live`, §3.3 steps 1.3 and 3, I11a; the
   model's `rule-r` and `step-i11a-total`). Controls with no back-edge (no
   child, a child awaiting nothing, a child awaiting another computation)
   return to {:scope 1}. Pending a design decision; the suite excludes
   :gap."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin track await]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- census [w]
  (verify/gc-settle! w)
  (:rows-by-kind (diag/census w)))

(defn- settled-census
  "The census once it stops changing (bounded), after GC."
  [w]
  (loop [n 0 prev nil]
    (let [c (census w)]
      (if (or (= c prev) (>= n 20)) c (recur (inc n) c)))))

(defn- control!
  "C with a child that has no back-edge (`variant` :none, :no-await or
   :await-other), observed, settled and released; the delivered child value."
  [w variant]
  (binding [core/*world* w]
    (let [k-out (atom nil)
          x (core/signal 0)
          c (spin (let [v (iv/get-new (track x))
                        k (case variant
                            :none nil
                            :no-await (spin [:k 1])
                            :await-other (let [d (spin 5)] (spin [:k (await d)])))]
                    (reset! k-out k)
                    v))
          uc (core/observe! c (fn [_ _]))
          _ (core/value c 2000 ::timeout)
          k @k-out
          uk (when k (core/observe! k (fn [_ _])))
          kv (when k (core/value k 2000 ::timeout))]
      (when uk (uk))
      (uc)
      (reset! k-out nil)
      kv)))

(deftest children-without-a-back-edge-are-reclaimed
  (doseq [[variant expected] [[:none nil] [:no-await [:k 1]] [:await-other [:k 5]]]]
    (testing (name variant)
      (let [w (core/world {:verify-rows? true})
            baseline (settled-census w)]
        (try
          (is (= expected (control! w variant)))
          (is (= baseline (settled-census w)))
          (finally (core/release-world! w)))))))

(defn- run-cycle!
  "Builds C and K in `w`, observes both until settled, optionally re-runs C
   `reruns` times through a tracked signal, then withdraws every observer.
   C hands K out through a side cell, not through its value, so the only
   references between them are C's basis (its creation K) and K's dep edge
   on C. Returns the delivered values; keeps no handle."
  [w reruns]
  (binding [core/*world* w]
    (let [self (atom nil)
          k-out (atom nil)
          x (core/signal 0)
          c (spin (let [v (iv/get-new (track x))
                        ;; K: created in C's basis, awaiting C (back-edge)
                        k (spin [:k (await @self)])]
                    (reset! k-out k)
                    v))
          _ (reset! self c)
          uc (core/observe! c (fn [_ _]))
          _ (core/value c 2000 ::timeout)
          k @k-out
          uk (core/observe! k (fn [_ _]))
          _ (core/value k 2000 ::timeout)]
      (dotimes [i reruns] (core/write! x (inc i)))
      (let [c-now (core/value c 2000 ::timeout)
            k-now @k-out
            out {:adopted? (identical? k k-now) :c-value c-now
                 :k-value (core/value k-now 2000 ::timeout)}]
        (uk) (uc)
        (reset! self nil)
        (reset! k-out nil)
        out))))

(deftest ^:gap a-basis-child-awaiting-its-creator-is-reclaimed
  (let [w (core/world {:verify-rows? true})
        baseline (settled-census w)
        {:keys [k-value]} (run-cycle! w 0)]
    (try
      (is (= [:k 0] k-value) "K awaited C")
      (is (= baseline (settled-census w)) "back to the root-scope census")
      (finally (core/release-world! w)))))

(deftest ^:gap an-adopted-basis-child-awaiting-its-creator-is-reclaimed
  (let [w (core/world {:verify-rows? true})
        baseline (settled-census w)
        {:keys [k-value adopted?]} (run-cycle! w 3)]
    (try
      (is adopted? "C's re-runs adopt K")
      (is (= [:k 3] k-value) "the adopted K follows C's re-runs")
      (is (= baseline (settled-census w)) "back to the root-scope census")
      (finally (core/release-world! w)))))
