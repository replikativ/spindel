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
   :gap.

   Further ^:gap witnesses of the same gap follow: a transitive cycle (K
   awaits D, D awaits C; or C creates D, D creates K, K awaits C), a cycle
   inherited by a fork, a cycle whose K holds a resource inside a finally
   region, and a cycle let go before the re-run that would break it. A
   re-run that breaks the cycle while K is still observed is a passing
   control. The generated oracle's `gap-fragments` produce the same shapes."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin track await sleep]]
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

;; ---------------------------------------------------------------------------
;; More witnesses for the same gap (.internal/cycles/design.md). Each ^:gap
;; test fails on the engine as built; the controls beside them pass.

(defn- transitive!
  "C creates two computations in its basis and the observed one reaches C
   only through the other: `:sibling`, K awaits D and D awaits C (both
   created by C); `:nested`, C creates D, D creates K and awaits it, and K
   awaits C (K is in D's basis, not C's). The observed creation is handed
   out through a side cell. Returns its delivered value; keeps no handle."
  [w shape]
  (binding [core/*world* w]
    (let [self (atom nil)
          out (atom nil)
          x (core/signal 0)
          c (spin (let [v (iv/get-new (track x))
                        o (case shape
                            :sibling (let [d (spin (await @self))]
                                       (spin [:k (await d)]))
                            :nested (spin (await (spin [:k (await @self)]))))]
                    (reset! out o)
                    v))
          _ (reset! self c)
          uc (core/observe! c (fn [_ _]))
          _ (core/value c 2000 ::timeout)
          o @out
          uo (core/observe! o (fn [_ _]))
          v (core/value o 2000 ::timeout)]
      (uo) (uc)
      (reset! self nil)
      (reset! out nil)
      v)))

(deftest ^:gap a-transitive-cycle-is-reclaimed
  (doseq [shape [:sibling :nested]]
    (testing (name shape)
      (let [w (core/world {:verify-rows? true})
            baseline (settled-census w)]
        (try
          (is (= [:k 0] (transitive! w shape)))
          (is (= baseline (settled-census w)) "back to the root-scope census")
          (finally (core/release-world! w)))))))

(defn- forked-cycle!
  "C and K (K awaits C) built and observed in `w`, then `w` forks. The
   child writes the tracked signal, so it re-runs its copy of C and adopts
   its copy of K; the parent's rows are untouched. The parent then lets go.
   Returns the child world and what each world delivered; keeps no handle."
  [w back?]
  (binding [core/*world* w]
    (let [self (atom nil)
          k-out (atom nil)
          x (core/signal 0)
          c (spin (let [v (iv/get-new (track x))
                        k (spin [:k (if back? (await @self) :none)])]
                    (reset! k-out k)
                    v))
          _ (reset! self c)
          uc (core/observe! c (fn [_ _]))
          _ (core/value c 2000 ::timeout)
          k @k-out
          uk (core/observe! k (fn [_ _]))
          _ (core/value k 2000 ::timeout)
          child (core/fork! w)
          _ (core/write! (core/in-world child x) 1)
          out {:child (core/value (core/in-world child k) 2000 ::timeout)
               :parent (core/value k 2000 ::timeout)}]
      (uk) (uc)
      (reset! self nil)
      (reset! k-out nil)
      [child out])))

(deftest ^:gap a-cycle-across-a-fork-is-reclaimed-in-each-world
  ;; The fork inherits the observe edges as roots (Z#45); only its release
  ;; withdraws them. The control (K awaits nothing) leaves no row.
  (doseq [back? [false true]]
    (testing (if back? "K awaits C" "control")
      (let [w (core/world {:verify-rows? true})
            baseline (settled-census w)
            [child out] (forked-cycle! w back?)]
        (try
          (is (= (if back? {:child [:k 1] :parent [:k 0]} {:child [:k :none] :parent [:k :none]}) out)
              "the fork re-runs its own copies; the parent's are untouched")
          (let [left (core/release-world! child)]
            (verify/gc-settle! w)
            (is (zero? (left)) "the released fork keeps no row"))
          (is (= baseline (settled-census w)) "the parent is back to the root-scope census")
          (finally (core/release-world! w)))))))

(defn- resource-cycle!
  "K awaits C, then holds a timer (a resource) inside a finally region and
   stays parked on it; C and K are observed, then let go. Returns nothing;
   `fin` counts the finalizer's runs."
  [w back? fin]
  (binding [core/*world* w]
    (let [self (atom nil)
          k-out (atom nil)
          x (core/signal 0)
          c (spin (let [v (iv/get-new (track x))
                        k (spin (try (let [v (if back? (await @self) v)]
                                       (sleep 60000)
                                       [:k v])
                                     (finally (swap! fin inc))))]
                    (reset! k-out k)
                    v))
          _ (reset! self c)
          uc (core/observe! c (fn [_ _]))
          _ (core/value c 2000 ::timeout)
          uk (core/observe! @k-out (fn [_ _]))]
      (core/host-call! w (fn [] nil))
      (uk) (uc)
      (reset! self nil)
      (reset! k-out nil)
      nil)))

(deftest ^:gap a-cycle-holding-a-resource-runs-its-finalizer
  ;; Demotion cancels K's run (§3.3 step 1.3): the timer is cancelled and
  ;; joined (T15) and the finally region runs (B8). The control has no
  ;; back-edge.
  (doseq [back? [false true]]
    (testing (if back? "K awaits C" "control")
      (let [w (core/world {:verify-rows? true})
            baseline (settled-census w)
            fin (atom 0)]
        (try
          (resource-cycle! w back? fin)
          (is (= baseline (settled-census w)) "no run, resource or row is left")
          (is (= 1 @fin) "the finalizer ran once")
          (finally (core/release-world! w)))))))

(defn- rerun-cycle!
  "C creates K (awaiting C) only while the tracked value is even. With
   `:observed`, C re-runs on an odd value while both are observed, so the
   re-run releases K from C's adoption basis before the host lets go. With
   `:released`, the host lets go first, then reads C after the write, and
   that run is the one that stops creating K. Returns
   {:k (K's last value) :c (C's value after the write)} and, for
   `:released`, the census between letting go and the read. Keeps no
   handle of K; returns C's handle for `:released`."
  [w mode]
  (binding [core/*world* w]
    (let [self (atom nil)
          k-out (atom nil)
          x (core/signal 0)
          c (spin (let [v (iv/get-new (track x))]
                    (reset! k-out (when (even? v) (spin [:k (await @self)])))
                    v))
          _ (reset! self c)
          uc (core/observe! c (fn [_ _]))
          _ (core/value c 2000 ::timeout)
          k @k-out
          uk (core/observe! k (fn [_ _]))
          _ (core/value k 2000 ::timeout)]
      (case mode
        :observed (do (core/write! x 1)
                      (let [out {:c (core/value c 2000 ::timeout) :k (core/value k 2000 ::timeout)
                                 :k-created? (some? @k-out)}]
                        (uk) (uc)
                        (reset! self nil)
                        out))
        :released (do (uk) (uc)
                      (reset! self nil)
                      (reset! k-out nil)
                      [c x])))))

(deftest a-re-run-that-stops-creating-the-child-breaks-the-cycle
  ;; Control: the re-run releases K from the adoption basis while K is still
  ;; observed; the remaining references are acyclic, so reference counting
  ;; reclaims both once the host lets go.
  (let [w (core/world {:verify-rows? true})
        baseline (settled-census w)]
    (try
      (is (= {:c 1 :k [:k 1] :k-created? false} (rerun-cycle! w :observed)))
      (is (= baseline (settled-census w)) "back to the root-scope census")
      (finally (core/release-world! w)))))

(defn- released-then-reread!
  "The `:released` case of rerun-cycle!: the census after the host lets go
   (it holds only C's and x's handles), then C's value after a write that
   makes C stop creating K, then the census once those handles are gone."
  [w]
  (let [[mid v] (let [[c x] (rerun-cycle! w :released)
                      mid (settled-census w)]
                  (binding [core/*world* w]
                    (core/write! x 1)
                    [mid (core/value c 2000 ::timeout)]))]
    {:mid mid :c v :end (settled-census w)}))

(deftest ^:gap a-cycle-let-go-before-the-re-run-that-breaks-it-is-reclaimed
  ;; Letting go makes C and K unreachable at once (§3.3): C becomes idle
  ;; (its handle admits it, §3.4) and K, whose handle is gone, is removed;
  ;; neither keeps an edge. The later read validates C, finds x changed and
  ;; re-runs it, and that run creates no K. Today C and K stay non-idle
  ;; until the read: the census in between still has both and their edges.
  (let [w (core/world {:verify-rows? true})
        baseline (settled-census w)]
    (try
      (let [{:keys [mid c end]} (released-then-reread! w)]
        (is (= {:scope 1 :source 1 :computation 1} mid) "C idle, K gone, no edge")
        (is (= 1 c))
        (is (= baseline end) "back to the root-scope census"))
      (finally (core/release-world! w)))))
