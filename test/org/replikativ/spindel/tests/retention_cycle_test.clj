(ns org.replikativ.spindel.tests.retention-cycle-test
  "Retention cycles through creations that the spec keeps live, and more
   that it reclaims (§3.2 least `live`, §3.3, §10.10; basis-cycle-test has
   the first shapes). The live ones are cycles of reference counts that a
   root still reaches by a path the counts do not see: Rule R's backward
   search must find that path and keep them. The others are unreachable and
   reclaimed.

(use-fixtures :each modes/both-modes)

   Roots that hold a cycle here: an open explicit scope (§3.1 root 4) whose
   parent is the run scope owning a task that awaits C (scope -> parent,
   scope -> the task runs it owns); a host wait on a sibling task, whose run
   scope's parent is that same run scope; a pending publication (root 6) and
   an unborn instance's pending activation (root 5), which retain the parked
   run's entity. The oracle's savepoint fragments (in its default pool)
   replay these cycles against the model's roots 5 and 6."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.testing.modes :as modes]
            [org.replikativ.spindel.core :as core :refer [spin task track await await-all with-scope savepoint]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- settle! [w]
  (dotimes [_ 3] (core/host-call! w (fn [] nil)) (Thread/sleep 20)))

(defn- census [w]
  (verify/gc-settle! w)
  (:rows-by-kind (diag/census w)))

(defn- settled-census [w]
  (loop [n 0 prev nil]
    (let [c (census w)]
      (if (or (= c prev) (>= n 20)) c (recur (inc n) c)))))

(defn- outcome
  "The value of `h`, or the error it failed with."
  [h]
  (try (core/value h 2000 ::timeout) (catch Exception e e)))

(defn- id [h] (aget ^objects (core/row-of h) rw/ID))

(defn- live-ids
  "IDs of the rows in the reference live set (verify/live)."
  [w]
  (core/host-call! w #(into #{} (keep (fn [r] (when (instance? (Class/forName "[Ljava.lang.Object;") r)
                                                (aget ^objects r rw/ID))))
                            (hs/mkeys (verify/live w)))))

(defn- running? [w h]
  (core/host-call! w #(let [x (core/row-of h)
                            r (if (== rw/T-TASK (long (aget ^objects x rw/TYPE)))
                                (aget ^objects x rw/K-RUN)
                                (aget ^objects x rw/C-RUN))]
                        (boolean (and r (not (== rw/ACT-DONE (long (aget ^objects r rw/R-ACT)))))))))

;; ---------------------------------------------------------------------------
;; Live through scopes

(defn- scope-cycle!
  "C creates task T1 and awaits it. T1 spawns T3, which awaits C, and then
   parks on `gate`: `:explicit` inside an open explicit scope, `:sibling`
   by awaiting a sibling task T4 that awaits the gate. With `:sibling` and
   `held?` the host awaits T4. C is observed, settled and let go. Returns
   the handles and the reference live IDs after the letting go."
  [w shape held?]
  (binding [core/*world* w]
    (let [self (atom nil)
          gate (core/deferred)
          cells {:t1 (atom nil) :t3 (atom nil) :t4 (atom nil)}
          c (spin (let [t1 (task (let [t3 (task (await @self))]
                                   (reset! (:t3 cells) t3)
                                   (case shape
                                     :explicit (with-scope (await gate))
                                     :sibling (let [t4 (task (await gate))]
                                                (reset! (:t4 cells) t4)
                                                (await t4)))
                                   :t1))]
                    (reset! (:t1 cells) t1)
                    (await t1)))
          _ (reset! self c)
          uc (core/observe! c (fn [_ _]))
          _ (settle! w)
          host-wait (when held? (let [p (promise)] (core/value-async @(:t4 cells) (fn [v _] (deliver p v))) p))
          _ (uc)
          _ (settle! w)
          hs (into {:c c :gate gate} (map (fn [[k a]] [k @a])) cells)]
      (assoc hs :live (live-ids w) :host-wait host-wait
             ;; T1 is in C's basis, so its row keeps its captures (§5.2), and
             ;; a re-run of C fills the cells again: emptied before the census,
             ;; or a row would keep its own handle alive
             :clear! #(run! (fn [a] (reset! a nil)) (cons self (vals cells)))))))

(deftest a-cycle-under-an-open-explicit-scope-stays-live
  ;; Witness A of the design review: the open explicit scope is a root; its
  ;; parent is T1's run scope, which keeps T3's run, whose wait edge keeps C.
  (let [w (core/world {:verify-rows? true})
        baseline (settled-census w)]
    (try
      (let [{:keys [c t1 t3 gate live clear!]} (scope-cycle! w :explicit false)]
        (is (every? live (map id [c t1 t3])) "C, T1 and T3 are in live")
        (is (empty? (core/host-call! w #(verify/violations w))))
        (is (every? true? (mapv #(running? w %) [c t1 t3])) "nothing is cancelled")
        (core/deliver! gate :open)
        (is (= :t1 (core/value c 2000 ::timeout)))
        ;; T1's completion cancels its unawaited child T3 (Q10)
        (is (core/cancelled? (outcome t3)))
        (clear!))
      (is (= baseline (settled-census w)))
      (finally (core/release-world! w)))))

(deftest the-reference-graph-shows-the-scope-path
  ;; verify/retention-graph collapsed onto computations, tasks and scopes
  ;; (runs merged into their entities, as a counting mechanism attributes
  ;; references): the open explicit scope is a root, its parent is T1's run
  ;; scope, which holds T3, and T3 holds C.
  (let [w (core/world {:verify-rows? true})]
    (try
      (let [{:keys [c t1 t3 clear!]} (scope-cycle! w :explicit false)
            g (core/host-call! w #(verify/retention-graph w))
            col (verify/collapse g #{rw/T-COMP rw/T-TASK rw/T-SCOPE} :merge-runs)
            explicit (first (filter #(and (= rw/T-SCOPE (get (:type g) %)) (not= % (first (sort (:roots g)))))
                                    (:root col)))
            parent (first (get col explicit))]
        (is (some? explicit) "an open explicit scope is a root")
        (is (contains? (get col parent) (id t3)) "its parent scope holds T3")
        (is (contains? (get col (id t3)) (id c)) "T3 holds C")
        (is (contains? (get col (id c)) (id t1)) "C holds T1 (basis)")
        (is (empty? (core/host-call! w #(verify/retention-violations w col #{rw/T-COMP rw/T-TASK rw/T-SCOPE} :merge-runs)))
            "the reference agrees with itself")
        (clear!))
      (finally (core/release-world! w)))))

(deftest a-cycle-under-a-host-awaited-sibling-stays-live
  ;; The host wait on T4 is a root; T4's run scope has T1's run scope as its
  ;; parent, which keeps T3's run, whose wait edge keeps C.
  (let [w (core/world {:verify-rows? true})
        baseline (settled-census w)]
    (try
      (let [{:keys [c t1 t3 t4 gate live host-wait clear!]} (scope-cycle! w :sibling true)]
        (is (every? live (map id [c t1 t3 t4])) "C, T1, T3 and T4 are in live")
        (is (every? true? (mapv #(running? w %) [c t1 t3 t4])) "nothing is cancelled")
        (core/deliver! gate :open)
        (is (= :open (deref host-wait 2000 ::timeout)))
        (is (= :t1 (core/value c 2000 ::timeout)))
        (is (core/cancelled? (outcome t3)) "cancelled with T1's completion (Q10)")
        (clear!))
      (is (= baseline (settled-census w)))
      (finally (core/release-world! w)))))

(deftest a-cycle-under-an-unawaited-sibling-is-reclaimed
  ;; Without the host wait nothing reaches the scopes: C, T1, T3 and T4 are
  ;; garbage once C is let go (§3.3), so C's run and the tasks are cancelled.
  (let [w (core/world {:verify-rows? true})]
    (try
      (let [{:keys [c t1 t3 t4 live]} (scope-cycle! w :sibling false)]
        (is (not-any? live (map id [c t1 t3 t4])) "the reference has none of them live")
        (is (not-any? true? (mapv #(running? w %) [c t1 t3 t4])) "every run is cancelled"))
      (finally (core/release-world! w)))))

(deftest rule-r-scratch-and-spares-are-world-local
  ;; The backward search's reusable scratch and the queues' spare lists are
  ;; the world's own: a fork starts without its parent's, and a finished
  ;; world (SF2) lets go of its own.
  (let [w (core/world {:verify-rows? true})
        slots [rw/W-RR-SCRATCH rw/W-RQ-SPARE rw/W-PURPLE-SPARE]
        own (fn [x] (mapv #(aget ^objects x %) slots))]
    (try
      (scope-cycle! w :sibling false)
      (let [parent (core/host-call! w #(own w))
            f (core/fork! w)]
        (is (every? some? parent) "the parent's Rule R searched and swapped both queues")
        (is (not-any? true? (map identical? parent (core/host-call! f #(own f))))
            "the fork shares none of them")
        (core/release-world! f)
        (is (true? (core/await-complete f 3000 ::timeout)))
        (is (true? (aget ^objects f rw/W-FINISHED)))
        (is (= [nil nil nil] (own f)) "the finished fork keeps none"))
      (finally (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; A repeated group member

(defn- duplicate-member!
  "P tracks x and creates K, whose body spawns a task T that awaits
   (await-all [K K]) (one wait edge in two member slots) and awaits T, so K
   and T wait on each other. P awaits K while x is 0 and returns x
   otherwise. P is observed; the write makes P stop awaiting K but keep
   creating it. Returns the handles."
  [w]
  (binding [core/*world* w]
    (let [kself (atom nil)
          t-out (atom nil)
          x (core/signal 0)
          p (spin (let [v (iv/get-new (track x))
                        k (spin (let [t (task (await-all [@kself @kself]))]
                                  (reset! t-out t)
                                  (await t)))]
                    (reset! kself k)
                    (if (zero? v) (await k) v)))
          up (core/observe! p (fn [_ _]))]
      (settle! w)
      (core/write! x 1)
      (let [out {:p p :x x :k @kself :t @t-out :stop up
                 ;; K's body captures the cell: emptied before the census, or
                 ;; K's row would keep its own handle alive
                 :clear! #(reset! kself nil)}]
        (reset! t-out nil)
        out))))

(deftest a-repeated-group-member-stays-live-while-its-creator-is
  ;; Witness B of the design review: K is in observed P's basis, so K and
  ;; its task T are live although P no longer awaits K.
  (let [w (core/world {:verify-rows? true})]
    (try
      (let [{:keys [p k t stop]} (duplicate-member! w)
            live (live-ids w)]
        (is (= 1 (core/value p 2000 ::timeout)))
        (is (every? live (map id [p k t])))
        (is (every? true? (mapv #(running? w %) [k t])) "K and T are not cancelled")
        (stop))
      (finally (core/release-world! w)))))

(deftest a-repeated-group-member-cycle-is-reclaimed
  ;; Once P is let go, K and T keep each other (K's basis holds T, T's one
  ;; shared wait edge holds K) and are garbage (§3.3).
  (let [w (core/world {:verify-rows? true})
        baseline (settled-census w)]
    (try
      (let [{:keys [p stop clear!]} (duplicate-member! w)]
        (is (= 1 (core/value p 2000 ::timeout)))
        (stop)
        (clear!))
      (is (= baseline (settled-census w)) "back to the root-scope census")
      (finally (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; Held by a savepoint

(defn- savepoint-cycle!
  "C creates task K and awaits it; K spawns T, which awaits C, then parks at
   a savepoint. The handler keeps the publication. C is observed, settled
   and let go. Returns the handles and the publication."
  [w]
  (let [pub (promise)]
    (core/install-handlers! w {:sp (fn [p] (deliver pub p))})
    (binding [core/*world* w]
      (let [self (atom nil)
            cells {:k (atom nil) :t (atom nil)}
            c (spin (let [k (task (let [t (task (await @self))]
                                    (reset! (:t cells) t)
                                    [:k (savepoint :sp 0)]))]
                      (reset! (:k cells) k)
                      (await k)))
            _ (reset! self c)
            uc (core/observe! c (fn [_ _]))]
        (settle! w)
        (uc)
        (settle! w)
        (reset! self nil)
        (into {:c c :pub (deref pub 2000 nil)
               :clear! #(run! (fn [a] (reset! a nil)) (vals cells))}
              (map (fn [[k a]] [k @a])) cells)))))

(deftest a-cycle-held-by-a-pending-publication-stays-live
  ;; Witness C of the design review: the publication (root 6) retains K;
  ;; K's run scope keeps T's run, whose wait edge keeps C. C is observed
  ;; again before the resume: resumed while nothing else holds it, the run
  ;; would be garbage (§3.3).
  (let [w (core/world {:verify-rows? true})
        baseline (settled-census w)]
    (try
      (let [{:keys [c k t pub clear!]} (savepoint-cycle! w)
            live (live-ids w)]
        (is (some? pub))
        (is (every? live (map id [c k t])) "C, K and T are in live")
        (is (every? true? (mapv #(running? w %) [c k t])) "nothing is cancelled")
        (let [stop (core/observe! c (fn [_ _]))]
          (core/resume! pub 1)
          (is (= [:k 1] (core/value c 2000 ::timeout)) "the parked run continued")
          (is (core/cancelled? (outcome t)) "cancelled with K's completion (Q10)")
          (stop))
        (clear!))
      (is (= baseline (settled-census w)))
      (finally (core/release-world! w)))))

(deftest a-cycle-held-by-a-pending-activation-stays-live
  ;; An unborn instance's pending activation (root 5) retains its copy of K.
  ;; A host item before activation runs Rule R in the instance; the cycle
  ;; must survive it. (Activated while nothing else holds it, the copy would
  ;; be garbage, §3.3.)
  (let [w (core/world {:verify-rows? true})]
    (try
      (let [{:keys [c k t pub clear!]} (savepoint-cycle! w)
            inst (core/instantiate pub)
            s (core/signal inst 0)]
        (core/write! s 1)                ; a host item in the unborn instance
        (is (every? (live-ids inst) (map id [c k t])) "C, K and T are in the instance's live")
        (is (every? true? (mapv #(running? inst (core/in-world inst %)) [c k t])) "nothing is cancelled in the instance")
        (core/release-world! inst)
        (is (every? true? (mapv #(running? w %) [c k t])) "the parent's publication is still pending")
        (let [stop (core/observe! c (fn [_ _]))]
          (core/resume! pub 1)
          (is (= [:k 1] (core/value c 2000 ::timeout)))
          (stop))
        (clear!))
      (finally (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; Two cycle tasks with finalizers

(deftest a-cycle-of-two-tasks-with-finalizers-runs-both
  ;; C creates two tasks that await C inside a finally region, then parks on
  ;; a gate. Let go, all three are garbage: C's run and both tasks are
  ;; cancelled and both finalizers run (cleanup slices in some order, which
  ;; the generated oracle's :creator-task-cycle checks against the model).
  (let [w (core/world {:verify-rows? true})
        baseline (settled-census w)
        fin (atom #{})]
    (try
      (binding [core/*world* w]
        (let [self (atom nil)
              gate (core/deferred)
              x (core/signal 0)
              c (spin (let [v (iv/get-new (track x))]
                        (task (try (await @self) (finally (swap! fin conj 1))))
                        (task (try (await @self) (finally (swap! fin conj 2))))
                        (await gate)
                        v))
              _ (reset! self c)
              uc (core/observe! c (fn [_ _]))]
          (settle! w)
          (uc)
          (reset! self nil)))
      (is (= baseline (settled-census w)) "no run, task or row is left")
      (is (= #{1 2} @fin) "both finalizers ran")
      (finally (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; Forward garbage: the tasks a demoted computation holds

(defn- validity [w h]
  (core/host-call! w #(aget ^objects (core/row-of h) rw/C-VALIDITY)))

(deftest a-task-of-a-let-go-computation-is-cancelled-before-it
  ;; C tracks x, spawns T2 = (task (await g)) and parks on T2; with `cycle?`
  ;; also a task awaiting C (Rule R's backward search finds C, else its count
  ;; drops to 0). Let go, T2 is garbage too: §3.3 cancels it first (step
  ;; 1.2), its cancellation reaches C's parked run and consumes the await,
  ;; and only then is C demoted (step 1.3), keeping the track edge as its
  ;; validity instead of invalidating C (the oracle's :fg-task fragments).
  (doseq [cycle? [false true]]
    (testing (if cycle? "with a task awaiting C" "acyclic")
      (let [w (core/world {:verify-rows? true})
            baseline (settled-census w)]
        (try
          (binding [core/*world* w]
            (let [self (atom nil)
                  g (core/deferred)
                  x (core/signal 3)
                  c (spin (let [v (iv/get-new (track x))]
                            (when cycle? (task (await @self)))
                            (await (task (await g)))
                            v))
                  _ (reset! self c)
                  uc (core/observe! c (fn [_ _]))]
              (settle! w)
              (uc)
              (settle! w)
              (let [v (validity w c)]
                (is (not= :invalid v) "T2's cancellation reached C's parked run first")
                (is (= 1 (count v)) "the track edge is C's validity"))
              (reset! self nil)
              (core/deliver! g 9)
              (is (= 3 (core/value c 2000 ::timeout)))))
          (is (= baseline (settled-census w)) "no run, task or row is left")
          (finally (core/release-world! w)))))))

;; ---------------------------------------------------------------------------
;; A run cancelled inside its own slice

(deftest with-scope-in-a-run-cancelled-during-its-slice-opens-nothing
  ;; C's body lets C go (the host's unobserve, called from the body): C's
  ;; count drops to 0 at that commit and Rule R demotes it, cancelling the
  ;; run whose slice is on the stack. The body then reaches `with-scope`:
  ;; like an effect of a cancelled run it unwinds, and opens no explicit
  ;; scope (an open one would be a root under the cancelled run's scope
  ;; until the run retires).
  (let [w (core/world {:verify-rows? true})
        baseline (settled-census w)
        opened (atom false)]
    (try
      (binding [core/*world* w]
        (let [stop (atom nil)
              g (core/deferred)
              x (core/signal 0)
              c (spin (let [v (iv/get-new (track x))]
                        (when (= 1 v)
                          (@stop)
                          (with-scope (reset! opened true) (await g)))
                        v))
              uc (core/observe! c (fn [_ _]))]
          (is (= 0 (core/value c 2000 ::timeout)))
          (reset! stop uc)
          (core/write! x 1)
          (settle! w)
          (reset! stop nil)))
      (is (false? @opened) "the scope's body never ran")
      (is (= baseline (settled-census w)) "no scope, run or row is left")
      (finally (core/release-world! w)))))

(deftest forward-garbage-two-deep-is-cancelled-in-one-round
  ;; C tracks x, spawns X = (task (await g)), creates D = (spin (await X))
  ;; and awaits D; with `cycle?` also a task awaiting C. Let go, C, D, X
  ;; and their runs are outside `live` together: one round cancels every
  ;; run first, newest first (D's, X's, C's), then demotes. X's
  ;; cancellation finds D's run cancelled already, so it invalidates D
  ;; instead of delivering to it (the oracle's :fg-chain fragments).
  (doseq [cycle? [false true]]
    (testing (if cycle? "with a task awaiting C" "acyclic")
      (let [w (core/world {:verify-rows? true})]
        (try
          (binding [core/*world* w]
            (let [self (atom nil)
                  d-out (atom nil)
                  g (core/deferred)
                  x (core/signal 3)
                  c (spin (let [v (iv/get-new (track x))]
                            (when cycle? (task (await @self)))
                            (let [t (task (await g))
                                  d (spin (await t))]
                              (reset! d-out d)
                              (await d))
                            v))
                  _ (reset! self c)
                  uc (core/observe! c (fn [_ _]))]
              (settle! w)
              (uc)
              (settle! w)
              (is (= :invalid (validity w @d-out)) "X's cancellation invalidated D")
              (reset! self nil)
              (reset! d-out nil)
              (core/deliver! g 9)
              (is (= 3 (core/value c 2000 ::timeout)))))
          ;; D's body holds X's handle; X names C its owner and C's validity
          ;; names D: under the verification registry that keeps X, D's body
          ;; and the sources registered (handles, §3.4), which a host without
          ;; the registry collects. Nothing runs and nothing is left active.
          (let [after (settled-census w)]
            (is (zero? (get after :run 0)) "no run is left")
            (is (zero? (get after :activation 0)) "no activation is left"))
          (finally (core/release-world! w)))))))

;; ---------------------------------------------------------------------------
;; Derived worlds collect inherited garbage first (§8.1 F6)

(defn- comp-field [w h field]
  (core/host-call! w #(aget ^objects (core/row-of h) field)))

(deftest a-fork-collects-inherited-garbage-before-its-first-item
  ;; The parent's pending publication alone holds C, K and T; a fork does not
  ;; inherit publications (§8.1), so there they are garbage. The fork
  ;; collects them at its first gate entry: its first item, observing C,
  ;; finds C demoted and K and T cancelled, and re-runs C.
  (let [w (core/world {:verify-rows? true})]
    (try
      (let [{:keys [c k t pub clear!]} (savepoint-cycle! w)
            f (core/fork! w)
            stop (core/observe! (core/in-world f c) (fn [_ _]))]
        (settle! f)
        (is (every? false? (mapv #(running? f (core/in-world f %)) [k t])) "K and T are done")
        (is (every? core/cancelled? (mapv #(outcome (core/in-world f %)) [k t]))
            "cancelled as garbage before the observe, not failed later by the dormant savepoint")
        (is (every? true? (mapv #(running? w %) [c k t])) "the parent keeps them")
        (stop)
        (core/release-world! f)
        (let [stop (core/observe! c (fn [_ _]))]
          (core/resume! pub 1)
          (is (= [:k 1] (core/value c 2000 ::timeout)))
          (stop))
        (clear!))
      (finally (core/release-world! w)))))

(defn- two-savepoint-cycle!
  "C creates K1 (awaits `g`, then parks at savepoint 1) and K2 (spawns T,
   which awaits C, then parks at savepoint 2) and awaits K1. C is observed,
   let go, and `g` delivered: K1's publication is the last."
  [w]
  (let [pubs (atom [])]
    (core/install-handlers! w {:sp (fn [p] (swap! pubs conj p))})
    (binding [core/*world* w]
      (let [self (atom nil)
            g (core/deferred)
            c (spin (let [k1 (task (do (await g) [:k1 (savepoint :sp 1)]))
                          _k2 (task (let [_t (task (await @self))] [:k2 (savepoint :sp 2)]))]
                      (await k1)))
            _ (reset! self c)
            uc (core/observe! c (fn [_ _]))]
        (settle! w)
        (uc)
        (core/deliver! g 0)
        (settle! w)
        (reset! self nil)
        {:c c :pub (last @pubs)}))))

(deftest an-instance-collects-its-garbage-before-its-activation
  ;; K1's instance holds K1 (its pending activation, root 5) but not K2, T or
  ;; C. They go at the instance's first gate entry, before the activation
  ;; resumes K1. Demoting C cancels K1 (in C's basis) first, whose
  ;; cancellation reaches C's dep edge: C's run is cancelled already, so it
  ;; invalidates C (the model's demote; the epoch steps once).
  (let [w (core/world {:verify-rows? true})]
    (try
      (let [{:keys [c pub]} (two-savepoint-cycle! w)
            e0 (comp-field w c rw/C-EPOCH)
            inst (core/instantiate pub)
            ci (core/in-world inst c)]
        (core/activate! inst 5)
        (settle! inst)
        (is (true? (comp-field inst ci rw/C-IDLE)) "C was demoted before K1 resumed")
        (is (nil? (comp-field inst ci rw/C-RESULT)) "C's run never saw K1's value")
        (is (= (inc e0) (comp-field inst ci rw/C-EPOCH)) "K1's cancellation invalidated C")
        (core/release-world! inst))
      (finally (core/release-world! w)))))

(deftest demoting-cancels-a-held-basis-task-before-the-edges-go
  ;; The same demotion in a root world: K is observed (a root holds it), C
  ;; is let go. Step 1.2 cancels C's run; demoting C cancels K (in its
  ;; basis) before C's edges are removed, so K's cancellation invalidates C:
  ;; the epoch steps once, as in a derived world.
  (let [w (core/world {:verify-rows? true})]
    (try
      (binding [core/*world* w]
        (let [g (core/deferred)
              k-out (atom nil)
              c (spin (let [k (task (await g))] (reset! k-out k) (await k)))
              uc (core/observe! c (fn [_ _]))
              _ (settle! w)
              uk (core/observe! @k-out (fn [_ _]))
              e0 (comp-field w c rw/C-EPOCH)]
          (uc)
          (settle! w)
          (is (true? (comp-field w c rw/C-IDLE)))
          (is (= (inc e0) (comp-field w c rw/C-EPOCH)) "K's cancellation invalidated C")
          (is (core/cancelled? (outcome @k-out)) "K was cancelled with C's demotion")
          (uk)
          (reset! k-out nil)))
      (finally (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; One search memo per Rule R call: live rows are searched again per round

(deftest a-row-found-live-before-a-demotion-is-searched-again
  ;; Y spawns Z = (task (await Y)) and parks on a deferred: Y and Z are a
  ;; cycle. C creates basis task T, which spawns U = (task (await Y)); C
  ;; awaits Y. The host waits on T and lets Y go, then lets C go: the round
  ;; finds Y live through U -> T -> the host wait, and demoting C cancels T
  ;; (step 1.3), so Y loses its last root path inside the same Rule R call.
  ;; The later pass must search Y again and reclaim Y and Z.
  (let [w (core/world {:verify-rows? true})]
    (try
      (binding [core/*world* w]
        (let [yself (atom nil) yh (atom nil) th (atom nil)
              gy (core/deferred) g (core/deferred)
              y (spin (let [_z (task (await @yself))] (await gy)))
              _ (reset! yself y)
              uy (core/observe! y (fn [_ _]))
              _ (settle! w)
              c (spin (let [t (task (let [_u (task (await @yh))] (await g)))]
                        (reset! th t)
                        (await @yh)))
              _ (reset! yh y)
              uc (core/observe! c (fn [_ _]))]
          (settle! w)
          (core/value-async @th (fn [_ _]))
          (settle! w)
          (uy)
          (settle! w)
          (uc)
          (settle! w)
          (is (core/host-call! w #(let [r (core/row-of y)] (boolean (or (aget ^objects r rw/C-IDLE) (aget ^objects r rw/C-DOOMED)))))
              "Y was demoted")
          (is (not (contains? (live-ids w) (id y))) "Y is outside live")
          (reset! yself nil) (reset! yh nil) (reset! th nil)))
      (finally (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; Roots 5 and 6 are not counted

(deftest an-adopted-task-on-a-pending-savepoint-stays-at-count-zero
  ;; C's first run creates K, which parks on a savepoint whose publication
  ;; the handler keeps (root 6). Each re-run cuts before K's creation: K
  ;; moves to the adoption basis, and the next cut drops it from there
  ;; (drop-adoption!), so K's count reaches 0. Root 6 still holds K: it is
  ;; neither cancelled nor seeded as dead. Once the publication resumes,
  ;; nothing holds K any more: it is garbage then (§3.3).
  (let [w (core/world {:verify-rows? true})
        pubs (atom [])]
    (core/install-handlers! w {:sp (fn [p] (swap! pubs conj p))})
    (try
      (binding [core/*world* w]
        (let [s (core/signal 0)
              never (core/deferred)
              k-out (atom nil)
              c (spin (let [v (iv/get-new (track s))]
                        (when (zero? v) (reset! k-out (task [:k (savepoint :sp 0)])))
                        (await never)))
              uc (core/observe! c (fn [_ _]))]
          (settle! w)
          (core/write! s 1)
          (settle! w)
          (core/write! s 2)
          (settle! w)
          (is (= 1 (count @pubs)))
          (is (true? (running? w @k-out)) "K still parks on its savepoint")
          (core/resume! (first @pubs) 7)
          (settle! w)
          (is (core/cancelled? (outcome @k-out)) "unheld once the savepoint fired")
          (uc)
          (reset! k-out nil)))
      (finally (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; E4: an unborn instance runs nothing, also what its first entry collects

(defn- e4-world!
  "K1, a host task, awaits `g` and parks at savepoint 1. C creates K2, which
   spawns T (awaiting C inside a try with a finally) and parks at savepoint
   2: C, K2 and T are held only by K2's publication. Returns K1's
   publication and the list of finalizer runs."
  [w]
  (let [pubs (atom []) fins (atom [])]
    (core/install-handlers! w {:sp (fn [p] (swap! pubs conj p))})
    (binding [core/*world* w]
      (let [self (atom nil)
            g (core/deferred)
            c (spin (let [_k2 (task (let [_t (task (try (await @self) (finally (swap! fins conj :t))))]
                                      [:k2 (savepoint :sp 2)]))]
                      (await (core/deferred))))
            _ (reset! self c)
            uc (core/observe! c (fn [_ _]))
            _k1 (task (do (await g) [:k1 (savepoint :sp 1)]))]
        (settle! w)
        (uc)
        (core/deliver! g 0)
        (settle! w)
        (reset! self nil)
        {:pub (last @pubs) :fins fins}))))

(deftest an-unborn-instance-discarded-runs-no-collected-finalizer
  ;; K1's instance holds K1 (root 5), not C, K2 or T. Its first gate entry
  ;; collects them; discarded unborn, nothing in it runs: T's finally does
  ;; not (E4). The control activates an instance: there T's finally runs.
  (let [w (core/world {:verify-rows? true})]
    (try
      (let [{:keys [pub fins]} (e4-world! w)]
        (let [inst (core/instantiate pub)]
          (core/discard! inst)
          (is (true? (core/await-complete inst 5000 ::timeout)) "the discarded instance completed")
          (settle! w)
          (is (= [] @fins) "discarded unborn: no finalizer ran"))
        (let [inst (core/instantiate pub)]
          (core/activate! inst 5)
          (settle! inst)
          (is (= [:t] @fins) "activated: T's finally ran in the instance")
          (core/release-world! inst)))
      (finally (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; Detach after removal (§3.3 step 2 after step 3; W#6, X#5, Z#23, Z#25)

(deftest a-removed-computations-surviving-task-is-detached
  ;; C awaits lt (a root-scope task waiting on a deferred), then its basis
  ;; task K (on a long timer). Rule R removes C (the release; or its last
  ;; observer let go) while K's run still unwinds (its timer cancelling
  ;; until acknowledged): K must not keep the removed C as its owner (I1).
  ;; Sample 92a of the formal triage; verify flags a dangling owner.
  (doseq [variant [:release :unobserve]]
    (testing (name variant)
      (let [acc (atom [])
            w (core/world {:verify? true :hook (verify/checking-hook acc)})
            [d lt] (binding [core/*world* w] (let [d (core/deferred)] [d (task (await d))]))
            c (binding [core/*world* w]
                (spin (let [k (task (core/sleep 100000) :k)]
                        [(await lt) (await k)])))
            stop (core/observe! c (fn [_ _]))]
        (settle! w)
        (when (= variant :unobserve) (stop) (settle! w))
        (core/release-world! w)
        (is (true? (core/await-complete w 2000 ::timeout)))
        (is (empty? @acc) (str (vec (take 3 @acc))))
        (is (some? d))))))

(deftest idle-validity-does-not-revive-a-removed-debtor
  ;; §3.4 (R#3): C is valid iff every debtor still exists with its recorded
  ;; version. Demotion keeps the signal in C's validity; T19 then removes
  ;; the signal (no handle, no reference). A new observation must re-run C,
  ;; not reactivate it with an edge to the removed row. Same rule in
  ;; production and verify mode.
  (doseq [opts [{} {:verify? true}]]
    (testing (pr-str opts)
      (let [div (atom [])
            w (core/world (cond-> opts (:verify? opts) (assoc :hook (verify/checking-hook div))))
            runs (atom 0)
            seen (atom [])]
        (binding [core/*world* w]
          (let [s (core/signal 7)
                sv (volatile! s)                 ; the body drops it with the handle
                c (spin (swap! runs inc) (if-let [s @sv] (iv/get-new (track s)) :gone))
                un (core/observe! c (fn [v _] (swap! seen conj v)))]
            (un)                                 ; C demotes; its validity names s
            (vreset! sv nil)
            (core/release! s)                    ; T19: Rule R removes s
            (core/observe! c (fn [v _] (swap! seen conj v)))
            (is (= 2 @runs) "C re-runs")
            (is (= [7 :gone] @seen))
            (is (empty? @div) (str "divergences: " (vec (take 2 @div))))))
        (core/release-world! w)))))

(deftest validity-projection-reads-the-entry-shape
  ;; the verify projection and the oracle fixture generators read a
  ;; validity entry [weak-ref version at baseline debtor-id] by its ID
  (let [w (core/world {:verify? true})]
    (binding [core/*world* w]
      (let [s (core/signal 7)
            c (spin (iv/get-new (track s)))
            un (core/observe! c (fn [_ _]))]
        (un)
        (let [[sid v] (core/host-call! w #(vector (aget ^objects (core/row-of s) rw/ID)
                                                  (aget ^objects (core/row-of c) rw/C-VALIDITY)))]
          (is (= [[sid 0]] (verify/validity-projection v))))))
    (core/release-world! w)))

(defn- fork-tracking-setup
  "A fork writes its copy of a signal, observes a computation tracking it
   through a fork handle, then demotes it and drops that handle from the
   body. Returns a weak reference to the fork handle (the root's handle
   stays live)."
  [opts div]
  (let [w (core/world (cond-> opts (:verify? opts) (assoc :hook (verify/checking-hook div))))
        s (core/signal w 7)
        child (core/fork! w)
        a (core/in-world child s)
        slot (volatile! a)
        runs (atom 0)
        seen (atom [])]
    (core/write! a 8)
    (binding [core/*world* child]
      (let [c (spin (swap! runs inc) (if-let [h @slot] (iv/get-new (track h)) :gone))
            un (core/observe! c (fn [v _] (swap! seen conj v)))
            row (core/host-call! child #(core/row-of a))]
        (un)
        (vreset! slot nil)
        {:world w :s s :child child :alias (hs/weak a) :row row :comp c :runs runs :seen seen}))))

(deftest fork-validity-keeps-an-inherited-source-in-every-mode
  ;; §3.4, G1 (fork = snapshot): the fork's last alias of an inherited
  ;; signal is collected. The alias carried no allowance, so the fork keeps
  ;; the row and its copy until it ends: validation finds the signal
  ;; unchanged and the cache is reused, in every mode.
  (doseq [opts [{} {:verify-rows? true} {:verify? true}]]
    (testing (pr-str opts)
      (let [div (atom [])
            {:keys [world s child alias row comp runs seen]} (fork-tracking-setup opts div)]
        (loop [n 0]
          (when (and (< n 100) (some? (hs/deref-weak alias)))
            (System/gc)
            (Thread/sleep 20)
            (recur (inc n))))
        (is (nil? (hs/deref-weak alias)))
        (Thread/sleep 50)                    ; a drop job, had one been queued
        (is (= [1 true] (core/host-call! child #(vector (rw/gl row rw/HANDLES)
                                                        (contains? (rw/g child rw/W-FWD) (rw/g row rw/ID))))))
        (let [un (core/observe! comp (fn [v _] (swap! seen conj v)))]
          (is (= [8 8] @seen))
          (is (= 1 @runs) "the cache is reused")
          (is (= 7 (core/value s 3000 ::timeout)) "the root's signal is untouched")
          (un))
        (is (empty? @div) (str "divergences: " (vec (take 2 @div))))
        (core/release-world! world)
        (is (true? (core/await-complete world 3000 ::timeout)))))))

(deftest fork-validation-does-not-copy-a-removed-debtor
  ;; §3.4 (review PR414 #4): a signal dropped in the parent before the fork
  ;; is removed there; the fork's validation finds that through its
  ;; read-only view and copies nothing into its forwarding map.
  (doseq [opts [{} {:verify? true}]]
    (testing (pr-str opts)
      (let [div (atom [])
            w (core/world (cond-> opts (:verify? opts) (assoc :hook (verify/checking-hook div))))]
        (binding [core/*world* w]
          (let [a (core/signal 1) b (core/signal 2)
                keep-b (atom b)
                calls (atom 0)
                c (spin (if (= 1 (swap! calls inc))
                          [(iv/get-new (track @keep-b)) (iv/get-new (track a))]
                          :new))
                undo (core/observe! c (fn [_ _]))
                bid (core/host-call! w #(rw/g (core/row-of b) rw/ID))
                _ (do (undo) (core/release! b))
                child (core/fork! w)
                ch (core/in-world child c)]
            (is (= :new (core/value ch 3000 ::timeout)))
            (is (= 2 @calls))
            (is (false? (core/host-call! child #(contains? (rw/g child rw/W-FWD) bid))))
            (is (empty? @div) (str "divergences: " (vec (take 2 @div))))))
        (core/release-world! w)
        (is (true? (core/await-complete w 3000 ::timeout)))))))
