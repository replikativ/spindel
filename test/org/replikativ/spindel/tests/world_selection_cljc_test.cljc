(ns org.replikativ.spindel.tests.world-selection-cljc-test
  "0.2 API cut §2.10, on both platforms: every implicit entry point acts in
   `current-world`, the slice's world, else the bound `*world*`, else the
   processed world. The callbacks run for real under the observed world's
   gate (an `observe!` callback of an inline world), not on a host thread
   with a binding. CLJS: the worlds have no time slice, so a turn ends only
   at its budget and the callback is delivered before `observe!` returns;
   the JVM waits for it."
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as sp :refer [spin aseq]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.tests.lexical-cleanup-test :refer [with-turns]]))

(defn- in-callback
  "Calls `(f)` in the first `observe!` callback of a computation of `w`, with
   `*world*` unbound by the caller. Returns `[value gate? in-run?]`: what `f`
   returned (or threw), whether the callback held `w`'s gate, and whether it
   was in a run."
  [w f]
  (let [s (sp/signal w 0)
        c (sp/with-world w (spin (sp/track s)))
        ;; JVM: another holder of the gate (a handle's cleanup) can queue the
        ;; observation, so the caller waits for it, outside the gate
        out #?(:clj (promise) :cljs (volatile! nil))]
    (sp/observe! c (fn [_ _]
                     (when-not #?(:clj (realized? out) :cljs (some? @out))
                       (let [v [(try (f) (catch #?(:clj Throwable :cljs :default) e [:threw (ex-message e)]))
                                (identical? w (sp/processing-world))
                                (sp/in-run?)]]
                         #?(:clj (deliver out v) :cljs (vreset! out v))))))
    #?(:clj (deref out 10000 nil) :cljs @out)))

(defn- home [h] (engine/anchor-world h))

(defn- describe
  "A world as its id: a CLJS world is an array that refers to itself."
  [x] (if (sp/world? x) [:world (sp/world-id x)] x))

(defn- router-home
  "The world a `Router` was created in (its anchor)."
  [r]
  (aget (.-anchor ^org.replikativ.spindel.impl.engine.Router r) 0))

(defn- origin-id [op] (.-origin-id ^org.replikativ.spindel.impl.engine.CleanupOperation op))

(defn- creations
  "Each implicit entry point, as a fn returning the world its creation
   landed in (the atom: the atom, checked on the host afterwards).
   close-world! targets `fa` (owned by A) or `fb` (owned by B)."
  [a b fa fb]
  (let [by-id {(sp/world-id a) a (sp/world-id b) b}]
    [[:signal #(home (sp/signal 1))]
     [:mailbox #(home (sp/mailbox))]
     [:semaphore #(home (sp/semaphore 1))]
     [:deferred #(home (sp/deferred))]
     [:stream #(home (sp/stream))]
     [:stream-opts #(home (sp/stream {}))]
     [:stream-nil-opts #(home (sp/stream nil))]
     [:spin #(home (spin 1))]
     [:task #(home (sp/task 1))]
     [:aseq #(home (aseq [s 0] nil))]
     [:sequence-nil #(home (sp/sequence nil))]
     [:atom #(hash-map :atom (sp/atom ::init))]
     [:pub #(router-home (sp/pub (sp/sequence nil) identity))]
     [:close-world! #(by-id (origin-id (sp/close-world! (if (identical? b (sp/current-world)) fb fa))))]]))

(defn- settle
  "The world `x` names: an atom's is the one that registered its state,
   read on the host after the callback (a read under another world's gate
   is refused, B7)."
  [x worlds]
  (if-let [x (:atom x)]
    (some (fn [w] (when (= ::init (try (sp/with-world w @x) (catch #?(:clj Exception :cljs :default) _ nil))) w)) worlds)
    x))

(deftest implicit-entry-points-use-the-effective-world
  (let [a (sp/world {:slice-ms 0}) b (sp/fork! (sp/world {:slice-ms 0}))
        fa (sp/fork! a) fb (sp/fork! b)]
    (try
      (doseq [[k f] (creations a b fa fb)]
        (testing (str k ", in a callback of A with *world* unbound: the processed world")
          (let [[v gate? in-run?] (in-callback a f)]
            (is (and gate? (not in-run?)) "the callback runs under A's gate, outside a run")
            (is (identical? a (settle v [a b])) (str k " landed in " (pr-str (describe v))))))
        (testing (str k ", in a callback of A with *world* bound to B: the binding")
          (let [[v] (in-callback a #(sp/with-world b (f)))]
            (is (identical? b (settle v [a b])) (str k " landed in " (pr-str (describe v)))))))
      (finally (run! sp/release-world! [fa fb a b])))))

(deftest a-body-copied-into-a-fork-uses-its-slice-world
  (let [a (sp/world {:slice-ms 0})
        c (sp/with-world a
            (spin (sp/with-world a
                    [(sp/current-world) (home (sp/signal 1)) (home (sp/mailbox)) (home (sp/semaphore 1))
                     (home (sp/deferred)) (home (sp/stream)) (home (aseq [s 0] nil)) (home (sp/sequence nil))])))
        f (sp/fork! a)
        out (volatile! ::pending)]
    (try
      ;; an inline world without a time slice settles synchronously
      (sp/value-async (sp/in-world f c) (fn [v _] (vreset! out v)))
      (is (= 8 (count @out)))
      (is (every? #(identical? f %) @out) "the slice world wins over the bound and the processed world")
      (finally (run! sp/release-world! [f a])))))

(deftest an-atom-created-behind-the-release-stores-nothing
  ;; The creation item of an atom, admitted before T21 and processed after
  ;; it, must not reinstall state the release cleared: the atom is one of a
  ;; released world.
  (with-turns
    (fn [flush!]
      (let [b (sp/world {:inline? false :budget 1 :slice-ms 0})
            _ (sp/release-world! b)
            x (sp/with-world b (sp/atom ::payload))]
        (flush!)
        (is (sp/released? b))
        (is (empty? (aget ^objects b rw/W-ATOMS)) "no state after the release's cleanup")
        ;; CLJS: a world that is not inline answers no synchronous read
        ;; (§2.4), released or not
        #?(:clj (is (= :org.replikativ.spindel.core/released
                       (try (sp/with-world b @x) :none
                            (catch Exception e (:type (ex-data e)))))))))))

(defn- refusal-data
  "The diagnostic keys of what `f` throws, or :none."
  [f]
  (try (f) :none
       (catch #?(:clj Exception :cljs :default) e
         (select-keys (ex-data e) [:reason :op :world :processing]))))

(deftest refusals-name-the-target-and-the-processed-world
  ;; `:world` is the target (else the bound) world, `:processing` the world
  ;; whose gate the thread holds, only when that differs (spec §5.0)
  (let [a (sp/world {:slice-ms 0}) b (sp/fork! (sp/world {:slice-ms 0}))
        ida (sp/world-id a) idb (sp/world-id b)]
    (try
      (doseq [[k f expected]
              [[:host-call-into-another-world #(sp/host-call! b (constantly 1))
                {:reason :host-call :world idb :processing ida}]
               [:census-of-another-world #(engine/census* b)
                {:reason :host-call :op :census :world idb :processing ida}]
               [:nil-world #(sp/signal nil 1)
                {:reason :signal :processing ida}]
               [:nil-world-bound-to-the-processed-one #(sp/with-world a (sp/signal nil 1))
                {:reason :signal :world ida}]
               [:nil-world-bound-to-another #(sp/with-world b (sp/signal nil 1))
                {:reason :signal :world idb :processing ida}]]]
        (is (= expected (first (in-callback a #(refusal-data f)))) (str k)))
      (is (= {:reason :signal} (refusal-data #(sp/signal nil 1))) "no world at all: neither key")
      (finally (run! sp/release-world! [a b])))))

(deftest an-immediate-swap-on-a-new-atom-applies-at-most-once
  ;; The atom returns before its creation item ran. CLJS: a world that is not
  ;; inline cannot answer synchronously, so the swap refuses before
  ;; submission (§2.4) and its updater never runs, also after the creation
  ;; item. JVM: the caller waits for the item, and the swap applies once.
  (let [runs (atom 0)
        inc! (fn [v] (swap! runs inc) (inc v))]
    #?(:cljs (with-turns
               (fn [flush!]
                 (let [b (sp/world {:inline? false :slice-ms 0})
                       x (sp/with-world b (sp/atom 0))]
                   (is (= {:reason :not-synchronous} (select-keys (refusal-data #(sp/with-world b (swap! x inc!))) [:reason])))
                   (flush!)
                   (is (zero? @runs) "the refused updater never runs")
                   (is (= [0] (mapv second (vals (aget b rw/W-ATOMS)))) "the atom keeps its initial value")
                   (sp/release-world! b)
                   (flush!))))
       :clj (let [b (sp/world {:inline? false})
                  x (sp/with-world b (sp/atom 0))]
              (try
                (is (= 1 (sp/with-world b (swap! x inc!))))
                (is (= 1 @runs))
                (is (= 1 (sp/with-world b @x)))
                (finally (sp/release-world! b)))))))

(deftest the-default-world-is-the-last-choice
  ;; `set-default-world!` is consulted only when no body, binding or
  ;; processed world selects one: a single-world program creates at top
  ;; level, and a callback of another world still creates in that world.
  (let [d (sp/world {:slice-ms 0}) a (sp/world {:slice-ms 0}) b (sp/world {:slice-ms 0})]
    (try
      (is (identical? d (sp/set-default-world! d)))
      (testing "top level: the default"
        (is (identical? d (sp/current-world)))
        (is (identical? d (home (sp/signal 1))))
        (is (identical? d (home (spin 1)))))
      (testing "with-world wins over the default"
        (is (identical? b (sp/with-world b (home (sp/signal 1))))))
      (testing "a callback of A creates in A"
        (is (identical? a (first (in-callback a #(home (sp/signal 1)))))))
      (testing "nil clears it; anything else is refused"
        (is (nil? (sp/set-default-world! nil)))
        (is (nil? (sp/current-world)))
        (is (= {:reason :set-default-world!} (select-keys (refusal-data #(sp/set-default-world! 42)) [:reason])))
        (is (nil? (sp/current-world)) "a refused argument leaves the default unset"))
      (finally
        (sp/set-default-world! nil)
        (run! sp/release-world! [d a b])))))

(deftest the-default-world-never-replaces-a-handles-own-world
  ;; Operations on a handle that fall back to the handle's own world when no
  ;; world is selected (unary `sequence`, kind inspection) keep doing so with
  ;; a default set: a position of B still reads at top level.
  (let [d (sp/world {:slice-ms 0}) b (sp/world {:slice-ms 0})
        p (sp/with-world b (sp/map inc [1 2 3]))]
    (try
      (sp/set-default-world! d)
      (is (identical? p (sp/sequence p)) "a position is itself, admitted in its own world")
      (is (identical? b (sp/with-world b (sp/current-world))))
      (testing "a refusal reports the default only where it was chosen"
        (is (= {:reason :signal :world (sp/world-id b)}
               (select-keys (refusal-data #(sp/with-world b (sp/signal nil 1))) [:reason :world]))))
      (finally
        (sp/set-default-world! nil)
        (run! sp/release-world! [d b])))))

(deftest a-composite-checks-its-operands-against-the-default-world
  ;; A composite at top level creates in the default world, so its operands
  ;; are checked against that world's lineage at the call: a signal a fork
  ;; created after the fork is refused there, not later inside the run.
  (let [d (sp/world {:slice-ms 0}) b (sp/fork! d)
        s (sp/with-world b (sp/signal 1))]
    (try
      (sp/set-default-world! d)
      (is (= {:reason :lineage} (select-keys (refusal-data #(sp/parallel s)) [:reason])))
      (is (= {:reason :lineage} (select-keys (refusal-data #(sp/with-world d (sp/parallel s))) [:reason])))
      (finally
        (sp/set-default-world! nil)
        (run! sp/release-world! [b d])))))
