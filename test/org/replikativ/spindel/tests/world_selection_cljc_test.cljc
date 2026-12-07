(ns org.replikativ.spindel.tests.world-selection-cljc-test
  "0.2 API cut §2.10, on both platforms: every implicit entry point acts in
   `current-world`, the slice's world, else the bound `*world*`, else the
   processed world. The callbacks run for real under the observed world's
   gate (an `observe!` callback of an inline world), not on a host thread
   with a binding. The worlds have no time slice, so a turn ends only at
   its budget: the callback is delivered before `observe!` returns."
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
        out (volatile! nil)]
    (sp/observe! c (fn [_ _]
                     (when (nil? @out)
                       (vreset! out [(try (f) (catch #?(:clj Throwable :cljs :default) e [:threw (ex-message e)]))
                                     (identical? w (sp/processing-world))
                                     (sp/in-run?)]))))
    @out))

(defn- home [h] (engine/anchor-world h))

(defn- describe
  "A world as its id: a CLJS world is an array that refers to itself."
  [x] (if (sp/world? x) [:world (sp/world-id x)] x))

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
     [:pub #(home (:router (sp/pub (sp/sequence nil) identity)))]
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
        ;; pub reads its control stream's position synchronously; under a
        ;; different bound world that read is refused (B7) until the router
        ;; redesign
        (when-not (= :pub k)
          (testing (str k ", in a callback of A with *world* bound to B: the binding")
            (let [[v] (in-callback a #(sp/with-world b (f)))]
              (is (identical? b (settle v [a b])) (str k " landed in " (pr-str (describe v))))))))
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
        (is (= :org.replikativ.spindel.core/released
               (try (sp/with-world b @x) :none
                    (catch #?(:clj Exception :cljs :default) e (:type (ex-data e))))))))))
