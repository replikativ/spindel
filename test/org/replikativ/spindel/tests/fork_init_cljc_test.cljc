(ns org.replikativ.spindel.tests.fork-init-cljc-test
  "`fork!` with `:init-state` on both platforms (spec §8.1 F): the child's
   world state starts initialized, and the child is published after the
   fork commits. CLJS: the synchronous reply (an inline world, also from a
   host item of the forked world, H1) and the queued reply (a non-inline
   world: `host-call!` cannot answer synchronously and throws, while the
   fork item still runs, commits and hands the child off). The CLJS cases
   complete from the child's first slice."
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is async]])
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.tests.lexical-cleanup-test :refer [with-turns]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]))

(defn- member? [w id]
  (some? (hs/mget (:worlds (aget ^objects w rw/W-FAMILY)) id)))

(defn- fork-ids [w]
  (vec (keep #(when (= :fork-host (first (:item %))) (second (:item %))) (aget ^objects w rw/W-LOG))))

(deftest a-synchronous-watch-can-fork-only-between-target-world-slices
  (with-turns
    (fn [flush!]
      (let [w (core/world {:verify? true :slice-ms nil})
            other (core/fork! w)
            signal (core/signal w :initial)
            refusals (atom [])
            children (atom [])]
        (try
          (add-watch signal :fork
                     (fn [_ _ _ value]
                       (case value
                         :in-slice
                         (do
                           (doseq [opts [nil {:owner other}]]
                             (try (swap! children conj (core/fork! w opts))
                                  (catch #?(:clj Exception :cljs :default) e
                                    (swap! refusals conj (:spindel/invalid (ex-data e))))))
                           (swap! children conj (core/fork! other)))
                         :between-slices (swap! children conj (core/fork! w)))))
          (let [writer (binding [core/*world* w] (task (core/write! signal :in-slice) :done))
                outcome (atom nil)]
            (core/value-async writer #(reset! outcome [%1 %2]))
            (flush! outcome some?)
            (is (= [:done false] @outcome))
            (is (= [:busy :busy] @refusals))
            (is (= [(core/world-id other)] (fork-ids w)))
            (is (= (mapv core/world-id @children) (fork-ids other)))
            (is (= 1 (count @children))))
          (core/write! signal :between-slices)
          (is (= [(core/world-id other) (core/world-id (peek @children))] (fork-ids w)))
          (finally
            (remove-watch signal :fork)
            (core/release-world! w)
            (flush! w)))
        (is (every? core/complete? (conj @children w other)))))))

(deftest a-synchronous-fork-starts-from-its-initial-state
  (let [w (core/world {:verify? true})
        _ (core/swap-world! w assoc :a 1)
        c (core/fork! w {:init-state (fn [s _] (assoc s :k :sync))})
        cid (core/world-id c)]
    (is (= {:a 1 :k :sync} (core/world-state c)))
    (is (= {:a 1} (core/world-state w)) "the source is unchanged")
    (is (= [cid] (fork-ids w)) "committed")
    (is (member? w cid) "published")
    (core/release-world! c)
    (core/release-world! w)))

(deftest a-throwing-initializer-is-the-forks-throw
  (let [w (core/world {:verify? true})
        e (try (core/fork! w {:init-state (fn [_ _] (throw (ex-info "init" {::init true})))}) nil
               (catch #?(:clj Exception :cljs :default) e e))]
    (is (::init (ex-data e)))
    (is (= [] (fork-ids w)) "nothing committed")
    (core/release-world! w)))

#?(:cljs
   (deftest an-initializer-throwing-nil-or-false-is-the-forks-throw
     (doseq [x [nil false]]
       (let [w (core/world {:verify? true})
             r (try (core/fork! w {:init-state (fn [_ _] (throw x))}) [:returned]
                    (catch :default e [:threw e]))]
         (is (= [:threw x] r) "the reply's tag, not the thrown value, tells a throw")
         (is (= [] (fork-ids w)) "nothing committed")
         (core/release-world! w)))))

#?(:cljs
   (defn- finisher
     "An async test's completion, once: `(finish)` from a slice completes it
      after the slice's gate is left (cljs.test starts the next test
      synchronously from `done`); without it, the test fails after `ms`."
     [done ms]
     (let [fired (atom false)
           deadline (js/setTimeout #(when (compare-and-set! fired false true)
                                      (is false "no signal from the child's slice before the deadline")
                                      (done))
                                   ms)]
       (fn []
         (when (compare-and-set! fired false true)
           (js/clearTimeout deadline)
           (js/setTimeout done 0))))))

(defn- child-slice
  "A task body for the world `w`'s turn: in a child of `w`, `(f child-id
   state)` (the child's first slice signals the test's completion)."
  [w f]
  (let [cw (core/current-world)
        id (core/world-id cw)]
    (when-not (= id (core/world-id w))
      (f id (core/world-state cw)))))

#?(:cljs
   (deftest a-fork-from-a-host-item-replies-synchronously
     (async done
            (let [finish (finisher done 2000)
                  w (core/world {:verify? true})
                  cid (atom nil)
                  c (core/host-call! w (fn []
                                         (binding [core/*world* w]
                                           (task (child-slice w (fn [id st]
                                                                  (is (= @cid id) "the child's copy of the task")
                                                                  (is (= {:k :held} st) "sees its initial state")
                                                                  (finish)))))
                                         (core/fork! w {:init-state (fn [s _] (assoc s :k :held))})))]
              (reset! cid (core/world-id c))
              (is (= {:k :held} (core/world-state c)))
              (is (= [@cid] (fork-ids w)))
              (is (member? w @cid))))))

#?(:cljs
   (deftest a-queued-fork-still-commits-and-hands-off
     (async done
            (let [finish (finisher done 2000)
                  w (core/world {:inline? false :verify? true})
                  ;; queued before the fork: the fork item finds the task runnable
                  _ (binding [core/*world* w]
                      (task (child-slice w (fn [id st]
                                             (is (= [id] (fork-ids w)) "the queued fork item committed")
                                             (is (member? w id) "published")
                                             (is (= {:k :queued} st) "the child sees its initial state")
                                             (finish)))))
                  e (try (core/fork! w {:init-state (fn [s _] (assoc s :k :queued))}) nil
                         (catch :default e e))]
              (is (re-find #"synchronously" (ex-message e)) "the reply is not synchronous")
              (is (= [] (fork-ids w)) "nothing ran yet")))))
