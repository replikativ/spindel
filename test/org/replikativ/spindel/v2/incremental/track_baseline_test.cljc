(ns org.replikativ.spindel.v2.incremental.track-baseline-test
  "§4.4 baselines of source track intervals: an interval has an old
   endpoint exactly when its site saw an earlier version, through every
   path that delivers one (T7, a T11 resume, an adopted suffix baseline,
   a fork), and `:old-version`/`:version` name the versions it spans."
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.v2.core :as v2 :refer [spin track]]
            [org.replikativ.spindel.v2.incremental :as ic]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn- summary [i]
  {:baseline? (iv/baseline? i) :old (:old i) :new (:new i) :deltas (:deltas i)
   :old-version (:old-version i) :version (:version i)})

(defn- with-world [f]
  (let [w (v2/world {:slice-ms nil})]
    (try (binding [v2/*world* w] (f w))
         (finally (v2/release-world! w)))))

(deftest a-t11-resume-delivers-the-baseline-its-site-saw
  (with-world
    (fn [_]
      (let [x (v2/signal [])
            seen (atom [])
            stop (v2/observe! (spin (let [i (track x)] (swap! seen conj (summary i)) (:new i)))
                              (fn [_ _]))]
        (try
          (v2/swap-deltas! x (fn [v] [(conj v 1) [:op]]))
          (is (= [{:baseline? false :old nil :new [] :deltas nil :old-version nil :version 0}
                  {:baseline? true :old [] :new [1] :deltas [:op] :old-version 0 :version 1}]
                 @seen))
          (finally (stop)))))))

(deftest a-t11-resume-at-a-stale-read-has-no-baseline
  ;; Site 1 (track e) is inside a finally region, so its edge has no
  ;; continuation: writing e restarts the body with the prefix edge on p
  ;; kept. The new run writes p first, so it is stale when it reaches site
  ;; 0, which now reads x. That stale read is wired but not delivered, and
  ;; T11 resumes the next run at it: the site never received x's state.
  (with-world
    (fn [_]
      (let [p (v2/signal 0) e (v2/signal 0) x (v2/signal 10)
            mode (atom :p) wrote (atom false) bodies (atom 0)
            seen (atom []) results (atom [])
            c (spin (swap! bodies inc)
                    (when (and (= :x @mode) (not @wrote))
                      (reset! wrote true)
                      (v2/write! p 1))
                    (let [v (if (= :p @mode)
                              (iv/get-new (track p))
                              (let [i (track x)] (swap! seen conj (summary i)) (:new i)))]
                      (try (iv/get-new (track e)) (finally nil))
                      v))
            stop (v2/observe! c (fn [v _] (swap! results conj v)))]
        (try
          (reset! mode :x)
          (v2/write! e 1)
          (is (= 10 (peek @results)))
          (is (= 2 @bodies) "the read of x was resumed, not re-run from the body")
          (is (= [{:baseline? false :old nil :new 10 :deltas nil :old-version nil :version 0}]
                 @seen))
          (finally (stop)))))))

(deftest an-adopted-suffix-read-keeps-only-a-baseline-its-site-saw
  (testing "a delivered suffix read: the new run's read continues from it"
    (with-world
      (fn [w]
        (let [a (v2/signal 0) x (v2/signal [10])
              seen (atom [])
              stop (v2/observe! (spin (try (iv/get-new (track a)) (finally nil))
                                      (let [i (track x)] (swap! seen conj (summary i)) (:new i)))
                                (fn [_ _]))]
          (try
            ;; a's edge has no continuation: the body restarts, and the
            ;; suffix edge on x becomes an adoption baseline
            (v2/host-call! w #(do (v2/write! a 1)
                                  (v2/swap-deltas! x (fn [v] [(conj v 11) [:op]]))))
            (is (= [{:baseline? false :old nil :new [10] :deltas nil :old-version nil :version 0}
                    {:baseline? true :old [10] :new [10 11] :deltas [:op] :old-version 0 :version 1}]
                   @seen))
            (finally (stop)))))))
  (testing "a stale suffix read: wired but never delivered"
    ;; The restarted run writes a after reading it, so it is stale when it
    ;; reads x. T11 restarts at a; the stale read's edge on x is a suffix
    ;; edge whose baseline the next run's read of x adopts.
    (with-world
      (fn [_]
        (let [a (v2/signal 0) b (v2/signal 0) x (v2/signal 10)
              mode (atom :b) wrote (atom false)
              seen (atom []) results (atom [])
              c (spin (try (iv/get-new (track a)) (finally nil))
                      (when (and (= :x @mode) (not @wrote))
                        (reset! wrote true)
                        (v2/write! a 2))
                      (if (= :b @mode)
                        (iv/get-new (track b))
                        (let [i (track x)] (swap! seen conj (summary i)) (:new i))))
              stop (v2/observe! c (fn [v _] (swap! results conj v)))]
          (try
            (reset! mode :x)
            (v2/write! a 1)
            (is (= 10 (peek @results)))
            (is (= [{:baseline? false :old nil :new 10 :deltas nil :old-version nil :version 0}]
                   @seen))
            (finally (stop))))))))

(deftest source-versions-on-a-forks-first-track-and-after-evicted-history
  (with-world
    (fn [w]
      (let [x (v2/signal [])
            c (spin (track x))
            stop (v2/observe! c (fn [_ _]))]
        (try
          (ic/swap! x conj 1)
          (ic/swap! x conj 2)
          (let [child (v2/fork! w)
                xc (v2/in-world child x)
                fresh (binding [v2/*world* child] (spin (track xc)))
                seen (atom [])
                u (v2/observe! fresh (fn [i _] (swap! seen conj (summary i))))]
            (try
              (is (= {:baseline? false :old nil :new [1 2] :deltas nil :old-version nil :version 2}
                     (peek @seen))
                  "a fork's first track has no baseline and the inherited version")
              (ic/swap! xc conj 3)
              (is (= {:baseline? true :old [1 2] :new [1 2 3] :deltas [{:delta :add :path [2] :value 3}]
                      :old-version 2 :version 3}
                     (peek @seen)))
              (v2/host-call! child #(dotimes [i (inc v2/delta-bound)] (ic/swap! xc conj i)))
              (let [i (peek @seen) n (+ 3 (inc v2/delta-bound))]
                (is (= [true [1 2 3] nil 3 n]
                       ((juxt :baseline? :old :deltas :old-version :version) i))
                    "evicted history: the baseline and versions stay, the deltas are unknown")
                (ic/swap! xc conj :next)
                (is (= [n (inc n) [{:delta :add :path [n] :value :next}]]
                       ((juxt :old-version :version :deltas) (peek @seen)))
                    "the next delivery chains from the evicted one's version"))
              (finally (u) (v2/release-world! child))))
          (finally (stop)))))))
