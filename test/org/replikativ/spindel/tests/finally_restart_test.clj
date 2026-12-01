(ns org.replikativ.spindel.tests.finally-restart-test
  "§2 re-entrant sites (X#2, X#3, Z#81): a computation run registers a dep
   edge with its continuation only while it holds no finalizer. A top-level
   `try/finally` in a computation body is an open lexical region at every
   site inside it, so each of its dep edges has `cont = restart` and every
   re-run starts from the body (T11 restart), whatever invalidated it: a
   mode-one `await` or a `track` in the middle of the body. The creations
   of the body are kept and adopted (§5.2), so an unchanged child does not
   run again. Without the region the same body re-enters at the fired site
   (the control cases). `rerun!` and group awaits restart either way (the
   last two tests). foerster's keyed frames rely on this."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin await track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture]]))

(use-fixtures :each checked-fixture)

(defn- no-op [] nil)

(deftest a-mid-body-await-inside-a-finally-region-restarts-from-the-body
  (let [s (core/signal 1)
        d (spin (* 10 (iv/get-new (track s))))
        prefix (atom 0) suffix (atom 0) fins (atom 0)
        c (spin (try
                  (swap! prefix inc)
                  (let [a (await d)]
                    (swap! suffix inc)
                    (+ a 1))
                  (finally (swap! fins inc) (no-op))))
        seen (atom [])
        stop (core/observe! c (fn [v _] (swap! seen conj v)))]
    (try
      (is (= [11] @seen))
      (core/write! s 2)
      (is (= [11 21] @seen))
      (is (= 2 @prefix) "the run restarted from the body: the prefix ran again")
      (is (= 2 @suffix))
      (is (= 2 @fins) "each completed run left its region once")
      (core/write! s 3)
      (is (= 3 @prefix))
      (is (= [11 21 31] @seen))
      (finally (stop)))))

(deftest a-mid-body-track-inside-a-finally-region-restarts-from-the-body
  (let [x (core/signal 1)
        y (core/signal 10)
        prefix (atom 0)
        c (spin (try
                  (swap! prefix inc)
                  (let [a (iv/get-new (track y))
                        b (iv/get-new (track x))]
                    (+ a b))
                  (finally (no-op))))
        seen (atom [])
        stop (core/observe! c (fn [v _] (swap! seen conj v)))]
    (try
      (core/write! x 5)
      (is (= [11 15] @seen))
      (is (= 2 @prefix) "an invalidation at the second track restarts the body")
      (core/write! y 20)
      (is (= [11 15 25] @seen))
      (is (= 3 @prefix))
      (finally (stop)))))

(deftest the-same-bodies-without-the-region-re-enter-at-the-fired-site
  (testing "await"
    (let [s (core/signal 1)
          d (spin (* 10 (iv/get-new (track s))))
          prefix (atom 0)
          c (spin (swap! prefix inc) (+ (await d) 1))
          stop (core/observe! c (fn [_ _]))]
      (try
        (core/write! s 2)
        (is (= 21 @c))
        (is (= 1 @prefix) "re-entry at the await skips the prefix")
        (finally (stop)))))
  (testing "track"
    (let [x (core/signal 1)
          y (core/signal 10)
          prefix (atom 0)
          c (spin (swap! prefix inc)
                  (+ (iv/get-new (track y)) (iv/get-new (track x))))
          stop (core/observe! c (fn [_ _]))]
      (try
        (core/write! x 5)
        (is (= 15 @c))
        (is (= 1 @prefix))
        (finally (stop))))))

(deftest a-restart-adopts-the-creations-of-the-body
  (let [s (core/signal 1)
        child-runs (atom 0)
        prefix (atom 0)
        c (spin (try
                  (swap! prefix inc)
                  (let [child (core/with-key :child (spin (swap! child-runs inc) :stable))
                        k (await child)
                        a (iv/get-new (track s))]
                    [k a])
                  (finally (no-op))))
        stop (core/observe! c (fn [_ _]))]
    (try
      (is (= [:stable 1] @c))
      (core/write! s 2)
      (is (= [:stable 2] @c))
      (is (= 2 @prefix) "restarted from the body")
      (is (= 1 @child-runs) "the keyed child was adopted, not run again")
      (finally (stop)))))

(deftest rerun-restarts-from-the-body-with-or-without-a-region
  ;; not a witness of the region: rerun! (T27) sets restart unconditionally,
  ;; so both bodies start again from the top
  (doseq [[label region?] [["inside a finally region" true] ["without one" false]]]
    (testing label
      (let [prefix (atom 0) ext (atom 1)
            c (if region?
                (spin (try (swap! prefix inc) @ext (finally (no-op))))
                (spin (swap! prefix inc) @ext))
            d (spin (* 2 (await c)))
            stop (core/observe! d (fn [_ _]))]
        (try
          (reset! ext 5)
          (core/rerun! c)
          (is (= 10 @d))
          (is (= 2 @prefix))
          (finally (stop)))))))

(deftest await-all-restarts-with-or-without-a-region
  ;; a group await is never re-entrant (Y#3): the region adds nothing here,
  ;; it matters for mode-one awaits and tracks (the tests above)
  (doseq [[label region?] [["inside a finally region" true] ["without one" false]]]
    (testing label
      (let [s (core/signal 1)
            a (spin (* 10 (iv/get-new (track s))))
            b (spin :b)
            prefix (atom 0)
            c (if region?
                (spin (try (swap! prefix inc) (core/await-all [a b]) (finally (no-op))))
                (spin (swap! prefix inc) (core/await-all [a b])))
            stop (core/observe! c (fn [_ _]))]
        (try
          (core/write! s 2)
          (is (= [20 :b] @c))
          (is (= 2 @prefix) "the group await restarted the body")
          (finally (stop)))))))
