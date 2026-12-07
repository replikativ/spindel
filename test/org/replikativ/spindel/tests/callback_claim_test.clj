(ns org.replikativ.spindel.tests.callback-claim-test
  "§4.3 of the 0.2 API cut: withdrawal is defined by a shared claim flag that
   every delivery path claims immediately before invoking the callback, and
   a release race is decided at the calling-thread boundary. JVM witnesses
   with both races forced; and §2.4's tagged results through every JVM
   result path of `host-call!`."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defn- queued [w] (count (seq (rw/g w rw/W-INGRESS))))

(defn- released? [v] (= ::core/released (:type (ex-data v))))

(deftest a-release-decided-by-another-thread-reaches-the-callback
  ;; (i): the registering call's item is processed by a drainer after T21:
  ;; the call returns normally, the callback gets ::released exactly once
  (let [w (core/world)
        d (core/deferred w)
        calls (atom [])
        lk (rw/g w rw/W-LOCK)]
    (hs/lock! lk)
    (let [withdraw (try (let [f (deref (future (core/value-async d (fn [v err?] (swap! calls conj [v err?])))) 2000 ::timeout)]
                          (is (fn? f) "the call returned normally")
                          (is (= 1 (queued w)))
                          ;; T21 inline on the gate holder, ahead of the queued registration
                          (core/release-world! w)
                          f)
                        (finally (hs/unlock! lk)))]
      (#'engine/process! w)
      (is (wait-until #(seq @calls)))
      (Thread/sleep 20)
      (is (= 1 (count @calls)))
      (is (and (released? (ffirst @calls)) (true? (second (first @calls)))))
      (withdraw))))

(deftest a-release-the-calling-thread-observes-throws
  ;; (ii): the calling thread runs its own item after T21: the call throws
  ;; ::released and no callback is ever invoked
  (let [w (core/world)
        d (core/deferred w)
        calls (atom 0)
        lk (rw/g w rw/W-LOCK)]
    (hs/lock! lk)
    (try (deref (future (core/release-world! w)) 2000 ::timeout)
         (is (= 1 (queued w)) "the release is queued")
         (finally (hs/unlock! lk)))
    ;; the gate is free and the release still queued (or just processed by a
    ;; drainer): either way this thread processes its own item after T21
    (let [r (try (core/value-async d (fn [_ _] (swap! calls inc))) :returned
                 (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))]
      (is (= ::core/released r))
      (Thread/sleep 50)
      (is (zero? @calls)))))

(deftest a-withdrawal-leaves-only-the-in-flight-winner
  (testing "(iii) one-shot: the claim was won before the withdrawal returned"
    (let [w (core/world)
          d (core/deferred w)
          entered (promise) go (promise)
          calls (atom 0)
          withdraw (core/value-async d (fn [_ _] (deliver entered true) @go (swap! calls inc)))
          delivering (future (core/deliver! d 1))]
      (is (deref entered 2000 false) "the delivery won its claim and is paused")
      (withdraw)
      (deliver go true)
      @delivering
      (Thread/sleep 20)
      (is (= 1 @calls) "exactly one invocation: the in-flight winner")
      (core/release-world! w)))
  (testing "(iv) multi-shot observe!: no new claim after the withdrawal"
    (let [w (core/world)
          s (core/signal w 0)
          entered (promise) go (promise)
          seen (atom [])
          unobserve (core/observe! s (fn [v _]
                                       (when (= 1 v) (deliver entered true) @go)
                                       (swap! seen conj v)))
          _ (is (wait-until #(= [0] @seen)))
          writer (future (core/write! s 1))]
      (is (deref entered 2000 false))
      (unobserve)
      (deref (future (core/write! s 2)) 2000 ::timeout)
      (deliver go true)
      @writer
      (Thread/sleep 50)
      (is (= [0 1] @seen) "the paused delivery finished; the newer value was not claimed")
      (core/release-world! w))))

(deftest a-withdrawn-registration-gets-no-queued-delivery
  ;; the after-gate queue claims too: a delivery queued before the
  ;; withdrawal is not invoked after it
  (let [w (core/world)
        d (core/deferred w)
        calls (atom 0)
        lk (rw/g w rw/W-LOCK)
        withdraw (core/value-async d (fn [_ _] (swap! calls inc)))]
    (hs/lock! lk)
    (try
      ;; inline on the gate holder: the callback is queued, not yet run
      (is (true? (core/deliver! d 1)))
      (withdraw)
      (finally (hs/unlock! lk)))
    (#'engine/process! w)
    (Thread/sleep 50)
    (is (zero? @calls))
    (core/release-world! w)))

(deftest demand-routes-a-release-to-on-error
  (let [w (core/world)
        d (core/deferred w)
        err (promise)]
    (core/with-world w (comb/demand! d {:on-error #(deliver err %)}))
    (core/release-world! w)
    (is (released? (deref err 2000 nil)))))

(deftest host-call-tags-survive-every-jvm-path
  (let [w (core/world)
        thrown (fn [f] (try (f) ::none (catch Throwable t t)))]
    (testing "inline (the free gate's fast path)"
      (is (nil? (core/host-call! w (fn [] nil))))
      (is (false? (core/host-call! w (fn [] false)))))
    (testing "the held-gate direct call"
      (is (= [nil false] (core/host-call! w (fn [] [(core/host-call! w (fn [] nil))
                                                    (core/host-call! w (fn [] false))])))))
    (testing "the waiting path: another thread holds the gate"
      (let [lk (rw/g w rw/W-LOCK)]
        (hs/lock! lk)
        (let [a (future (core/host-call! w (fn [] nil)))
              b (future (core/host-call! w (fn [] false)))
              c (future (thrown #(core/host-call! w (fn [] (throw (ex-info "x" {:k 1}))))))]
          (is (wait-until #(= 3 (queued w))))
          (hs/unlock! lk)
          (#'engine/process! w)
          (is (nil? (deref a 2000 ::timeout)))
          (is (false? (deref b 2000 ::timeout)))
          (is (= {:k 1} (ex-data (deref c 2000 ::timeout)))))))
    (testing "own-item: a backlog this caller processes in its own turn"
      (let [lk (rw/g w rw/W-LOCK)]
        (hs/lock! lk)
        (try (core/send-world! w (fn [] nil))
             (finally (hs/unlock! lk)))
        (is (false? (core/host-call! w (fn [] false))))
        (is (nil? (core/host-call! w (fn [] nil))))))
    (testing "a body that mutates and then throws: rethrown, the mutation committed"
      (let [s (core/signal w 0)]
        (is (= "boom" (ex-message (thrown #(core/host-call! w (fn [] (core/write! s 1) (throw (ex-info "boom" {}))))))))
        (is (= 1 (core/value s)))))
    (core/release-world! w)))
