(ns org.replikativ.spindel.tests.port.semaphore-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [task await acquire!]]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture outcome]]))

(use-fixtures :each checked-fixture)

(deftest test-semaphore-creation
  (let [s (core/semaphore 5)] (is (= 5 (core/permits s)))))

(deftest test-semaphore-deref
  (let [s (core/semaphore 10)] (is (= 10 (core/permits s)))))

(deftest test-acquire-immediate
  (let [s (core/semaphore 3)]
    (is (= :acquired (core/value (task (acquire! s)))))
    (is (= 2 (core/permits s)))))

(deftest test-acquire-release
  (let [s (core/semaphore 5)]
    (core/value (task (acquire! s)))
    (is (= 4 (core/permits s)))
    (core/release-permit! s)
    (is (= 5 (core/permits s)))))

(deftest test-multiple-acquires
  (let [s (core/semaphore 10)]
    (core/value (task (acquire! s) (acquire! s) (acquire! s)))
    (is (= 7 (core/permits s)))))

(deftest test-acquire-waits-when-no-permits
  (let [s (core/semaphore 1) seen (atom [])]
    (is (= :acquired (core/value (task (acquire! s)))))
    (is (= 0 (core/permits s)))
    (let [waiter (task (acquire! s) (swap! seen conj :acquired))]
      (is (empty? @seen))
      (core/release-permit! s)
      (is (= [:ok [:acquired]] (outcome waiter)))
      (is (= [:acquired] @seen)))))

(deftest test-fifo-queueing
  (let [s (core/semaphore 1) results (atom [])]
    (core/value (task (acquire! s)))
    (let [waiters (mapv (fn [i] (task (acquire! s) (swap! results conj i) (core/release-permit! s) i))
                        (range 3))]
      (is (empty? @results))
      (core/release-permit! s)
      (doseq [[i t] (map-indexed vector waiters)] (is (= i (core/value t))))
      (is (= 3 (count @results)))
      (is (= #{0 1 2} (set @results))))))

(deftest test-holding-success
  (let [s (core/semaphore 2) gate (core/deferred)
        t (task (acquire! s) (try (await gate) (finally (core/release-permit! s))))]
    (is (= 1 (core/permits s)) "one held during execution")
    (gate :done)
    (is (= :done (core/value t)))
    (is (= 2 (core/permits s)))))

(deftest test-holding-failure
  (let [s (core/semaphore 3)
        t (task (acquire! s)
                (try (throw (ex-info "Test error" {})) (finally (core/release-permit! s))))]
    (is (= :err (first (outcome t))))
    (is (= 3 (core/permits s)))))

(deftest test-nested-holding
  (let [s (core/semaphore 5) outer-gate (core/deferred) inner-gate (core/deferred)
        t (task (acquire! s)
                (try (await outer-gate)
                     (acquire! s)
                     (try (await inner-gate) (finally (core/release-permit! s)))
                     (finally (core/release-permit! s))))]
    (is (= 4 (core/permits s)))
    (outer-gate :go)
    (is (= 3 (core/permits s)))
    (inner-gate :done)
    (is (= :done (core/value t)))
    (is (= 5 (core/permits s)))))

(deftest test-concurrent-limit
  (let [s (core/semaphore 2) active (atom 0) max-active (atom 0)
        tasks (mapv (fn [_]
                      (task (acquire! s)
                            (try (let [n (swap! active inc)]
                                   (swap! max-active max n)
                                   (core/sleep 50)
                                   (swap! active dec))
                                 (finally (core/release-permit! s))))) (range 10))]
    (doseq [t tasks] (is (= :ok (first (outcome t)))))
    (is (<= @max-active 2))
    (is (= 0 @active))
    (is (= 2 (core/permits s)))))

(deftest test-over-release-error
  (let [s (core/semaphore 2)]
    (is (= :over-release (:spindel/invalid (try (core/release-permit! s) nil (catch Exception e (ex-data e))))))))

(deftest test-create-with-zero-permits
  ;; The runtime refuses with ex-info (the old :pre raised AssertionError)
  (is (= :semaphore (:spindel/invalid (try (core/semaphore 0) nil (catch Exception e (ex-data e))))))
  (is (= :semaphore (:spindel/invalid (try (core/semaphore -1) nil (catch Exception e (ex-data e)))))))

(deftest test-semaphore-uses-dynamic-runtime
  (let [s (core/semaphore 5)]
    (core/value (task (acquire! s)))
    (is (= 4 (core/permits s)))
    (core/with-world (core/current-world) (is (= 4 (core/permits s))))))
