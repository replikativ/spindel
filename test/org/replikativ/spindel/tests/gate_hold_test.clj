(ns org.replikativ.spindel.tests.gate-hold-test
  "A test that holds a world's gate owes what every holder owes (H2): the
   hand-off at its release. A drainer scheduled before the hold can run
   during it and lose the gate, relying on the holder; a raw unlock then
   strands the queued work (once a flake of the store layer: its queued fork
   was never processed). `with-held-gate`'s releases against the raw one."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.gate :refer [with-held-gate]]))

(defn- bound? [h] (some? (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0)))

(deftest a-drainer-that-loses-the-gate-to-a-hold-relies-on-its-release
  ;; a signal creation is queued and its drainer captured (scheduled, not
  ;; started); the hold starts, the drainer runs on another thread and loses
  ;; the gate; then the hold is released
  (doseq [[what hold expected]
          [["a raw unlock strands the item"
            (fn [w run-late!] (let [lk (rw/g w rw/W-LOCK)] (hs/lock! lk) (run-late!) (hs/unlock! lk)))
            {:drainers 0 :queued 1 :bound false}]
           ["with-held-gate hands off: the item gets a drainer"
            (fn [w run-late!] (with-held-gate [w] (run-late!)))
            {:drainers 1 :queued 1 :bound true}]
           ["with-held-gate :turn processes it on this thread"
            (fn [w run-late!] (with-held-gate [w :turn] (run-late!)))
            {:drainers 0 :queued 0 :bound true}]
           ["with-held-gate :strand leaves it to the test"
            (fn [w run-late!] (with-held-gate [w :strand] (run-late!)))
            {:drainers 0 :queued 1 :bound false}]]]
    (let [q (java.util.concurrent.ConcurrentLinkedQueue.)
          ex (reify java.util.concurrent.Executor (execute [_ r] (.add q r)))
          w (core/world {:executor ex :inline? false})
          s (core/with-world w (core/signal 0))
          ^Runnable late (.poll q)
          pump! #(loop [n 0] (if-let [^Runnable r (.poll q)] (do (.run r) (recur (inc n))) n))]
      (testing what
        (is (some? late) "the creation's drainer is scheduled")
        (hold w #(doto (Thread. late) (.start) (.join 5000)))
        (let [queued (count (seq (rw/g w rw/W-INGRESS)))
              drainers (pump!)]
          (is (= expected {:drainers drainers :queued queued :bound (bound? s)}))))
      (#'engine/process! w)
      (is (bound? s) "a drain processes it")
      (core/release-world! w)
      (pump!))))

(deftest a-held-gate-is-released-when-the-body-or-the-turn-throws
  ;; every release mode lets go of the gate on a throw of the body, and :turn
  ;; on a throw of its turn (`process-held!` releases in its finally)
  (let [w (core/world {:inline? false :executor (reify java.util.concurrent.Executor (execute [_ _]))})
        ^java.util.concurrent.locks.ReentrantLock lk (rw/g w rw/W-LOCK)
        thrown #(try (%) :returned (catch clojure.lang.ExceptionInfo e (ex-message e)))]
    (doseq [release [nil :turn :strand]]
      (testing (str "the body throws, release " release)
        (is (= "body" (thrown #(case release
                                 nil (with-held-gate [w] (throw (ex-info "body" {})))
                                 :turn (with-held-gate [w :turn] (throw (ex-info "body" {})))
                                 :strand (with-held-gate [w :strand] (throw (ex-info "body" {})))))))
        (is (not (.isLocked lk)))))
    (testing "the turn throws"
      (is (= "turn" (thrown #(with-redefs-fn {#'engine/run-turn! (fn [_] (throw (ex-info "turn" {})))}
                               (fn [] (with-held-gate [w :turn] :body))))))
      (is (not (.isLocked lk))))))
