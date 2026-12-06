(ns org.replikativ.spindel.tests.binding-cljc-test
  "B10 on both platforms: a body keeps the bindings it makes across effects
   and starts from its creator's (CLJS: declared vars only, via `convey`);
   the resuming side's bindings do not reach it and its own do not leak."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as core :refer [task await spin track]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def ^:dynamic *x* :root)
(def ^:dynamic *y* :root)

(core/convey *y*)

(defn- now
  "The settled outcome of `h`. CLJS inline worlds without a time
   slice settle synchronously."
  [h]
  #?(:clj (try (core/value h 2000 ::timeout) (catch Exception e [:err (ex-message e)]))
     :cljs (let [a (atom ::pending)]
             (core/value-async h (fn [v err?] (reset! a (if err? [:err (ex-message v)] v))))
             @a)))

;; no time slice: an inline operation completes before it returns however
;; slow the host is (#363's default 5 ms slice can spill a slow turn, and a
;; synchronous read would see it pending)
(defn- in-world [f]
  (let [w (core/world {:slice-ms nil})]
    (try (core/with-world w (f)) (finally (core/release-world! w)))))

(deftest a-body-binding-spans-an-effect
  (in-world
   #(let [d (core/deferred)
          t (task (binding [*x* :inner] (let [a *x*] (await d) [a *x*])))]
      (is (= :root *x*) "the parked body's binding does not leak out")
      (binding [*x* :deliverer] (core/deliver! d :go))
      (is (= [:inner :inner] (now t)) "the deliverer's binding does not leak in")
      (is (= :root *x*)))))

(deftest a-binding-exits-to-the-outer-value
  (in-world
   #(let [d (core/deferred)
          t (task (let [a (binding [*x* :inner] (await d) *x*)] [a *x*]))]
      (core/deliver! d :go)
      (is (= [:inner :root] (now t))))))

(deftest nested-bindings-of-one-var
  (in-world
   #(let [d (core/deferred) e (core/deferred)
          t (task (binding [*x* :outer]
                    (let [a (binding [*x* :inner] (await d) *x*)
                          _ (await e)]
                      [a *x*])))]
      (core/deliver! d 1)
      (core/deliver! e 2)
      (is (= [:inner :outer] (now t))))))

(deftest a-set-inside-a-body-binding-persists-across-an-effect
  (in-world
   #(let [d (core/deferred)
          t (task (binding [*x* :inner] (set! *x* :changed) (await d) *x*))]
      (core/deliver! d :go)
      (is (= :changed (now t)))
      (is (= :root *x*)))))

(deftest a-child-task-starts-from-the-live-binding
  (in-world
   #(let [d (core/deferred)
          t (task (let [c (binding [*x* :inner] (task (await d) *x*))] (await c)))]
      (core/deliver! d :go)
      (is (= :inner (now t))))))

(deftest a-declared-host-binding-reaches-the-body
  (in-world
   #(let [d (core/deferred)
          t (binding [*y* :creator] (task (let [a *y*] (await d) [a *y*])))]
      (binding [*y* :deliverer] (core/deliver! d :go))
      (is (= [:creator :creator] (now t))))))

(deftest a-computation-reruns-with-its-creators-declared-binding
  (in-world
   #(let [x (core/signal 1)
          seen (atom [])
          c (binding [*y* :creator] (spin [(iv/get-new (track x)) *y*]))
          unobserve (core/observe! c (fn [v _] (swap! seen conj v)))]
      (binding [*y* :writer] (core/write! x 2))
      (is (= [[1 :creator] [2 :creator]] @seen))
      (unobserve))))

(deftest cancelling-inside-a-body-binding-unwinds-with-its-value
  (in-world
   #(let [d (core/deferred)
          cleaned (atom nil)
          t (task (binding [*x* :inner]
                    (try (await d) (finally (reset! cleaned *x*)))))]
      (binding [*x* :canceller] (core/cancel-task! t))
      (is (= :inner @cleaned))
      (is (= :root *x*)))))

(deftest with-world-in-a-parked-body-does-not-leak
  ;; with-world expands to clojure.core/binding: a body region on both hosts
  (in-world
   #(let [a (core/current-world)
          b (core/world {:slice-ms nil})
          d (core/deferred)
          t (task (core/with-world b (await d) (identical? b (core/current-world))))]
      (try
        (is (identical? a (core/current-world)) "the host keeps its world while the task is parked")
        (core/deliver! d 1)
        (is (identical? a (core/current-world)) "and after it resumed")
        (is (false? (now t)) "inside a body, current-world is the slice's world")
        (finally (core/release-world! b))))))
