(ns org.replikativ.spindel.tests.swap-await-test
  "§2.5 of the 0.2 API cut on both hosts: `swap-await!` takes a same-slice
   snapshot of its source, then commits with a versioned write; an
   unchanged source commits on the first attempt, with one `f` call. A
   source of the wrong kind is refused at the call, before a task is made
   (§5.0), so `f` never runs on it."
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is async]])
            [org.replikativ.spindel.core :as core :refer [spin]]))

(defn- settle
  "`(cb [:ok v])` or `(cb [:error type])` once task `t` completes."
  [t cb]
  (core/value-async t (fn [v err?] (cb (if err? [:error (:type (ex-data v))] [:ok v])))))

(defn- cases
  "[label source-fn expected f-calls] rows."
  []
  [[:signal #(core/signal % 0) [:ok 1] 1]
   [:semaphore #(core/semaphore % 1) [:refused ::core/invalid] 0]])

(defn- run-case [[label mk expected f-calls] done]
  (let [w (core/world {:verify? true})
        src (mk w)
        calls (atom 0)
        check (fn [r]
                (is (= expected r) (name label))
                (is (= f-calls @calls) (name label))
                (done w))
        t (try (core/with-world w (core/swap-await! src (fn [v] (swap! calls inc) (spin (inc v)))))
               (catch #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo) e
                 (check [:refused (:type (ex-data e))])
                 nil))]
    (when t (settle t check))))

#?(:clj
   (deftest swap-await-first-attempt-and-kind
     (doseq [row (cases)]
       (let [p (promise)]
         (run-case row #(deliver p %))
         (core/release-world! (deref p 2000 nil))))))

#?(:cljs
   (deftest swap-await-first-attempt-and-kind
     (async done
            (let [step (fn step [rows]
                         (if-let [row (first rows)]
                           (run-case row (fn [w] (js/setTimeout (fn [] (core/release-world! w) (step (rest rows))) 0)))
                           (done)))]
              (step (cases))))))
