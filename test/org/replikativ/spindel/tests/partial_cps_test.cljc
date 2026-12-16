(ns org.replikativ.spindel.tests.partial-cps-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [async deftest is]])
            [is.simm.partial-cps.async :as pcps #?@(:cljs [:include-macros true])]
            [org.replikativ.spindel.core :as core :refer [task await-op]]
            [org.replikativ.spindel.savepoint :as sp]))

(defn- immediate [resolve _] (resolve 1))
(defn- reject-and-drop [_ reject]
  (reject (ex-info "retry" {}))
  nil)

(defn- bouncing [op]
  (pcps/async
   (loop [i 0]
     (if (< i 5)
       (recur (+ i (try (pcps/await op)
                        (catch #?(:clj Exception :cljs :default) _ 1))))
       i))))

(defn- start-and-drop [resolve reject]
  ;; An ordinary callback starts work inside a live trampoline and
  ;; discards the return value that would drive the nested loop.
  ((pcps/async (pcps/await immediate))
   (fn [_] ((bouncing immediate) resolve reject) nil)
   reject))

(defn- run-ops [world]
  (core/with-world world
    (task
     (let [nested (await-op start-and-drop)
           recovered (await-op (bouncing reject-and-drop))]
       [nested recovered]))))

(defn- repeat-close [world]
  (let [close (sp/close-op (sp/open! world))
        op (pcps/async
            (pcps/await close)
            ;; Subsequent closes deliver inline on the same stack.
            (loop [i 0]
              (if (< i 5000)
                (do (pcps/await close) (recur (inc i)))
                i)))]
    (core/with-world world (task (await-op op)))))

(defn- check-completion [run expected done]
  #?(:clj
     (let [world (core/world)]
       (try
         (is (= expected (core/value (run world) 2000 ::timeout)))
         (finally (core/release-world! world)))
       (is (true? (core/await-complete world 2000 ::timeout))))
     :cljs
     (let [world (core/world)
           finished? (atom false)
           timer (js/setTimeout
                  (fn []
                    (when (compare-and-set! finished? false true)
                      (is false "Operation or world completion stalled")
                      (core/release-world! world)
                      (done))) 2000)]
       (core/value-async
        (run world)
        (fn [value error?]
          (is (= [expected false] [value error?]))
          (core/on-complete world
                            (fn []
                              (when (compare-and-set! finished? false true)
                                (js/clearTimeout timer)
                                (js/setTimeout done 0))))
          (core/release-world! world))))))

(deftest dropped-bounces-settle-and-join
  #?(:clj (check-completion run-ops [5 5] nil)
     :cljs (async done (check-completion run-ops [5 5] done))))

(deftest awaiting-an-already-closed-session-is-stack-safe
  #?(:clj (check-completion repeat-close 5000 nil)
     :cljs (async done (check-completion repeat-close 5000 done))))
