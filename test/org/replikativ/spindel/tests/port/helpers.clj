(ns org.replikativ.spindel.tests.port.helpers
  (:require [clojure.test :refer [is]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn checked-fixture [f]
  (let [divergences (atom [])
        w (core/world {:verify? true :hook (verify/checking-hook divergences)})]
    (try
      (binding [core/*world* w] (f))
      (finally
        (core/release-world! w)
        (is (empty? @divergences)
            (str "Rule R divergences: " (vec (take 3 @divergences))))))))

(defn outcome [h]
  (try [:ok (core/value h 5000 ::timeout)] (catch Throwable e [:err e])))

(defn wait-until [pred]
  (let [deadline (+ (System/nanoTime) 5000000000)]
    (loop []
      (cond (pred) true
            (> (System/nanoTime) deadline) false
            :else (do (Thread/sleep 5) (recur))))))

(defn api [sym]
  ;; Missing public operations are executable gap assertions, not load errors.
  (let [f (or (ns-resolve 'org.replikativ.spindel.core sym)
              (do (require 'org.replikativ.spindel.combinators)
                  (ns-resolve 'org.replikativ.spindel.combinators sym)))]
    (is (some? f) (str "Missing v2 public API: " sym))
    f))

(defmacro hot-spin [& body]
  ;; Old eager-reactivity tests hold explicit demand on v2 computations.
  `(let [h# (core/spin ~@body)]
     (core/observe! h# (fn [_# _err?#]))
     h#))
