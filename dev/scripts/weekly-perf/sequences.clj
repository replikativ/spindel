(ns weekly-perf.sequences
  "bin/engine-baseline sequences [checkout]. One operation per input element
   (per await in the task cases). Timings include construction of the output
   and its consumption, excluding fixtures, result checks and world cleanup."
  (:require [clojure.java.io :as io]
            [is.simm.partial-cps.sequence :as ps]
            [org.replikativ.spindel.core :as sp]))

(load-file (str (io/file (.getParentFile (io/file *file*)) "common.clj")))
(require '[weekly-perf.common :as perf])

(def xs (vec (range 5000)))
(def expected (vec (for [x xs :when (odd? x)] (inc x))))

(defn- check! [expected actual]
  (when-not (= expected actual)
    (throw (ex-info "Sequence benchmark mismatch" {:expected expected :actual actual}))))

(defn- read! [h] (sp/value h 10000 ::timeout))
(defn- collect [p] (read! (sp/into [] p)))
(defn- select-odds [src] (sp/for [x src :when (odd? x)] (inc x)))

(defn- release! [w]
  (sp/release-world! w)
  (check! true (sp/await-complete w 10000 ::timeout)))

(defn- fixture [kind]
  (let [w (sp/world {:budget 10000000 :slice-ms 0})]
    (try
      (sp/with-world w
        [w (case kind
             :warm-input (let [p (sp/from-coll xs)] (check! xs (collect p)) p)
             :warm-output (let [p (select-odds xs)] (check! expected (collect p)) p)
             :ready (let [t (sp/task 1)] (check! 1 (read! t)) t)
             nil)])
      (catch Throwable e (release! w) (throw e)))))

(defn- fork-read [src]
  (let [child (sp/fork! (sp/current-world))]
    (try
      [(collect src) (sp/with-world child (collect (sp/in-world child src)))]
      (finally (release! child)))))

(def cases
  [[:clojure expected (fn [_] (vec (for [x xs :when (odd? x)] (inc x))))]
   [:partial-cps expected (fn [_] ((ps/into [] (ps/for [x xs :when (odd? x)] (inc x))) identity (fn [e] (throw e))))]
   [:vector expected (fn [_] (collect (select-odds xs)))]
   [:position expected (fn [_] (collect (select-odds (sp/from-coll xs))))]
   [:warm-input expected #(collect (select-odds %))]
   [:warm-output expected collect]
   [:pipeline expected (fn [_] (collect (sp/take (count xs) (sp/map inc (sp/filter odd? xs)))))]
   [:vector-reduce expected (fn [_] (read! (sp/reduce (fn [a x] (if (odd? x) (conj a (inc x)) a)) [] xs)))]
   [:vector-stages expected (fn [_] (read! (sp/into [] (sp/comp (sp/filter odd?) (sp/map inc)) xs)))]
   [:seq-stages expected (fn [_] (read! (sp/into [] (sp/comp (sp/filter odd?) (sp/map inc)) (seq xs))))]
   [:range-stages expected (fn [_] (read! (sp/into [] (sp/comp (sp/filter odd?) (sp/map inc)) (range (count xs)))))]
   [:clojure-unchunked expected (fn [_] (into [] (comp (filter odd?) (map inc)) (take (count xs) (iterate inc 0))))]
   [:unchunked-stages expected (fn [_] (read! (sp/into [] (sp/comp (sp/filter odd?) (sp/map inc))
                                                      (take (count xs) (iterate inc 0)))))]
   [:position-stages expected (fn [_] (read! (sp/into [] (sp/comp (sp/filter odd?) (sp/map inc)) (sp/from-coll xs))))]
   [:reduce (reduce + 0 xs) (fn [_] (read! (sp/reduce + 0 (sp/from-coll xs))))]
   [:ready (count xs) (fn [t]
                        (read! (sp/task (loop [i 0]
                                          (if (< i (count xs)) (recur (+ i (sp/await t))) i)))))]
   [:pending (count xs) (fn [_]
                          (read! (sp/task (loop [i 0]
                                            (if (< i (count xs)) (recur (+ i (sp/await (sp/task 1)))) i)))))]
   [:shared [expected expected] (fn [_] (let [p (select-odds xs)] [(collect p) (collect p)]))]
   [:fork [expected expected] (fn [_] (fork-read (select-odds xs)))]])

(defn- measure [[kind result run] instrument]
  (perf/measure {:operations (count xs)
                 :warmup (if instrument 0 12)
                 :repeats (if instrument 1 9)
                 :setup #(fixture kind)
                 :cleanup (fn [[w]] (release! w))
                 :validate (fn [_ actual] (check! result actual))}
                (fn [[w input]] (sp/with-world w (if instrument (instrument #(run input)) (run input))))))

;; Redefining engine vars affects JIT compilation. Finish all timings first.
(defn- counts [scenario]
  (let [calls (atom {})
        wrappers (into {} (for [sym '[start-realizer! new-task! new-run! park!]
                                :let [v (ns-resolve 'org.replikativ.spindel.impl.engine sym)
                                      f @v]]
                            [v (fn [& args]
                                 (swap! calls update sym (fnil inc 0))
                                 (apply f args))]))]
    (measure scenario #(with-redefs-fn wrappers %))
    @calls))

;; Warm the common engine paths before comparing cold and cached inputs.
(doseq [scenario cases :when (#{:vector :position} (first scenario))]
  (measure scenario nil))

(doseq [scenario cases]
  (prn (assoc (measure scenario nil) :scenario (first scenario))))
(doseq [scenario cases]
  (prn {:scenario (first scenario) :calls (counts scenario)}))
