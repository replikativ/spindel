;; clojure -M dev/chunks/for.clj [large]
;; Prints case, variant, median ms and JVM allocated bytes.
;; JVM experiment for finite, pure EDN comprehensions. The transient is
;; private to one synchronous call. No suspension or public positions.
(require '[org.replikativ.spindel.core :as sp])
(load-file "dev/scripts/weekly-perf/common.clj")

(defmacro collect [bindings body]
  (letfn [(level [[[binding source] & more] init]
            (let [acc (gensym "acc")
                  [mods nested] (split-with (comp keyword? first) more)
                  emit (if (seq nested) (level nested acc) `(conj! ~acc ~body))
                  step (reduce (fn [form [k expr]]
                                 (case k
                                   :let `(let ~expr ~form)
                                   :when `(if ~expr ~form ~acc)
                                   :while `(if ~expr ~form (reduced ~acc))))
                               emit (reverse mods))]
              `(reduce (fn [~acc ~binding] ~step) ~init ~source)))]
    `(persistent! ~(level (partition 2 bindings) `(transient [])))))

(defmacro vector-collect [bindings body]
  ;; Compare a specialized leaf loop for a single stock JVM vector with
  ;; reduce's own leaf loop. Both consume the full result synchronously.
  (let [[binding source & mods] bindings
        out (with-meta (gensym "out") {:tag 'clojure.lang.ITransientCollection})
        step (reduce (fn [form [k expr]]
                       (case k
                         :let `(let ~expr ~form)
                         :when `(when ~expr ~form)))
                     `(.conj ~out ~body)
                     (reverse (partition 2 mods)))]
    `(let [^clojure.lang.PersistentVector v# ~source
           ~out (transient [])
           n# (count v#)]
       (loop [i# 0]
         (when (< i# n#)
           (let [a# (.arrayFor v# i#)
                 end# (alength a#)]
             (dotimes [j# end#]
               (let [~binding (aget a# j#)] ~step))
             (recur (+ i# end#)))))
       (persistent! ~out))))

(defmacro variants [source bindings body]
  `[(fn [~source] (into [] (for ~bindings ~body)))
    (fn [~source] (sp/into [] (sp/for ~bindings ~body)))
    (fn [~source] (sp/spin (collect ~bindings ~body)))
    ~(when (every? #{:let :when} (take-nth 2 (drop 2 bindings)))
       `(fn [~source] (sp/spin ((fn [] (vector-collect ~bindings ~body))))))])

(def large? (= "large" (first *command-line-args*)))
(def n (if large? 50000 5000))
(def xs (vec (range n)))
(def flat (variants src [x src :when (odd? x)] (inc x)))
(def cases
  [[:vector (constantly xs) flat]
   [:range #(range n) flat]
   [:chunked #(map identity (range n)) flat]
   [:single #(take n (iterate inc 0)) flat]
   [:sparse #(range n) (variants src [x src :when (zero? (mod x 200))] (inc x))]
   [:map (constantly (zipmap xs xs)) (variants src [[k v] src :when (odd? k)] (inc v))]
   [:set (constantly (set xs)) flat]
   [:orders (constantly (mapv #(hash-map :id % :price (inc %)) xs))
    (variants src [{:keys [id price]} src :when (odd? id) :let [total (* price 2)]] [id total])]
   [:nested (constantly (subvec xs 0 (quot n 5)))
    (variants src [x src y [0 1 2 3] :while (< y 3) :when (odd? (+ x y))] [x y])]])

(defn trial [[kind source fs] impl warmup repeats]
  (let [expected ((first fs) (source))
        run (nth fs impl)
        m (weekly-perf.common/measure
           {:operations 1 :warmup warmup :repeats repeats
            :setup #(vector (sp/world {:slice-ms 0 :budget 1000000}) (source))
            :cleanup (fn [[w _]] (sp/release-world! w) (assert (true? (sp/await-complete w 10000 :timeout))))
            :validate (fn [_ v] (assert (= v expected) [kind impl]))}
           (fn [[w input]] (sp/with-world w (if (zero? impl) (run input) (sp/value (run input) 10000 :timeout)))))]
    (when (> repeats 1)
      (println (name kind) (nth ["core" "lazy" "collect" "indexed"] impl)
               (/ (:median-elapsed-ns m) 1e6) (:median-jvm-thread-allocated-bytes m)))))

;; Rotate run order and keep lazy position construction in the smaller run.
(def runs
  (vec (for [c cases
             i (if large? [0 2 3] [0 1 2 3])
             :when (or (not= i 3) (#{:vector :orders} (first c)))]
         [c i])))

(doseq [[c i] runs] (trial c i 10 1))
(doseq [order [runs (reverse runs) runs] [c i] order]
  (trial c i 15 25))
