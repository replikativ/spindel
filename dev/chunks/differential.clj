;; clojure -J-Xmx1g -M dev/chunks/differential.clj 510 511 512 513
;; Generate each pipeline once and vary inputs, callbacks and fork schedules.
;; :once deliberately violates purity to expose replay of successful work.
(ns differential
  (:require [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.experimental :as ex]))

(defn program [source ops sink]
  (let [init (if (#{:gen :gen-for} source) '(sp/aseq [i 0] (produce i)) 'xs)
        base (if (#{:for :gen-for} source) (list 'sp/for ['x init :when '(keep? x)] '(project x)) init)
        pipe (reduce (fn [p [i op]] (list (if (= op :map) 'sp/map 'sp/filter) (list 'nth 'fs i) p))
                     base (map-indexed vector ops))
        body (case sink
               :into (list 'sp/into [] pipe)
               :take (list 'sp/into [] (list 'sp/take 'limit pipe))
               :reduce (list 'sp/reduce 'rf 'seed pipe))]
    (eval (list 'fn '[fast? xs produce keep? project fs limit rf seed]
                (list 'if 'fast? (list 'ex/fuse body) body)))))

(defn normal [v]
  (cond (reduced? v) [::reduced (normal @v)]
        (vector? v) (mapv normal v)
        :else v))

(defn run [fast? f {:keys [xs ops limit stop throw-at seed fail-source behavior fork?]}]
  (let [w (sp/world {:slice-ms 0 :budget 1000000})
        calls (volatile! [])
        record (fn [k x]
                 (vswap! calls conj [k (normal x)])
                 (when (and throw-at
                            (case behavior
                              :once (= throw-at (count @calls))
                              :pure (zero? (mod (hash [k (normal x)]) (inc throw-at)))))
                   (throw (ex-info "callback" {:k k :x (normal x)}))))
        produce (fn [i]
                  (record :source i)
                  (if (= i fail-source) false
                      (when (< i (count xs)) [(nth xs i) (inc i)])))
        keep? (fn [x] (record :when x) (not= 0 x))
        project (fn [x] (record :project x) [x])
        fs (mapv (fn [i [op g]] (fn [x] (record [op i] x) (g x))) (range) ops)
        rf (fn [a x]
             (record :rf x)
             (let [i (if (and (vector? a) (= 3 (count a))) (inc (first a)) 1)
                   v [i a x]]
               (if (= stop i) (reduced v) v)))]
    (try
      (sp/with-world w
        (let [h (f fast? xs produce keep? project fs limit rf seed)
              read-h (fn [h] (try (let [v (sp/value h 3000 ::timeout)]
                                    (assert (not= v ::timeout))
                                    [:ok (normal v)])
                                  (catch Exception e [:error (class e) (ex-message e) (ex-data e)])))]
          (let [first-read [(read-h h) @calls (read-h h) @calls]
                child (when fork? (sp/fork! w))]
            (try
              (let [target (if child (sp/in-world child h) h)]
                (sp/rerun! target)
                [first-read (read-h target) @calls (when child (read-h h))])
              (finally (when child (sp/release-world! child)))))))
      (finally (sp/release-world! w)))))

(defn check [seed trials]
  (let [rng (java.util.Random. seed)
        pick (fn [v] (nth v (.nextInt rng (count v))))
        counts (atom {})
        wrap (fn [k f] (fn [& args] (swap! counts update k (fnil inc 0)) (apply f args)))
        page ex/fold-pages gen ex/fold-generator
        choices {:map [identity vector reduced (constantly nil) (constantly false) unreduced]
                 :filter [identity some? nil? reduced? (constantly true) (constantly false)]}
        stats (atom {})]
    (with-redefs [ex/fold-reduce (wrap :reduce ex/fold-reduce) ex/fold-pages (wrap :page page) ex/fold-generator (wrap :generator gen)]
      (doseq [i (range 60)
              :let [source (pick [:vec :for :gen :gen-for])
                    sink (pick [:into :take :reduce])
                    kinds (vec (repeatedly (+ (if (= :vec source) 1 0) (.nextInt rng 5)) #(pick [:map :filter])))
                    f (program source kinds sink)]
              j (range trials)]
        (let [n (if (and (zero? j) (not= sink :reduce)) (pick [127 128 129 1023 1024 1025]) (.nextInt rng 20))
              params {:xs (vec (repeatedly n #(pick [0 1 -1 false nil :k [] {} ""])))
                      :ops (mapv (fn [k] [k (pick (choices k))]) kinds)
                      :seed (pick [nil 0 [] false (reduced :seed)])
                      :limit (pick [-1 0 1 2 6 129 1024 1025])
                      :fail-source (pick [nil nil nil 4])
                      :stop (pick [nil 1 3 10])
                      :throw-at (pick [nil nil nil 1 5 11 21 40])}
              behavior (if (even? j) :pure :once)
              params (assoc params :behavior behavior :fork? (zero? (mod j 7)))
              a (run false f params)
              b (run true f params)]
          (let [kind (cond
                       (not= (first a) (first b)) :initial
                       (not= (last a) (last b)) :parent
                       (not= (second a) (second b)) :rerun-outcome
                       (not= (nth a 2) (nth b 2)) :rerun-trace
                       :else :match)]
            (swap! stats update [behavior kind] (fnil inc 0))
            (when (not= :match kind)
              (throw (ex-info "mismatch" {:seed seed :i i :j j :shape [source kinds sink] :a a :b b})))))))
    (prn :seed seed :cases (* 60 trials) :paths @counts :stats @stats)))
(try
  (doseq [seed (map parse-long (or (seq *command-line-args*) ["510"]))]
    (check seed 100))
  (finally (shutdown-agents)))
