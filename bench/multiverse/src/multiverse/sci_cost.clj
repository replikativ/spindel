(ns multiverse.sci-cost
  (:require [org.replikativ.spindel.core :as s]
            [sci.core :as sci]))

(defn- close! [world]
  (s/release-world! world)
  (when-not (true? (s/await-complete world 30000 :timeout))
    (throw (ex-info "World did not complete" {}))))

(defn- evaluate! [parent source]
  (let [ctx (sci/fork parent)]
    (try (sci/eval-string* ctx source)
         (finally (sci/retire! ctx)))))

(defn- sample! [world ctx inputs wrapped?]
  (let [start (System/nanoTime)
        results (mapv (fn [source]
                        (if wrapped?
                          (let [child (s/fork! world)]
                            (try (binding [s/*world* child] (evaluate! ctx source))
                                 (finally (close! child))))
                          (evaluate! ctx source)))
                      inputs)]
    {:elapsed-ns (- (System/nanoTime) start) :results results}))

(defn measure! [candidates pairs]
  (when-not (and (pos-int? candidates) (pos-int? pairs))
    (throw (ex-info "Expected positive candidates and pairs" {})))
  (let [ctx (sci/init {:runtime-mode :forkable})
        world (s/world)]
    (try
      (sci/eval-string* ctx "(def state (atom 17))
                             (defn step [seed n]
                               (swap! state + seed (loop [i 0 total 0]
                                                     (if (< i n) (recur (inc i) (+ total i)) total))))")
      (mapv
       (fn [steps]
         (let [inputs (mapv #(str "(step " % " " steps ")") (range candidates))
               expected (mapv #(+ 17 % (quot (* steps (dec steps)) 2)) (range candidates))
               run (fn [wrapped?]
                     (let [{:keys [elapsed-ns results]} (sample! world ctx inputs wrapped?)]
                       (when-not (and (= expected results) (= 17 (sci/eval-string* ctx "@state")))
                         (throw (ex-info "SCI branch isolation or result mismatch" {:steps steps})))
                       elapsed-ns))]
           (dotimes [_ 2] (run false) (run true))
           {:interpreter-steps steps
            :pairs (mapv (fn [i]
                           (let [order (if (even? i) [false true] [true false])
                                 times (into {} (map (fn [wrapped?] [wrapped? (run wrapped?)]) order))]
                             {:first (if (even? i) :sci :wrapped)
                              :sci-ns (times false) :wrapped-ns (times true)}))
                         (range pairs))}))
       [0 4096 262144])
      (finally (try (close! world) (finally (sci/retire! ctx)))))))
