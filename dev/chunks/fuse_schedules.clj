;; clojure -J-Xmx1g -M dev/chunks/fuse_schedules.clj
(ns fuse-schedules
  (:require [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.experimental :as ex]))
(defn program [scope source sink]
  (let [p (case source
            :input '(sp/map inc (sp/await gate))
            :init '(sp/aseq [i (sp/await gate)] (when (< i 10) [i (inc i)]))
            :function '(sp/map (sp/await gate) [1 2 3])
            :for-input '(sp/for [x (sp/await gate) :when (odd? x)] (inc x))
            :for-body '(sp/for [x [1 2 3]] (+ x (sp/await gate)))
            :for-guard '(sp/for [x [1 2 3] :when (odd? (+ (sp/await gate) x))] x)
            :gen-body '(sp/aseq [i 0] (when (< i 5) [(+ (sp/await gate) i) (inc i)]))
            :source '(sp/map inc p)
            :filter '(sp/filter odd? p))
        q (case sink
            :take (list 'sp/into [] (list 'sp/take 2 p))
            :reduce (list 'sp/reduce '+ 0 p)
            :into (list 'sp/into [] p))]
    (eval (list 'fn '[fast? gate p]
                (list scope (list 'sp/await (list 'if 'fast? (list 'ex/fuse q) q)))))))
(defn run [fast? f source cancel?]
  (let [w (sp/world {:slice-ms 0})
        starts (atom [])]
    (try
      (sp/with-world w
        (let [gate (sp/deferred)
              p (sp/aseq [i 0] (when (< i 6) (swap! starts conj i) [(+ i (sp/await gate)) (inc i)]))
              h (f fast? gate p)
              deliver (fn [world a]
                        (sp/deliver! (sp/in-world world gate)
                                     (case source
                                       (:input :for-input) [a (inc a) (+ 2 a)]
                                       :function (if (even? a) inc dec)
                                       a)))
              read-h (fn [world] (try (sp/value (sp/in-world world h) 2000 :timeout)
                                      (catch Throwable e [:failure (ex-message e)])))
              log @starts
              child (sp/fork! w)]
          (try
            (when cancel? (sp/cancel-task! (sp/in-world child h)))
            (deliver child 2)
            (let [v (read-h child) c @starts]
              (deliver w 3)
              [log v c (read-h w) @starts])
            (finally (sp/release-world! child)))))
      (finally (sp/release-world! w)))))
(try
  (let [results
        (frequencies
         (for [scope '[sp/task sp/spin]
               source [:input :init :function :for-input :for-body :for-guard :gen-body :source :filter]
               sink [:into :take :reduce]
               :let [f (try (program scope source sink) (catch Throwable e (prn :compile scope source sink (ex-message e)) nil))]
               cancel? (if (= scope 'sp/task) [false true] [false])]
           (if-not f :compile
                   (let [a (run false f source cancel?) b (run true f source cancel?)]
                     (cond (not= a b) (do (prn :different scope source sink cancel? a b) :different)
                           (some #{:timeout} a) :timeout
                           :else :match)))))]
    (prn results) (assert (= {:match 81} results)))
  (finally (shutdown-agents)))
