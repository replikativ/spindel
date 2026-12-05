(require '[sci.core :as sci])

;; SCI-only control for the repeated fork/retire slowdown. Print milliseconds
;; for each successive batch so a change over the lifetime of a parent is visible.
(let [parent (sci/init {:runtime-mode :forkable})
      elapsed-ms (fn [start end] (/ (- end start) 1e6))]
  (try
    (sci/eval-string* parent
                      "(def state (atom 17))
                       (defn step [seed n]
                         (swap! state + seed (reduce (fn [a i] (+ a i)) 0 (range n))))")
    (dotimes [batch 24]
      (let [samples
            (mapv (fn [i]
                    (let [start (System/nanoTime)
                          child (sci/fork parent)
                          forked (System/nanoTime)
                          evaluated (try
                                      (let [result (sci/eval-string* child (str "(step " i " 4096)"))]
                                        (when-not (= (+ 17 i 8386560) result)
                                          (throw (ex-info "Unexpected SCI result" {:result result})))
                                        (System/nanoTime))
                                      (finally (sci/retire! child)))
                          retired (System/nanoTime)]
                      [(elapsed-ms start forked) (elapsed-ms forked evaluated)
                       (elapsed-ms evaluated retired)]))
                  (range 64))
            [fork evaluate retire] (apply mapv + samples)]
        (prn {:batch batch :fork-ms fork :evaluate-ms evaluate :retire-ms retire})))
    (finally (sci/retire! parent))))
