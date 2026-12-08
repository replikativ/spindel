;; Merge log sample for the layer-2 oracle (sample 17): the parent's log and the child's own log.
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-merge.clj
(require 'org.replikativ.spindel.tests.group-test 'clojure.pprint 'spindel.oracle.gen-support)
(in-ns 'org.replikativ.spindel.tests.group-test)
(alias 'gs 'spindel.oracle.gen-support)
(def dir (or (System/getenv "SAMPLE_DIR") "formal/test/spindel/oracle/"))
(defn dump! [path l] (spit path (verify/recording-edn l)) [path (count l) (frequencies (map (comp first :item) l))])

;; 17: a mergeable host fork. The child writes signals s (twice) and t; the parent writes u; the
;; merge adopts s and t as two host writes in the parent, whose observed computation reruns; the
;; child is released. `merge!` takes a sealed, quiescent child (C2, Z#74), so the child is sealed first.
(let [acc (atom [])
      w (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))})]
  (core/with-world w
    (let [s (core/signal 1) t (core/signal 2) u (core/signal 3)
          c (spin (+ (iv/get-new (track s)) (iv/get-new (track t))))
          stop (core/observe! c (fn [_ _]))
          child (core/fork! w {:mergeable? true})]
      (core/write! (core/in-world child s) 10)
      (core/write! (core/in-world child s) 11)
      (core/write! (core/in-world child t) 20)
      (core/with-world child (core/value (core/in-world child c) 1000 :timeout))
      (core/write! u 30)
      (core/seal! child)
      (let [cl (verify/log child)]
        (gs/expect! (true? (core/merge! w child)) "17: the merge is applied")
        (gs/expect! (= 31 (core/value c 1000 :timeout)) "17: the computation reruns on the merged writes")
        (Thread/sleep 100)
        (gs/expect-item! (verify/log w) #(= [:write 3] (take 2 %)) "17: the merge writes s in the parent")
        (gs/expect-item! (verify/log w) #(= [:write 4] (take 2 %)) "17: the merge writes t in the parent")
        (gs/expect-agrees! acc "17")
        (prn (dump! (str dir "log-sample-17-parent.edn") (verify/log w)))
        (prn (dump! (str dir "log-sample-17-child.edn") cl))
        (prn :divergences @acc)))))
(shutdown-agents)
