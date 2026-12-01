;; Merge log sample for the layer-2 oracle (sample 17): the parent's log and the child's own log.
;; From the repository root: clojure -M:bench -i formal/test/spindel/oracle/gen/samples-merge.clj
(require 'org.replikativ.spindel.tests.group-test 'clojure.pprint)
(in-ns 'org.replikativ.spindel.tests.group-test)
(def dir (or (System/getenv "SAMPLE_DIR") "formal/test/spindel/oracle/"))
(defn dump! [path l] (spit path (with-out-str (clojure.pprint/pprint l))) [path (count l) (frequencies (map (comp first :item) l))])

;; 17: a mergeable host fork. The child writes signals s (twice) and t; the parent writes u; the
;; merge adopts s and t as two host writes in the parent, whose observed computation reruns; the
;; child is released.
(let [acc (atom [])
      w (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))})]
  (binding [core/*world* w]
    (let [s (core/signal 1) t (core/signal 2) u (core/signal 3)
          c (spin (+ (iv/get-new (track s)) (iv/get-new (track t))))
          stop (core/observe! c (fn [_ _]))
          child (core/fork! w {:mergeable? true})]
      (core/write! (core/in-world child s) 10)
      (core/write! (core/in-world child s) 11)
      (core/write! (core/in-world child t) 20)
      (binding [core/*world* child] (core/value (core/in-world child c) 1000 :timeout))
      (core/write! u 30)
      (let [cl (verify/log child)]
        (prn :merged (core/merge! w child))
        (core/value c 1000 :timeout)
        (Thread/sleep 100)
        (prn (dump! (str dir "log-sample-17-parent.edn") (verify/log w)))
        (prn (dump! (str dir "log-sample-17-child.edn") cl))
        (prn :divergences @acc)))))
(shutdown-agents)
