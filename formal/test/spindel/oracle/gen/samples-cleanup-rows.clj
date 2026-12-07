;; §3.2 cleanup table, Z#56 (formal/sample-91, docs/readings.md R3-S3): oracle log sample 92.
;;
;; 92  sample 91's root shape with a timer instead of the savepoint and no fork-local task: C awaits a task L
;;     (parked on a deferred) and creates K, whose task T awaits C; K sleeps on a timer. C is observed, then the
;;     world is released. T21's cascade fails L, C's run fails and C is collected; K is cancelled and unwinds on its
;;     cancelling timer, so K's run keeps a cleanup entry whose stored rows hold T. T's run retires with ::cancelled:
;;     a done task leaves its owner scope when its run retires (Z#56), so that entry no longer retains it and T's
;;     row goes in the same commit. K's owner stays C's id in the engine (§3.3 step 2 says owner := ⊥; the engine
;;     fix is in spindel#405), pinned in oracle_test `cleanup-rows-sample-92`.
;;
;; From the repository root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -Sdeps '{:paths ["src" "test" "formal/test"]}' -M \
;;     -i formal/test/spindel/oracle/gen/samples-cleanup-rows.clj
;; Log: log-sample-92-w.edn.
(ns samples-cleanup-rows
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [task spin await]]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l]
  (spit path (verify/recording-edn l true))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn- in [w g] (core/with-world w (g)))
(defn- settle [] (Thread/sleep 80))

(let [acc (atom [])
      w (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))})
      d (in w #(core/deferred))
      lt (in w #(task (await d)))
      self (atom nil)
      c (in w #(spin (let [k (task (let [_t (task (await @self))] (core/sleep 100000) :k))]
                       (let [a (await lt) b (await k)] [a b]))))
      _ (reset! self c)
      _stop (in w #(core/observe! c (fn [_ _])))]
  (settle)
  (reset! self nil)
  (core/release-world! w)
  (settle)
  (gs/expect-item! (verify/log w) :observe "92: C is observed")
  (gs/expect-item! (verify/log w) #(and (= :arm (first %)) (= :timer (nth % 2 nil))) "92: K sleeps on a timer")
  (gs/expect-item! (verify/log w) :release-world "92: the world is released")
  (gs/expect-agrees! acc "92")
  (prn :sample 92 (dump! (str dir "log-sample-92-w.edn") (verify/log w)) :violations @acc))

(shutdown-agents)
