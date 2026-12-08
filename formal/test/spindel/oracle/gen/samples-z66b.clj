;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-z66b.clj
(ns samples-z66b
  (:require [clojure.pprint :as pp]
            [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as v :refer [task]]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]))

(let [w (v/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      target (v/fork! w)
      native (v/fork! target)
      ready (promise)
      op (impl/cleanup-operation target native (fn [ok _] (deliver ready ok) nil))
      held (v/with-world target (task (try nil (finally (v/await-finalization op)))))
      joined (promise)
      parent (v/with-world w
               (task (try nil (finally (v/await-finalization (v/close-world! target))))))
      child (v/fork! w)]
  (v/on-joined parent #(deliver joined true))
  (v/cancel-task! parent)
  (assert (= ::v/forked (:type (try (v/value (v/in-world child parent) 3000 ::timeout) nil
                                    (catch Exception e (ex-data e))))))
  (let [finish (deref ready 3000 nil)]
    (assert finish)
    (finish nil))
  (assert (= true (deref joined 3000 false)))
  (v/release-world! w)
  (assert (v/await-complete w 3000 false))
  (gs/expect-item! (verify/log w) :cancel "z66b: the host cancels the parent task")
  (gs/expect-item! (verify/log w) :finalizer-exit "z66b: the parent's finalizer exits after the target's close")
  (gs/expect-item! (verify/log target) :finalizer-exit "z66b: the target's finalizer exits after the native cleanup")
  (gs/expect-item! (verify/log child) :finalizer-exit "z66b: the copy's inherited finalizer exits")
  (gs/expect! (some #(= :terminal (first %)) (verify/close-events w)) "z66b: a close reaches its terminal")
  (spit "formal/test/spindel/oracle/log-sample-z66b-events.edn"
        (with-out-str (pp/pprint (verify/close-events w))))
  (doseq [[k world] [[:root w] [:target target] [:native native] [:copy child]]]
    (spit (str "formal/test/spindel/oracle/log-sample-z66b-" (name k) ".edn")
          (verify/recording-edn (verify/log world))))
  (java.lang.ref.Reference/reachabilityFence held))
