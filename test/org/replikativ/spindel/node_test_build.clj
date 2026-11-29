(ns org.replikativ.spindel.node-test-build
  (:require [shadow.build :as build]
            [shadow.build.async :as async]))

(defn run-tests
  {::build/stage :flush}
  [{::build/keys [config] :as state}]
  (async/wait-for-pending-tasks! state)
  (let [process (-> (ProcessBuilder. ["bash" "bin/run-node-tests" (:output-to config)])
                    .inheritIO
                    .start)
        status (.waitFor process)]
    (when-not (zero? status)
      (throw (ex-info (str "ClojureScript tests failed (exit " status ").")
                      {:exit status})))
    state))
