(ns org.replikativ.spindel.v2.ingress-validation-test
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.engine.context :as legacy]
            [org.replikativ.spindel.v2.core :as v]
            [org.replikativ.spindel.v2.verify :as verify]))

(defn- error-data [f]
  (try (f) ::accepted
       (catch clojure.lang.ExceptionInfo ex (ex-data ex))
       (catch Exception ex (type ex))))

(deftest creation-checks-the-world-before-allocating-a-handle
  (let [w (v/world {:verify? true}) h (v/signal w 1)
        ctx (legacy/create-execution-context)]
    (try
      (doseq [[bad actual] [[nil :nil] [ctx (type ctx)] [h :handle]]]
        (let [expected {:spindel/invalid :signal :expected :world :actual actual}]
          (is (= expected (error-data #(v/signal bad 0))))
          (is (= expected (error-data #(binding [v/*world* bad] (v/signal 0)))))))
      (finally (legacy/stop-context! ctx) (v/release-world! w)))
    (is (:spindel/released (error-data #(v/signal w 0))))))

(deftest cancel-rejects-a-non-task-before-enqueue
  (let [w (v/world {:verify? true}) h (v/signal w 1)]
    (try
      (let [before (count (verify/log w))]
        (is (= {:spindel/invalid :cancel-task :expected :task :actual :signal}
               (error-data #(v/cancel-task! h))))
        (is (= before (count (verify/log w)))))
      (finally (v/release-world! w)))))

(deftest world-operations-reject-a-handle-without-running-host-code
  (let [w (v/world) h (v/signal w 1) ran (atom false)
        f #(reset! ran true)]
    (try
      (doseq [[operation call] [[:host #(v/host! h f)]
                                [:host-call #(v/host-call! h f)]
                                [:send-world #(v/send-world! h f)]
                                [:fork #(v/fork! h {:init-state f})]
                                [:merge #(v/merge! w h)]
                                [:in-world #(v/in-world h h)]
                                [:release-world #(v/release-world! h)]]]
        (is (= {:spindel/invalid operation :expected :world :actual :handle}
               (error-data call))))
      (is (false? @ran))
      (finally (v/release-world! w)))))

(deftest world-state-and-signal-updates-name-the-public-operation
  (let [w (v/world) h (v/deferred w) ran (atom false)
        f (fn [& _] (reset! ran true))]
    (try
      (doseq [[op call] [[:reset-world #(v/reset-world! h {})]
                         [:get-in-world #(v/get-in-world h [])]
                         [:assoc-in-world #(v/assoc-in-world! h [] 0)]
                         [:update-in-world #(v/update-in-world! h [] f)]]]
        (is (= {:spindel/invalid op :expected :world :actual :handle} (error-data call))))
      (doseq [[op call] [[:swap-deltas #(v/swap-deltas! h f)]
                         [:swap-changed? #(v/swap-changed? h f)]]]
        (is (= {:spindel/invalid op :expected #{:signal :cell} :actual :deferred} (error-data call))))
      (is (false? @ran))
      (finally (v/release-world! w)))))
