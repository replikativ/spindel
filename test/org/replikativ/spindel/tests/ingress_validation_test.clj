(ns org.replikativ.spindel.tests.ingress-validation-test
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as v]
            [org.replikativ.spindel.testing.verify :as verify]))

(defrecord ForeignContext [])

(defn- error-data [f]
  (try (f) ::accepted
       (catch clojure.lang.ExceptionInfo ex (ex-data ex))
       (catch Exception ex (type ex))))

(deftest creation-checks-the-world-before-allocating-a-handle
  (let [w (v/world {:verify? true}) h (v/signal w 1)
        ctx (->ForeignContext)]
    (try
      (doseq [[bad actual] [[nil :nil] [ctx (type ctx)] [h :handle]]]
        (let [expected {:type ::v/invalid :reason :signal :expected :world :actual actual}]
          (is (= expected (error-data #(v/signal bad 0))))
          (is (= expected (error-data #(v/with-world bad (v/signal 0)))))))
      (finally (v/release-world! w)))
    (is (= ::v/released (:type (error-data #(v/signal w 0)))))))

(deftest cancel-rejects-a-non-task-before-enqueue
  (let [w (v/world {:verify? true}) h (v/signal w 1)]
    (try
      (let [before (count (verify/log w))]
        (is (= {:type ::v/invalid :reason :cancel-task :expected :task :actual :signal}
               (error-data #(v/cancel-task! h))))
        (is (= before (count (verify/log w)))))
      (finally (v/release-world! w)))))

(deftest world-operations-reject-a-handle-without-running-host-code
  (let [w (v/world) h (v/signal w 1) ran (atom false)
        f #(reset! ran true)]
    (try
      (doseq [[operation call] [[:host #(engine/host! h f)]
                                [:host-call #(v/host-call! h f)]
                                [:send-world #(v/send-world! h f)]
                                [:fork #(v/fork! h {:init-state f})]
                                [:merge #(v/merge! w h)]
                                [:in-world #(v/in-world h h)]
                                [:release-world #(v/release-world! h)]]]
        (is (= {:type ::v/invalid :reason operation :expected :world :actual :handle}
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
        (is (= {:type ::v/invalid :reason op :expected :world :actual :handle} (error-data call))))
      (doseq [[op call] [[:swap-deltas #(v/swap-deltas! h f)]
                         [:swap-changed! #(v/swap-changed! h f)]]]
        (is (= {:type ::v/invalid :reason op :expected #{:signal :cell} :actual :deferred} (error-data call))))
      (is (false? @ran))
      (finally (v/release-world! w)))))
