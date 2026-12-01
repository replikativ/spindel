(ns samples-z66
  (:require [clojure.pprint :as pp]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.testing.verify :as verify]))

(let [errors (atom [])
      root (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook (verify/checking-hook errors))})
      target (core/fork! root)
      ready (promise)
      op (core/cleanup-operation root target (fn [ok _] (deliver ready ok) nil))]
  (try
    (binding [core/*world* root]
      (let [t (task (try :body (finally (core/await-finalization op))))
            finish (deref ready 2000 nil)]
        (assert finish)
        (finish :ack)
        (assert (= :body (core/value t 2000 :timeout)))))
    (finally (core/release-world! target) (core/release-world! root)))
  (assert (true? (core/await-complete root 2000 :timeout)))
  (assert (empty? @errors) @errors)
  (spit "formal/test/spindel/core/oracle/log-sample-z66-w.edn"
        (with-out-str (pp/pprint (verify/log root)))))

;; Queue parent success under its gate and fork before that ingress can run.
(let [errors (atom [])
      w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook (verify/checking-hook errors))})
      target (core/fork! w)
      ready (promise)
      op (core/cleanup-operation w target (fn [ok _] (deliver ready ok) nil))
      t (binding [core/*world* w]
          (task (try :body
                     (finally (try (core/await-finalization op)
                                   (catch Throwable e
                                     (when-not (:spindel/forked (ex-data e)) (throw e))))))))
      ack (deref ready 2000 nil)
      _ (assert ack)
      child (core/host-call! w (fn [] (ack :ready) (core/fork! w)))]
  (try
    (assert (= :body (core/value t 2000 :timeout)))
    (assert (= :body (core/value (core/in-world child t) 2000 :timeout)))
    (finally (core/release-world! child) (core/release-world! target) (core/release-world! w)))
  (assert (true? (core/await-complete w 2000 :timeout)))
  (assert (empty? @errors) @errors)
  (doseq [[world suffix] [[w "parent"] [child "child"]]]
    (spit (str "formal/test/spindel/core/oracle/log-sample-z66-" suffix ".edn")
          (with-out-str (pp/pprint (verify/log world))))))

(let [errors (atom [])
      w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook (verify/checking-hook errors))})
      d (core/deferred w)
      t (binding [core/*world* w]
          (task (try (try (core/await d) (finally (throw (ex-info "inner" {}))))
                     (finally (throw (ex-info "outer" {}))))))]
  (core/release-world! w)
  (assert (true? (core/await-complete w 2000 :timeout)))
  (assert (= ["inner" "outer"] (mapv (comp ex-message :error) (core/world-close-failures w))))
  (assert (empty? @errors) @errors)
  (spit "formal/test/spindel/core/oracle/log-sample-z66-close.edn" (with-out-str (pp/pprint (verify/log w))))
  (java.lang.ref.Reference/reachabilityFence t))

(let [w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      cause (ex-info "protected" {})
      failures [(ex-info "inner" {}) (ex-info "outer" {})]
      t (binding [core/*world* w]
          (task (try (try (throw cause) (finally (throw (first failures))))
                     (finally (throw (second failures))))))]
  (try
    (core/value t 2000 :timeout)
    (catch Exception e
      (assert (identical? cause (ex-cause e)))
      (assert (= failures (:spindel/cleanup-failures (ex-data e))))))
  (core/release-world! w)
  (assert (true? (core/await-complete w 2000 :timeout)))
  (spit "formal/test/spindel/core/oracle/log-sample-z66-chain.edn" (with-out-str (pp/pprint (verify/log w)))))

;; A native operation's controller witnesses a particular Z row in the child.
(let [w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      child (core/fork! w)
      declared (promise) observing (promise)
      resource (binding [core/*world* child]
                 (task (core/await-op
                        (fn [ok _]
                          (deliver declared
                                   [(core/cleanup-operation w (fn [done _] (deliver observing done) nil)) ok])))))
      [op finish] (deref declared 2000 nil)]
  (try
    (assert op)
    (let [observer (binding [core/*world* w] (task (try :body (finally (core/await-finalization op)))))
          notify (deref observing 2000 nil)]
      (assert notify)
      (finish :physical)
      (notify :closed)
      (assert (= :physical (core/value resource 2000 :timeout)))
      (assert (= :body (core/value observer 2000 :timeout))))
    (finally (core/release-world! child) (core/release-world! w)))
  (assert (true? (core/await-complete w 2000 :timeout)))
  (spit "formal/test/spindel/core/oracle/log-sample-z66-resource.edn" (with-out-str (pp/pprint (verify/log w))))
  (spit "formal/test/spindel/core/oracle/log-sample-z66-resource-child.edn"
      (with-out-str (pp/pprint (verify/log child)))))

;; Two distinct declarations on one terminal target; A is observed twice.
(let [w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      child (core/fork! w)
      declare-op #(core/cleanup-operation w child (fn [ok _] (core/on-complete child (fn [] (ok %)))))
      a (declare-op :first) b (declare-op :second)]
  (core/release-world! child)
  (assert (true? (core/await-complete child 2000 :timeout)))
  (doseq [op [a b a]]
    (let [t (binding [core/*world* w] (task (try :body (finally (core/await-finalization op)))))]
      (assert (= :body (core/value t 2000 :timeout)))))
  (core/release-world! w)
  (assert (true? (core/await-complete w 2000 :timeout)))
  (spit "formal/test/spindel/core/oracle/log-sample-z66-operations.edn" (with-out-str (pp/pprint (verify/log w)))))

;; Declaration after a transfer, first observation after a second transfer
;; and physical completion. Birth, declaration and admission have different cuts.
(let [root (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      w (core/fork! root) target (core/fork! root)]
  (assert (core/transfer! target w))
  (let [op (core/cleanup-operation w target (fn [ok _] (core/on-complete target #(ok :done))))]
    (assert (core/transfer! target root))
    (core/release-world! target)
    (assert (true? (core/await-complete target 2000 :timeout)))
    (let [t (binding [core/*world* w] (task (try :body (finally (core/await-finalization op)))))]
      (assert (= :body (core/value t 2000 :timeout)))))
  (core/release-world! root)
  (assert (true? (core/await-complete root 2000 :timeout)))
  (doseq [[suffix world] [["root" root] ["observer" w]]]
    (spit (str "formal/test/spindel/core/oracle/log-sample-z66-transfer-" suffix ".edn")
          (with-out-str (pp/pprint (verify/log world))))))

;; Instances have a savepoint birth rather than a :fork-host item.
(let [w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      pub (promise)]
  (core/install-handlers! w {:p #(deliver pub %)})
  (let [source (binding [core/*world* w] (task (core/savepoint :p 0)))
        p (deref pub 2000 nil)
        child (core/instantiate p)]
    (core/activate! child :born)
    (let [op (core/cleanup-operation w child (fn [ok _] (ok :done) nil))
          t (binding [core/*world* w] (task (try :body (finally (core/await-finalization op)))))]
      (assert (= :body (core/value t 2000 :timeout))))
    (core/dispose! p)
    (core/release-world! child)
    (core/release-world! w)
    (assert (true? (core/await-complete w 2000 :timeout)))
    (spit "formal/test/spindel/core/oracle/log-sample-z66-instance.edn"
          (with-out-str (pp/pprint (verify/log w))))))
