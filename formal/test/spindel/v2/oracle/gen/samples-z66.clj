(ns samples-z66
  (:require [clojure.pprint :as pp]
            [org.replikativ.spindel.v2.core :as v2 :refer [task]]
            [org.replikativ.spindel.v2.verify :as verify]))

(let [errors (atom [])
      root (v2/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook (verify/checking-hook errors))})
      target (v2/fork! root)
      ready (promise)
      op (v2/cleanup-operation root target (fn [ok _] (deliver ready ok) nil))]
  (try
    (binding [v2/*world* root]
      (let [t (task (try :body (finally (v2/await-finalization op))))
            finish (deref ready 2000 nil)]
        (assert finish)
        (finish :ack)
        (assert (= :body (v2/value t 2000 :timeout)))))
    (finally (v2/release-world! target) (v2/release-world! root)))
  (assert (true? (v2/await-complete root 2000 :timeout)))
  (assert (empty? @errors) @errors)
  (spit "formal/test/spindel/v2/oracle/log-sample-z66-w.edn"
        (with-out-str (pp/pprint (verify/log root)))))

;; Queue parent success under its gate and fork before that ingress can run.
(let [errors (atom [])
      w (v2/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook (verify/checking-hook errors))})
      target (v2/fork! w)
      ready (promise)
      op (v2/cleanup-operation w target (fn [ok _] (deliver ready ok) nil))
      t (binding [v2/*world* w]
          (task (try :body
                     (finally (try (v2/await-finalization op)
                                   (catch Throwable e
                                     (when-not (:spindel/forked (ex-data e)) (throw e))))))))
      ack (deref ready 2000 nil)
      _ (assert ack)
      child (v2/host-call! w (fn [] (ack :ready) (v2/fork! w)))]
  (try
    (assert (= :body (v2/value t 2000 :timeout)))
    (assert (= :body (v2/value (v2/in-world child t) 2000 :timeout)))
    (finally (v2/release-world! child) (v2/release-world! target) (v2/release-world! w)))
  (assert (true? (v2/await-complete w 2000 :timeout)))
  (assert (empty? @errors) @errors)
  (doseq [[world suffix] [[w "parent"] [child "child"]]]
    (spit (str "formal/test/spindel/v2/oracle/log-sample-z66-" suffix ".edn")
          (with-out-str (pp/pprint (verify/log world))))))

(let [errors (atom [])
      w (v2/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook (verify/checking-hook errors))})
      d (v2/deferred w)
      t (binding [v2/*world* w]
          (task (try (try (v2/await d) (finally (throw (ex-info "inner" {}))))
                     (finally (throw (ex-info "outer" {}))))))]
  (v2/release-world! w)
  (assert (true? (v2/await-complete w 2000 :timeout)))
  (assert (= ["inner" "outer"] (mapv (comp ex-message :error) (v2/world-close-failures w))))
  (assert (empty? @errors) @errors)
  (spit "formal/test/spindel/v2/oracle/log-sample-z66-close.edn" (with-out-str (pp/pprint (verify/log w))))
  (java.lang.ref.Reference/reachabilityFence t))

(let [w (v2/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      cause (ex-info "protected" {})
      failures [(ex-info "inner" {}) (ex-info "outer" {})]
      t (binding [v2/*world* w]
          (task (try (try (throw cause) (finally (throw (first failures))))
                     (finally (throw (second failures))))))]
  (try
    (v2/value t 2000 :timeout)
    (catch Exception e
      (assert (identical? cause (ex-cause e)))
      (assert (= failures (:spindel/cleanup-failures (ex-data e))))))
  (v2/release-world! w)
  (assert (true? (v2/await-complete w 2000 :timeout)))
  (spit "formal/test/spindel/v2/oracle/log-sample-z66-chain.edn" (with-out-str (pp/pprint (verify/log w)))))

;; A native operation's controller witnesses a particular Z row in the child.
(let [w (v2/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      child (v2/fork! w)
      declared (promise) observing (promise)
      resource (binding [v2/*world* child]
                 (task (v2/await-op
                        (fn [ok _]
                          (deliver declared
                                   [(v2/cleanup-operation w (fn [done _] (deliver observing done) nil)) ok])))))
      [op finish] (deref declared 2000 nil)]
  (try
    (assert op)
    (let [observer (binding [v2/*world* w] (task (try :body (finally (v2/await-finalization op)))))
          notify (deref observing 2000 nil)]
      (assert notify)
      (finish :physical)
      (notify :closed)
      (assert (= :physical (v2/value resource 2000 :timeout)))
      (assert (= :body (v2/value observer 2000 :timeout))))
    (finally (v2/release-world! child) (v2/release-world! w)))
  (assert (true? (v2/await-complete w 2000 :timeout)))
  (spit "formal/test/spindel/v2/oracle/log-sample-z66-resource.edn" (with-out-str (pp/pprint (verify/log w))))
  (spit "formal/test/spindel/v2/oracle/log-sample-z66-resource-child.edn"
      (with-out-str (pp/pprint (verify/log child)))))

;; Two distinct declarations on one terminal target; A is observed twice.
(let [w (v2/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      child (v2/fork! w)
      declare-op #(v2/cleanup-operation w child (fn [ok _] (v2/on-complete child (fn [] (ok %)))))
      a (declare-op :first) b (declare-op :second)]
  (v2/release-world! child)
  (assert (true? (v2/await-complete child 2000 :timeout)))
  (doseq [op [a b a]]
    (let [t (binding [v2/*world* w] (task (try :body (finally (v2/await-finalization op)))))]
      (assert (= :body (v2/value t 2000 :timeout)))))
  (v2/release-world! w)
  (assert (true? (v2/await-complete w 2000 :timeout)))
  (spit "formal/test/spindel/v2/oracle/log-sample-z66-operations.edn" (with-out-str (pp/pprint (verify/log w)))))

;; Declaration after a transfer, first observation after a second transfer
;; and physical completion. Birth, declaration and admission have different cuts.
(let [root (v2/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      w (v2/fork! root) target (v2/fork! root)]
  (assert (v2/transfer! target w))
  (let [op (v2/cleanup-operation w target (fn [ok _] (v2/on-complete target #(ok :done))))]
    (assert (v2/transfer! target root))
    (v2/release-world! target)
    (assert (true? (v2/await-complete target 2000 :timeout)))
    (let [t (binding [v2/*world* w] (task (try :body (finally (v2/await-finalization op)))))]
      (assert (= :body (v2/value t 2000 :timeout)))))
  (v2/release-world! root)
  (assert (true? (v2/await-complete root 2000 :timeout)))
  (doseq [[suffix world] [["root" root] ["observer" w]]]
    (spit (str "formal/test/spindel/v2/oracle/log-sample-z66-transfer-" suffix ".edn")
          (with-out-str (pp/pprint (verify/log world))))))

;; Instances have a savepoint birth rather than a :fork-host item.
(let [w (v2/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      pub (promise)]
  (v2/install-handlers! w {:p #(deliver pub %)})
  (let [source (binding [v2/*world* w] (task (v2/savepoint :p 0)))
        p (deref pub 2000 nil)
        child (v2/instantiate p)]
    (v2/activate! child :born)
    (let [op (v2/cleanup-operation w child (fn [ok _] (ok :done) nil))
          t (binding [v2/*world* w] (task (try :body (finally (v2/await-finalization op)))))]
      (assert (= :body (v2/value t 2000 :timeout))))
    (v2/dispose! p)
    (v2/release-world! child)
    (v2/release-world! w)
    (assert (true? (v2/await-complete w 2000 :timeout)))
    (spit "formal/test/spindel/v2/oracle/log-sample-z66-instance.edn"
          (with-out-str (pp/pprint (verify/log w))))))
