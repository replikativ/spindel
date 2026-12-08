;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-z66.clj
(ns samples-z66
  (:require [clojure.pprint :as pp]
            [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]))

(let [errors (atom [])
      root (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook (verify/checking-hook errors))})
      target (core/fork! root)
      ready (promise)
      op (impl/cleanup-operation root target (fn [ok _] (deliver ready ok) nil))]
  (try
    (core/with-world root
      (let [t (task (try :body (finally (core/await-finalization op))))
            finish (deref ready 2000 nil)]
        (assert finish)
        (finish :ack)
        (assert (= :body (core/value t 2000 :timeout)))))
    (finally (core/release-world! target) (core/release-world! root)))
  (assert (true? (core/await-complete root 2000 :timeout)))
  (assert (empty? @errors) @errors)
  (gs/expect-item! (verify/log root) :cleanup-complete "z66-w: the finalizer's cleanup wait is delivered")
  (spit "formal/test/spindel/oracle/log-sample-z66-w.edn"
        (verify/recording-edn (verify/log root))))

;; Queue parent success under its gate and fork before that ingress can run.
(let [errors (atom [])
      w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook (verify/checking-hook errors))})
      target (core/fork! w)
      ready (promise)
      op (impl/cleanup-operation w target (fn [ok _] (deliver ready ok) nil))
      t (core/with-world w
          (task (try :body
                     (finally (try (core/await-finalization op)
                                   (catch Throwable e
                                     (when-not (= ::core/forked (:type (ex-data e))) (throw e))))))))
      ack (deref ready 2000 nil)
      _ (assert ack)
      child (core/host-call! w (fn [] (ack :ready) (core/fork! w)))]
  (try
    (assert (= :body (core/value t 2000 :timeout)))
    (assert (= :body (core/value (core/in-world child t) 2000 :timeout)))
    (finally (core/release-world! child) (core/release-world! target) (core/release-world! w)))
  (assert (true? (core/await-complete w 2000 :timeout)))
  (assert (empty? @errors) @errors)
  (gs/expect-item! (verify/log w) :fork-host "z66-parent: the fork from the host item")
  (gs/expect-item! (verify/log child) :cleanup-complete "z66-child: the fork's copy receives the queued success")
  (doseq [[world suffix] [[w "parent"] [child "child"]]]
    (spit (str "formal/test/spindel/oracle/log-sample-z66-" suffix ".edn")
          (verify/recording-edn (verify/log world)))))

(let [errors (atom [])
      w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook (verify/checking-hook errors))})
      d (core/deferred w)
      t (core/with-world w
          (task (try (try (core/await d) (finally (throw (ex-info "inner" {}))))
                     (finally (throw (ex-info "outer" {}))))))]
  (core/release-world! w)
  (assert (true? (core/await-complete w 2000 :timeout)))
  (assert (= ["inner" "outer"] (mapv (comp ex-message :error) (core/world-close-failures w))))
  (assert (empty? @errors) @errors)
  (gs/expect! (= 2 (count (gs/entries (verify/log w) :finalizer-exit true))) "z66-close: both clauses run in the release")
  (spit "formal/test/spindel/oracle/log-sample-z66-close.edn" (verify/recording-edn (verify/log w)))
  (java.lang.ref.Reference/reachabilityFence t))

(let [w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      cause (ex-info "protected" {})
      failures [(ex-info "inner" {}) (ex-info "outer" {})]
      t (core/with-world w
          (task (try (try (throw cause) (finally (throw (first failures))))
                     (finally (throw (second failures))))))]
  (try
    (core/value t 2000 :timeout)
    (catch Exception e
      (assert (identical? cause (ex-cause e)))
      (assert (= failures (:failures (ex-data e))))))
  (core/release-world! w)
  (assert (true? (core/await-complete w 2000 :timeout)))
  (gs/expect! (= 2 (count (gs/entries (verify/log w) :finalizer-exit true))) "z66-chain: both failing clauses exit")
  (spit "formal/test/spindel/oracle/log-sample-z66-chain.edn" (verify/recording-edn (verify/log w))))

;; A native operation's controller witnesses a particular Z row in the child.
(let [w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      child (core/fork! w)
      declared (promise) observing (promise)
      resource (core/with-world child
                 (task (core/await-op
                        (fn [ok _]
                          (deliver declared
                                   [(impl/cleanup-operation w (fn [done _] (deliver observing done) nil)) ok])))))
      [op finish] (deref declared 2000 nil)]
  (try
    (assert op)
    (let [observer (core/with-world w (task (try :body (finally (core/await-finalization op)))))
          notify (deref observing 2000 nil)]
      (assert notify)
      (finish :physical)
      (notify :closed)
      (assert (= :physical (core/value resource 2000 :timeout)))
      (assert (= :body (core/value observer 2000 :timeout))))
    (finally (core/release-world! child) (core/release-world! w)))
  (assert (true? (core/await-complete w 2000 :timeout)))
  (gs/expect-item! (verify/log w) :cleanup-complete "z66-resource: the observer's wait is delivered")
  (spit "formal/test/spindel/oracle/log-sample-z66-resource.edn" (verify/recording-edn (verify/log w)))
  (spit "formal/test/spindel/oracle/log-sample-z66-resource-child.edn"
      (verify/recording-edn (verify/log child))))

;; Two distinct declarations on one terminal target; A is observed twice.
(let [w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      child (core/fork! w)
      declare-op #(impl/cleanup-operation w child (fn [ok _] (core/on-complete child (fn [] (ok %)))))
      a (declare-op :first) b (declare-op :second)]
  (core/release-world! child)
  (assert (true? (core/await-complete child 2000 :timeout)))
  (doseq [op [a b a]]
    (let [t (core/with-world w (task (try :body (finally (core/await-finalization op)))))]
      (assert (= :body (core/value t 2000 :timeout)))))
  (core/release-world! w)
  (assert (true? (core/await-complete w 2000 :timeout)))
  (gs/expect! (= 3 (count (gs/entries (verify/log w) :cleanup-complete true))) "z66-operations: three observations delivered")
  (spit "formal/test/spindel/oracle/log-sample-z66-operations.edn" (verify/recording-edn (verify/log w))))

;; Declaration after a transfer, first observation after a second transfer
;; and physical completion. Birth, declaration and admission have different cuts.
(let [root (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      w (core/fork! root) target (core/fork! root)]
  (assert (core/transfer! target w))
  (let [op (impl/cleanup-operation w target (fn [ok _] (core/on-complete target #(ok :done))))]
    (assert (core/transfer! target root))
    (core/release-world! target)
    (assert (true? (core/await-complete target 2000 :timeout)))
    (let [t (core/with-world w (task (try :body (finally (core/await-finalization op)))))]
      (assert (= :body (core/value t 2000 :timeout)))))
  (core/release-world! root)
  (assert (true? (core/await-complete root 2000 :timeout)))
  (gs/expect-item! (verify/log w) :cleanup-complete "z66-transfer: the observer's wait is delivered")
  (doseq [[suffix world] [["root" root] ["observer" w]]]
    (spit (str "formal/test/spindel/oracle/log-sample-z66-transfer-" suffix ".edn")
          (verify/recording-edn (verify/log world)))))

;; Instances have a savepoint birth rather than a :fork-host item.
(let [w (core/world {:verify? true :slice-ms 0 :hook (verify/projecting-hook)})
      pub (promise)]
  (core/install-handlers! w {:p #(deliver pub %)})
  (let [source (core/with-world w (task (core/savepoint :p 0)))
        p (deref pub 2000 nil)
        child (core/instantiate p)]
    (core/activate! child :born)
    (let [op (impl/cleanup-operation w child (fn [ok _] (ok :done) nil))
          t (core/with-world w (task (try :body (finally (core/await-finalization op)))))]
      (assert (= :body (core/value t 2000 :timeout))))
    (core/dispose! p)
    (core/release-world! child)
    (core/release-world! w)
    (assert (true? (core/await-complete w 2000 :timeout)))
    (gs/expect-item! (verify/log w) :cleanup-complete "z66-instance: the wait on the instance is delivered")
    (spit "formal/test/spindel/oracle/log-sample-z66-instance.edn"
          (verify/recording-edn (verify/log w)))))
