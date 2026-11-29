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
