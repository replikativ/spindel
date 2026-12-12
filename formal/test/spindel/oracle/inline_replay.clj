(ns spindel.oracle.inline-replay
  "Check both sides of an offered statement in a real savepoint instance."
  (:require [org.replikativ.spindel.compiler :as compiler]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.savepoint :as sp]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.trace :as trace]
            [spindel.oracle :as oracle]))

(core/defeffect score [[value] ctx]
  (sp/publish-op :score value (sp/address value ctx)))

(core/register-effect! `score (engine/registered-effect-handler `score)
                       (fn [[value] ctx] (trace/inline-op :score value (sp/address value ctx))))
(compiler/register-effect-preparer! `score (constantly {::compiler/statement-offer true}))

(defn- model []
  (core/task
   (sp/savepoint :start 0 {:id :start})
   (doseq [id [:first :second]] (score id))
   :done))

(defn- run-op [op]
  (let [p (promise)]
    (op #(deliver p [:ok %]) #(deliver p [:error %]))
    (let [[status result] (deref p 5000 [:timeout])]
      (case status
        :ok result
        :error (throw result)
        :timeout (throw (ex-info "Trace operation timed out" {}))))))

(defn- arms [log]
  (keep-indexed (fn [i {:keys [item accepted]}]
                  (when (and accepted (= :arm (first item)) (= :savepoint (nth item 2))) i))
                log))

(defn- trace-view [t]
  [(:trace/result t) (:trace/order t)
   (mapv #(dissoc (get (:trace/entries t) %) :savepoint) (:trace/order t))])

(defn- check-world [family replay k]
  (let [log (:log (family k))
        {:keys [checked markers divergences skipped resyncs]} (:res (replay k))]
    (when (or (seq divergences) (seq skipped) (not= 0 resyncs)
              (not= (count log) (+ checked markers)))
      {:world k :checked checked :markers markers :commits (count log)
       :skipped skipped :resyncs resyncs :divergence (first divergences)})))

(defn check
  "Compare application trace, publication boundaries and scheduler projection."
  []
  (let [root (core/world {:verify? true :hook (verify/projecting-hook)})
        session (sp/open! root)]
    (try
      (let [initial (run-op (trace/run session model trace/payload-policy))
            ;; An instance starts from the frozen basis. Compare sequence
            ;; numbers with a sibling replay from exactly the same anchor.
            ordinary (run-op (trace/replay initial :start trace/payload-policy))
            candidate (run-op (trace/replay initial :start trace/payload-policy
                                            {:inline (fn [_ _ value _]
                                                       (when (= :first value) {:value value}))}))
            reference (:trace/world ordinary)
            child (:trace/world candidate)
            root-log (core/host-call! root #(verify/log root))
            reference-log (core/host-call! reference #(verify/log reference))
            child-log (core/host-call! child #(verify/log child))
            family {:root {:kind :root :engine-id (core/world-id root) :log root-log}
                    :reference {:kind :instance :engine-id (core/world-id reference) :from :root
                                :at (first (arms root-log)) :log reference-log}
                    :child {:kind :instance :engine-id (core/world-id child) :from :root
                            :at (first (arms root-log)) :log child-log}}
            replay (oracle/replay-family family :strict? true :logged-only? true :fail-fast? true)]
        (if-let [issue
                 (cond
                   (or (not= :done (:trace/result candidate))
                       (not= [:start :first :second] (:trace/order candidate))
                       (not= (trace-view ordinary) (trace-view candidate)))
                   {:reason :trace :order (:trace/order candidate)}

                   ;; The root publishes all three sites. The instance resumes
                   ;; :start, scores :first in its slice and parks at :second.
                   (or (not= 3 (count (arms root-log)))
                       (not= 2 (count (arms reference-log)))
                       (not= 1 (count (arms child-log)))
                       (get-in candidate [:trace/entries :first :savepoint])
                       (nil? (get-in candidate [:trace/entries :second :savepoint])))
                   {:reason :publication :root (arms root-log) :reference (arms reference-log) :child (arms child-log)}

                   :else (some #(check-world family replay %) [:root :reference :child]))]
          {:case :inline-replay :status :divergence :failure issue}
          {:case :inline-replay :status :pass
           :commits (+ (count root-log) (count reference-log) (count child-log))}))
      (finally
        (run-op (sp/close-op session))
        (core/release-world! root)
        (core/await-complete root 5000 ::timeout)))))
