(ns spindel.oracle.i15
  "Projection check for instrumented programs. Call violations at each commit,
  passing the previous projection of the same world (fork parent at the cut).
  The body records witnesses before T12 applies result equality.")

(defn- live? [{:keys [idle done-epoch epoch pending]}]
  (and (not idle) (= epoch done-epoch) (zero? pending)))

(defn- version [p d]
  (or (get-in p [:sources d :version]) (get-in p [:comps d :version])
      (when-let [k (get-in p [:tasks d])] (if (:result k) 1 0))))

(defn- debtor-value [p d]
  (or (get-in p [:sources d :state]) (second (get-in p [:comps d :result]))
      (second (get-in p [:tasks d :result]))))

(defn- cache? [{:keys [idle result validity]}]
  (and idle result (not= validity :invalid)))

(defn- validated? [p id path]
  (let [c (get-in p [:comps id])]
    (and (not (contains? path id))
         (cache? c)
         (= (:done-epoch c) (:epoch c))
         (every? (fn [[d v]]
                   (let [child (get-in p [:comps d])]
                     (and (= v (version p d))
                          (or (nil? child)
                              (and (not (#{:active :parked} (get-in p [:runs (:run child) :act])))
                                   (or (live? child) (validated? p d (conj path id))))))))
                 (:validity c)))))

(defn violations
  "Returns diagnostic maps. witnesses maps computation id to the evidence
  from its producing run. Missing evidence for a live/cache row fails."
  [prev p witnesses]
  (vec
   (for [[id c] (:comps p)
         :when (or (live? c) (cache? c))
         :let [w (get witnesses id)
               es (filter #(and (= :dep (:kind %)) (= id (:creditor %)) (some? (:seen %))) (vals (:edges p)))
               pairs (if (:idle c) (:validity c) (map (juxt :debtor :seen) es))
               mutable (remove :immutable (:reads w))
               observed (map (juxt :debtor :version) mutable)
               old (get-in prev [:comps id])]
         issue (concat
                (when-not (and w (sequential? (:reads w))) [{:reason :missing-witness}])
                (when-not (= (:epoch c) (:done-epoch c) (:epoch w))
                  [{:reason :epoch :current (:epoch c) :done (:done-epoch c) :body (:epoch w)}])
                ;; the witness's result is the cache an :equal outcome kept (`:result-equal?`), else the
                ;; produced value: either way the projected result
                (when-not (= [id (:result c)] [(:creditor w) (:result w)])
                  [{:reason :result}])
                (when-not (= (frequencies pairs) (frequencies observed))
                  [{:reason :reads :saved (vec pairs) :body (vec observed)}])
                (for [{:keys [debtor version value epoch] :as read} (:reads w)
                      :when (not (and (nat-int? debtor) (nat-int? version) (nat-int? value)
                                      (pos-int? epoch) (<= epoch (:epoch w))
                                      (boolean? (get read :immutable false))
                                      (#{:ok :err} (get read :tag :ok))))]
                  {:reason :read-witness :read read})
                (for [{:keys [debtor value tag] read-version :version} mutable
                      :when (and (or (live? c) (= read-version (version p debtor)))
                                 (or (not= value (debtor-value p debtor))
                                     (not= (or tag :ok)
                                           (or (first (get-in p [:comps debtor :result]))
                                               (first (get-in p [:tasks debtor :result])) :ok))))]
                  {:reason :read-value :debtor debtor :body value :current (debtor-value p debtor)})
                (when (live? c)
                  (for [{:keys [debtor seen]} es :when (not= seen (version p debtor))]
                    {:reason :current-version :debtor debtor :seen seen :current (version p debtor)}))
                (when (and (:idle old) (live? c)
                           (not (validated? prev id #{})))
                  [{:reason :reactivation}]))]
     (assoc issue :comp id))))

(defn check-log [log initial-projection]
  (loop [prev initial-projection, i 0, entries (seq log), findings []]
    (if-let [{:keys [proj witnesses accepted] :as entry} (first entries)]
      (if accepted
        (recur proj (inc i) (next entries)
               (into findings (map #(assoc % :commit i :item (:item entry))
                                   (if (and (:comps proj) (map? witnesses))
                                     (violations prev proj witnesses)
                                     [{:reason :missing-instrumentation}]))))
        (recur prev (inc i) (next entries) findings))
      findings)))
