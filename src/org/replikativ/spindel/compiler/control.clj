(ns org.replikativ.spindel.compiler.control
  "Structural operations on ordered blocks. The caller supplies a checked
  source dialect, instruction vocabulary and any additional block laws.")

(defn- reject [reason context]
  (throw (ex-info "Unsupported or invalid ordered program"
                  {:reason reason :context context})))

(defn normalizer
  "Lower one or more resolved expressions in a shared SSA name supply.
  External references are resolved by the caller, never from source names."
  [external instruction]
  (let [counter (volatile! -1)
        fresh #(vswap! counter inc)]
    (letfn [(block [env expr]
              (let [steps (volatile! [])
                    emit (fn [op]
                           (let [id (fresh)]
                             (vswap! steps conj [:bind id op])
                             [:use id]))
                    v (lower env emit expr)]
                [:block @steps (if (= :again (first v)) v [:return v])]))
            (lower [env emit [op data args]]
              (let [operand (fn [x]
                              (let [a (lower env emit x)]
                                (when (= :again (first a)) (reject :non-tail-recur x))
                                a))]
                (case op
                  :literal [:lit data]
                  :ref (or (env data) (external data))
                  :do (if (seq args)
                        (do (doseq [x (butlast args)] (operand x))
                            (lower env emit (peek args)))
                        [:lit nil])
                  (:let :loop)
                  (let [bound (reduce (fn [e [id _ init]]
                                        (let [a (lower e emit init)]
                                          (when (= :again (first a)) (reject :non-tail-recur init))
                                          (assoc e id a))) env data)]
                    (if (= op :let)
                      (lower bound emit args)
                      ;; Initializers see preceding initializers. Body parameters
                      ;; are fresh definitions, reassigned simultaneously on recur.
                      (let [ids (mapv first data)
                            slots (mapv (fn [id] [(fresh) (bound id)]) ids)
                            locals (zipmap ids (map (fn [[n]] [:use n]) slots))]
                        (emit [:loop slots (block (merge env locals) args)]))))
                  :recur [:again (mapv operand args)]
                  :if (let [[t yes no] args]
                        (emit [:branch (operand t) (block env yes) (block env no)]))
                  :vector (emit [:vector (mapv operand args)])
                  (emit (instruction op data args operand)))))]
      block)))

(defn verify!
  "Check unique definitions, dominance, primitive vocabulary and loop exits.
  Each branch gets a copy of the incoming scope. Only the final, returned
  branch in a loop body may transfer control to its enclosing loop."
  [{:keys [params body] :as program} operands check-block]
  (let [seen (volatile! #{})]
    (letfn [(define [scope id]
              (when (@seen id) (reject :duplicate-definition id))
              (vswap! seen conj id)
              (conj scope id))
            (check [scope [op id]]
              (case op
                :use (when-not (scope id) (reject :unbound id))
                :arg (when (>= id (count params)) (reject :missing-parameter id))
                :lit nil))
            (verify [scope [_ steps [exit result]] arity root?]
              (when check-block (check-block steps root?))
              (let [scope
                    (reduce
                     (fn [scope [_ id [op x y z :as instr]]]
                       (case op
                         :vector (doseq [a x] (check scope a))
                         :branch (let [tail (and (= :return exit) (= [:use id] result)
                                                 (= id (second (peek steps))))]
                                   (check scope x)
                                   (doseq [arm [y z]] (verify scope arm (when tail arity) false)))
                         :loop (do (doseq [[_ init] x] (check scope init))
                                   (verify (reduce define scope (map first x)) y (count x) false))
                         (doseq [a (operands instr)] (check scope a)))
                       (define scope id))
                     scope steps)]
                (case exit
                  :return (check scope result)
                  :again (do (when-not (= arity (count result))
                               (reject :invalid-recur {:expected arity :actual (count result)}))
                             (doseq [a result] (check scope a))))))]
      (verify #{} body nil true)
      (assoc program :next-id (inc (reduce max -1 @seen))))))

(defn- spine
  "Flatten straight-line evaluation only. Branches and loops are indivisible.
  Resolved local IDs are unique across the definition, including shadowing."
  [binding [op data args :as expr]]
  (case op
    :let (concat (mapcat (fn [[id name init]] (spine [id name] init)) data)
                 (spine binding args))
    :do (if (seq args)
          (concat (mapcat #(spine nil %) (pop args)) (spine binding (peek args)))
          [[binding [:literal nil]]])
    [[binding expr]]))

(defn partition-program
  "Return ordered candidates and fences. No task invocation or macro expansion.
  Capture descriptors identify parameter slots or previously evaluated locals."
  [{:keys [params program]} normalizer finish boundary]
  (let [scope (volatile! (zipmap params (mapv #(vector :arg %) (range (count params)))))
        slots (volatile! {})
        captures (volatile! [])
        external (fn [id]
                   (let [slot (or (@scope id) (throw (ex-info "Unknown external" {:reason :unbound})))]
                     (or (@slots slot)
                         (let [arg [:arg (count @captures)]]
                           (vswap! slots assoc slot arg)
                           (vswap! captures conj slot)
                           arg))))
        lower (normalizer external)
        empty-run {:steps [] :env {} :captures []}]
    (loop [units (seq (spine nil program)) run empty-run result []]
      (if-let [[[id name :as binding] expr] (first units)]
        (let [block (try (lower (:env run) expr)
                         (catch clojure.lang.ExceptionInfo e
                           (if (:reason (ex-data e))
                             (select-keys (ex-data e) [:reason :context])
                             (throw e))))]
          (when binding (vswap! scope assoc id [:local id name]))
          (if (:reason block)
            (do
              (vreset! slots {})
              (vreset! captures [])
              (recur (next units) empty-run
                     (conj (finish result run)
                           (boundary binding expr block))))
            (let [[_ steps [_ value :as exit]] block]
              (recur (next units)
                     {:steps (into (:steps run) steps)
                      :captures @captures :exit exit
                      :env (cond-> (:env run) binding (assoc id value))}
                     result))))
        (finish result run)))))
