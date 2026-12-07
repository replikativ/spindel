(ns spindel.oracle.gen-support
  "Checks shared by the oracle sample generators (oracle/gen/*.clj). A generator records what the
  engine did, so a changed contract can turn its scenario into another one without an error (sample
  17's merge, refused once `merge!` required a seal, still recorded a log). Each generator states the
  event its scenario exists for with `expect!`, and fails instead of recording when it did not
  happen.")

(defn expect!
  "Throws unless `ok`: the scenario `what` did not happen. Returns `ok`."
  ([ok what] (expect! ok what nil))
  ([ok what data]
   (when-not ok
     (throw (ex-info (str "generator: scenario not recorded: " what) (merge {:what what} data))))
   ok))

(defn entries
  "The log entries whose item satisfies `pred` (a tag keyword or a predicate on the item); with
  `accepted?` true or false, only accepted or refused ones."
  ([log pred] (entries log pred nil))
  ([log pred accepted?]
   (let [p (if (keyword? pred) #(= pred (first %)) pred)]
     (filterv #(and (p (:item %)) (or (nil? accepted?) (= accepted? (boolean (:accepted %))))) log))))

(defn expect-item!
  "Expects an entry of `log` satisfying `pred` (see `entries`; `accepted?` defaults to true)."
  ([log pred what] (expect-item! log pred what true))
  ([log pred what accepted?]
   (expect! (seq (entries log pred accepted?)) what {:items (mapv (juxt :item :accepted) log)})))

(defn expect-no-item!
  "Expects no accepted entry of `log` satisfying `pred`."
  [log pred what]
  (expect! (empty? (entries log pred true)) what {:found (mapv :item (entries log pred true))}))

(defn expect-agrees!
  "Expects the checking hook's divergence accumulator `acc` to be empty: the model agreed at every
  commit of the run."
  [acc what]
  (expect! (empty? @acc) (str what ": the checking hook agreed") {:divergences @acc}))
