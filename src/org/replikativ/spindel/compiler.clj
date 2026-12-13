(ns org.replikativ.spindel.compiler
  "Compile-time extensions for registered effects.")

(defonce ^:private effect-preparers (atom {}))

(defn site-id
  "The source site shared by all lowerings of one occurrence."
  [ns-name form]
  (let [{:keys [line column] salt ::site-salt} (meta form)]
    (bit-and 0x3fffffff (hash (cond-> [(str ns-name) line column] salt (conj salt))))))

(defn register-effect-preparer!
  "Register a compile-time function for a qualified effect symbol. It receives
  the resolved :effect, :site, source :form and lexical :env for one occurrence.
  Return literal data for the handler's :prepared context entry, or nil to
  use the ordinary context. Load this alongside the effect registration before
  compiling bodies. Spindel still evaluates the arguments in source order and
  handles the resulting operation through the regular dispatcher."
  [sym prepare]
  (swap! effect-preparers assoc sym prepare)
  sym)

(defn ^:no-doc prepare-effect [site]
  (when-let [prepare (get @effect-preparers (:effect site))]
    (prepare site)))
