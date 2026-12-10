(ns org.replikativ.spindel.compiler
  "Compile-time extensions for registered effects.")

(defonce ^:private effect-preparers (atom {}))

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
