(ns ^:no-doc org.replikativ.spindel.impl.cps
  "Internal, macro time: the public-name table of the facade (see Public
   names below), the effect table, the scope walk under `effectful?` and the
   DOM element macros (phase-d design §2.5), and the free-variable analysis
   of bodies (see Free variables below). Not a public API.

   A macro can declare how the walk treats its calls, in its var metadata
   under `::scope`:

   - `::transparent`: the walk does not expand the macro and walks its
     operands as expressions of the caller's scope;
   - `::opaque`: the walk does not enter the call at all.

   Both are trusted assertions, not checked: a `::transparent` macro's
   expansion must introduce no effect and must evaluate each operand in the
   caller's execution scope (not in a closure, a nested body or a later
   turn); an `::opaque` macro's operands must all be bodies of their own,
   with nothing evaluated in the caller. A macro that breaks its declaration
   misleads the walk: an effect it hides makes an effectful form look
   effect-free."
  (:require [clojure.set :as set]
            #?@(:jolt [[jolt.analyzer :as jolt-ana] [jolt.host :as jolt-host]]
                :clj [[clojure.tools.analyzer.ast :as ana.ast]
                      [clojure.tools.analyzer.jvm :as ana.jvm]])
            [is.simm.partial-cps.ioc :as ioc]))

(defn ^:no-doc local?
  "Whether `sym` is a local in macro environment `env` (CLJ or CLJS)."
  [env sym]
  (if (:js-globals env) (contains? (:locals env) sym) (contains? env sym)))

;; =============================================================================
;; Public names
;;
;; The facade `org.replikativ.spindel.core` (`sp`) defines no logic: each of
;; its names is a var or a forwarding macro of the same name in an
;; implementation namespace. Clojure resolves `sp/await` to the facade's own
;; var, never to the engine's, so every check that keys on a resolved name
;; maps it through `canonical` first, and the breakpoint table carries both
;; spellings for partial-cps, which looks names up itself.

(def ^:no-doc exports
  "Every name of the facade, by the implementation namespace defining it."
  '[[org.replikativ.spindel.impl.engine
     [;; worlds
      world world? world-id with-world current-world set-default-world! processing-world in-run?
      fork! merge! seal! unseal! sealed? diff descendant? in-world
      world-ref ref? resolve-ref transfer! release-world! close-world!
      observe-close! world-close-failures idle? complete? released? on-complete
      await-complete host-call! send-world! without-inline-turns
      world-state swap-world! reset-world! get-in-world assoc-in-world! update-in-world!
      ;; sources and handles
      signal write! rerun! swap-deltas! swap-changed! mailbox post! semaphore
      release-permit! permits deferred deliver! atom stream append! offer! submit! on-receipt close! position subscribe unsubscribe!
      ready? position-id handle? value value-async observe! pin! unpin!
      release! cancel-task! fork-local? owned-task? detach! on-joined await-joined
      ;; errors
      cancelled?
      ;; bodies, regions and effects
      spin task task-with aseq with-scope with-path with-key convey defeffect
      await await-all await-any track take! put! select! acquire! sleep offload external
      await-op await-finalization fork savepoint on-cancel! can-register-cancel-hook?
      register-effect!
      ;; savepoint publications
      install-handlers! resume! abandon! instantiate consume! dispose! activate!]]
    [org.replikativ.spindel.seq
     [from-coll blocking-seq for map filter keep mapcat take drop take-while partition-all dedupe
      reductions concat merge latest take-latest reduce into sequence transduce comp cat
      remove drop-while take-nth interpose map-indexed keep-indexed distinct partition-by replace
      partition take-last drop-last interleave cycle first last count some every? group-by]]
    [org.replikativ.spindel.combinators
     [parallel race timer timeout never demand! blocking accumulate attempt absolve swap-await!]]
    [org.replikativ.spindel.pubsub
     [pub sub]]])

(def ^:no-doc facade-ns 'org.replikativ.spindel.core)

(def ^:no-doc public-names
  "Facade name -> implementation name, for every export."
  (into {} (for [[impl names] exports n names]
             [(symbol (name facade-ns) (name n)) (symbol (name impl) (name n))])))

(defn ^:no-doc canonical
  "The implementation name of `sym` when it names a facade export, else `sym`."
  [sym]
  (get public-names sym sym))

(defn ^:no-doc head-name
  "The qualified name `h` resolves to in `env`, or nil (locals, special
   forms, unresolvable symbols); a facade name as its implementation name."
  [env h]
  (when (and (symbol? h) (not (local? env h)))
    (canonical (try (ioc/var-name env h) (catch Exception _ nil)))))

(defn- engine [n] (symbol "org.replikativ.spindel.impl.engine" (name n)))

(def ^:private engine-breakpoints
  (into {} (map (fn [[effect handler]] [(engine effect) (engine handler)]))
        '{track bp-track await bp-await await-all bp-await-all await-any bp-await-any
          take! bp-consume put! bp-put select! bp-select acquire! bp-consume offload bp-offload external bp-external
          await-finalization bp-await-finalization finalizer-clause bp-finalizer
          await-op bp-await-op fork bp-fork savepoint bp-savepoint sleep bp-sleep}))

(def ^:no-doc breakpoints
  "The built-in effects of bodies, effect name -> handler name (resolved at
   expansion), under every spelling."
  (into engine-breakpoints
        (keep (fn [[pub impl]] (when-let [h (engine-breakpoints impl)] [pub h])))
        public-names))

(defonce ^:no-doc ^{:doc "Effects registered with `register-effect!`/`defeffect`: name -> handler name."}
  extra-breakpoints (atom {}))

(defn ^:no-doc effects
  "Built-in and registered effects, as partial-cps breakpoints."
  []
  (merge breakpoints @extra-breakpoints))

(def ^:no-doc opaque-scopes
  "Body macros partial-cps's closure scan does not enter, under every spelling."
  (into #{} (mapcat (fn [n] [(engine n) (symbol (name facade-ns) (name n))])) '[spin task]))

(defn ^:no-doc forward
  "`form` with its head replaced by `target`, keeping its metadata (the
   source position, so the site id): a forwarding macro's expansion, which
   the compiler expands again in the caller's environment and namespace."
  [form target]
  (with-meta (cons target (rest form)) (meta form)))

(def ^:private exported-meta [:doc :arglists :added ::scope :partial-cps/scope :superficie/role])

(defn- quoted-meta [m]
  (cond-> (select-keys m exported-meta)
    (:arglists m) (assoc :arglists (list 'quote (:arglists m)))))

(def ^:private cljs-fn-info
  [:fn-var :variadic? :max-fixed-arity :method-params :arglists-meta :top-fn :ret-tag :tag])

(defn- cljs-def-info
  "The CLJS analyzer's information on the var `sym`, while compiling CLJS."
  [sym]
  (when-let [cenv @(requiring-resolve 'cljs.env/*compiler*)]
    (get-in @cenv [:cljs.analyzer/namespaces (symbol (namespace sym)) :defs (symbol (name sym))])))

(defmacro ^:no-doc fn-info!
  "Merges the CLJS analyzer's fn information on each `[name target]` var into
   the facade's analyzed def `name`, so a facade call is a direct arity call,
   as a call of the implementation's var is. It runs after the defs: on a
   def's own symbol the analyzer records it before analyzing the init, then
   finds a fn var whose init is no fn and warns that it is no longer one."
  [pairs]
  (let [cenv @(requiring-resolve 'cljs.env/*compiler*)
        ns (-> &env :ns :name)]
    (doseq [[n target] pairs]
      (swap! cenv update-in [:cljs.analyzer/namespaces ns :defs n]
             merge (select-keys (cljs-def-info target) cljs-fn-info)))
    nil))

(defmacro ^:no-doc export-api
  "The facade's definitions: per export a `def` of the implementation's var
   value (its doc and arglists copied, never `:inline`), or on the JVM side a
   forwarding macro. On ClojureScript only the vars the implementation
   defines there, followed by their fn information (`fn-info!`)."
  []
  (let [cljs? (some? (:ns &env))
        defs (for [[impl names] exports n names
                   :let [target (symbol (name impl) (name n))
                         m (some-> (find-var target) meta)
                         info (when cljs? (cljs-def-info target))]
                   :when (if cljs? (and info (not (:macro m))) m)]
               [n target m info])]
    `(do ~@(for [[n target m info] defs]
             (if (:macro m)
               ;; defmacro's own arglists would win over the name's: an attr-map
               `(defmacro ~n ~(quoted-meta m) [~'& args#] (forward ~'&form '~target))
               `(def ~(with-meta n (quoted-meta (or m info))) ~target)))
         ~@(when cljs? [`(fn-info! ~(vec (for [[n target] defs] [n target])))]))))

(defn ^:no-doc macro-meta
  "The var metadata of the macro `h` names in `env`, or nil."
  [env h]
  (when (and (symbol? h) (not (local? env h)))
    (if (:js-globals env)
      (let [m (ioc/resolve-macro-var-cljs env h)] (when (:macro m) m))
      (let [v (try (resolve env h) (catch Exception _ nil))]
        (when (and (var? v) (:macro (meta v))) (meta v))))))

(defn ^:no-doc special?
  "Whether `h` is a special form of the target platform."
  [env h]
  (or (special-symbol? h)
      (and (:js-globals env) (contains? @(requiring-resolve 'cljs.analyzer/specials) h))))

(def ^:private caller-paths
  "Index path to the single caller-evaluated operand; [] means body only."
  {'org.replikativ.spindel.impl.engine/spin []
   'org.replikativ.spindel.impl.engine/task []
   'org.replikativ.spindel.impl.engine/body* []
   'org.replikativ.spindel.impl.engine/task-with [1]
   'org.replikativ.spindel.impl.engine/aseq [1 1]})

(defn- caller-path [sym] (caller-paths (canonical sym)))

(defn- walk-operand [form [i & path] walk]
  (let [updated (assoc (vec form) i (if path (walk-operand (nth form i) path walk) (walk (nth form i))))]
    (with-meta (if (vector? form) updated (apply list updated)) (meta form))))

(defn ^:no-doc body-of
  "The body forms of `form` when it is a body form (`spin`, `task`,
   `task-with`, `body*`, `aseq`) in `env`, else nil."
  [env form]
  (when (seq? form)
    (when-let [path (caller-path (head-name env (first form)))]
      (if (seq path) (rest (rest form)) (rest form)))))

(defn ^:no-doc some-call
  "The first truthy `(f env call)` over the calls of `form` that execute in
   its own scope, `env` the macro environment there; `::skip` from `f`
   skips that call's subforms. The walk tracks `let`/`loop`/`letfn`/`catch`
   locals; it does not enter `quote`, `var`, `fn`/`fn*`, `reify`,
   `deftype`, the functions of a `letfn`, the bodies of the body forms
   (it walks their caller-evaluated operands: `aseq`'s initial state,
   `task-with`'s options) nor a macro declared `::opaque`; it expands
   other macros with `env`, except one declared `::transparent`, whose
   operands it walks."
  [env form f]
  (letfn [(scan-all [env xs] (some #(scan env %) xs))
          (scan-bindings [env bvec body]
            (loop [env env ps (seq (partition 2 bvec))]
              (if-let [[[b init] & more] ps]
                (or (scan env init) (recur (ioc/bind-locals env (ioc/binding-symbols b)) more))
                (scan-all env body))))
          (scan-special [env [h & args]]
            (case h
              (quote var fn* reify* deftype* defrecord*) nil
              (let* loop*) (scan-bindings env (first args) (rest args))
              letfn* (scan-all (ioc/bind-locals env (take-nth 2 (first args))) (rest args))
              catch (let [[_ local & body] args] (scan-all (ioc/bind-locals env [local]) body))
              case* (if (:js-globals env)
                      (let [[t _ vs default] args] (or (scan env t) (scan-all env vs) (scan env default)))
                      (let [[t _ _ default table] args]
                        (or (scan env t) (scan env default) (scan-all env (map #(second (val %)) table)))))
              . (let [[target & members] args]
                  (or (scan env target)
                      (some #(cond (seq? %) (scan-all env (rest %)) (symbol? %) nil :else (scan env %)) members)))
              (scan-all env args)))
          (scan [env x]
            (cond
              (seq? x)
              (when (seq x)
                (let [h (first x)
                      r (f env x)]
                  (cond
                    (= ::skip r) nil
                    r r
                    (not (symbol? h)) (scan-all env x)
                    (local? env h) (scan-all env (rest x))
                    (special? env h) (scan-special env x)
                    :else
                    (if-let [path (caller-path (head-name env h))]
                      (when (seq path) (scan env (reduce nth x path)))
                      (case (::scope (macro-meta env h))
                        ::opaque nil
                        ::transparent (scan-all env (rest x))
                        (if-let [[expanded] (ioc/expand-macro x env)]
                          (scan env expanded)
                          (scan-all env (rest x))))))))
              (map? x) (some (fn [[k v]] (or (scan env k) (scan env v))) x)
              (coll? x) (scan-all env x)
              :else nil))]
    (scan env form)))

(defn ^:no-doc effectful?
  "Macro time (A3): whether `form` performs an effect in its own scope:
   calls a body breakpoint or a registered effect (`defeffect`), looked up
   through `env`, locals first. Nested bodies, closures and quoted forms are
   not its scope (see `some-call`)."
  [env form]
  (let [effects (effects)]
    (boolean (some-call env form (fn [env x] (contains? effects (head-name env (first x))))))))

(defn ^:no-doc guard-catch [clause guard]
  (if (and (seq? clause) (= 'catch (first clause)))
    (let [[head cls binding & body] clause]
      (with-meta (list* head cls binding (list guard) body) (meta clause)))
    clause))

(defn- protected-body [body clauses]
  (if (next clauses)
    (list* 'try (concat body (butlast clauses)))
    (cons 'do body)))

(defn ^:no-doc lexical-finally
  "Keep the clause as compiler input until its outer continuations are known.
   The protected body and the finalizer each capture their own outcome."
  [form body clauses catch-type enter intrinsic]
  (let [protected (protected-body body clauses)
        capture (fn [expr]
                  `(~'try [~expr false]
                          (~'catch ~catch-type error# [error# true])))
        cleanup (cons 'do (concat (rest (last clauses)) [nil]))]
    (with-meta
      `(do (~enter)
           (~intrinsic ~(capture protected) (~'quote ~(capture cleanup))))
      (meta form))))

(defn ^:no-doc finalizer-breakpoint [invert begin finish ctx k ek]
  (let [clause (second (nth (:form ctx) 2))
        ok (gensym "clause_result")
        err (gensym "clause_error")]
    (fn [[protected _]]
      `(do (~begin ~protected ~k ~ek)
           (let [~ok (fn [outcome#] (~finish outcome#))
                 ~err (fn [error#] (~finish [error# true]))]
             ~(invert (assoc ctx :r ok :e err) clause))))))

(defn ^:no-doc synchronous-region
  "Resource acquisition must succeed before an exit handler is installed."
  [acquire release body enter exit leave]
  (let [saved (gensym "saved")]
    `(let [~saved ~acquire]
       (~enter)
       (~'try ~@body
              (~'finally (~exit) (~'try (~release ~saved) (~'finally (~leave))))))))

(def ^:private region-operations
  (into #{} (map engine) '[spin task task-with aseq signal mailbox deferred semaphore with-scope with-path]))

(defn ^:no-doc region-operation?
  "Calls that create a computation, source or engine-owned region, under
   any spelling. Suspensions and registered effects are resolved by each
   compiler's breakpoint table."
  [sym]
  (contains? region-operations (canonical sym)))

(defn ^:no-doc register-regions
  "Expand in the caller's execution scope, then lower lexical try forms.
   Each nested spin/closure owns its body. An inline synchronous try inside
   cleanup has ordinary language semantics when it contains no engine call."
  [env form {:keys [opaque? resolve-head expand region-call? binding-form check-domain guard catch-type enter intrinsic rewrite-head]}]
  (letfn [(walk-body [env forms obligations]
            (mapv #(walk env % obligations) forms))
          (walk [env x obligations]
            (let [rf #(walk env % obligations)]
              (cond
                (seq? x)
                (let [[h & args] x
                      resolved (resolve-head env h)
                      path (caller-path resolved)
                      binding-rewrite (when binding-form (binding-form env h))]
                  (when (and obligations (region-call? env h))
                    (vreset! obligations true))
                  (cond
                    path (if (seq path) (walk-operand x path rf) x)
                    (opaque? env h) x
                    binding-rewrite
                    (let [effects (when obligations (volatile! false))
                          walk-part #(walk env % effects)
                          [_ pairs & body] x
                          pairs (with-meta (vec (mapcat (fn [[v e]] [v (walk-part e)]) (partition 2 pairs))) (meta pairs))
                          parts (with-meta (list* h pairs (mapv walk-part body)) (meta x))]
                      (cond
                        (nil? effects) (binding-rewrite parts)
                        @effects (do (vreset! obligations true)
                                     (with-meta (list* h pairs (list check-domain) (drop 2 parts)) (meta x)))
                        :else parts))
                    (= h 'do) (with-meta (cons h (walk-body env args obligations)) (meta x))
                    (= h 'try)
                    (let [[body clauses] (split-with #(not (and (seq? %) (#{'catch 'finally} (first %)))) args)
                          fin? (= 'finally (first (last clauses)))
                          contained (when (and fin? obligations) (volatile! false))
                          body-walk #(walk env % (or contained obligations))
                          clause-effects (or contained (volatile! false))
                          cs (mapv (fn [clause]
                                     (if (= 'finally (first clause))
                                       (cons 'finally (walk-body env (rest clause) clause-effects))
                                       (guard-catch (body-walk clause) guard))) clauses)
                          bs (walk-body env body (or contained obligations))
                          expr (with-meta (list* 'try (concat bs cs)) (meta x))]
                      (when (and obligations contained @contained) (vreset! obligations true))
                      (cond
                        ;; This try is lexically inside a finalizer. Refuse the
                        ;; engine boundary inside the language protection: a
                        ;; macro may already have acquired a resource before
                        ;; entering its try. No engine region was installed.
                        (and fin? contained @contained)
                        (with-meta (list 'try (list check-domain) (protected-body bs cs) (last cs)) (meta x))
                        (and fin? (nil? obligations)) (lexical-finally x bs cs catch-type enter intrinsic)
                        :else expr))
                    (#{'let* 'loop*} h)
                    (loop [scope env ps (seq (partition 2 (first args))) bindings []]
                      (if-let [[[b init] & more] ps]
                        (recur (ioc/bind-locals scope [b]) more (conj bindings b (walk scope init obligations)))
                        (with-meta (list* h bindings (walk-body scope (rest args) obligations)) (meta x))))
                    (= 'letfn* h)
                    (let [[bindings & body] args scope (ioc/bind-locals env (take-nth 2 bindings))]
                      (with-meta (list* h bindings (walk-body scope body obligations)) (meta x)))
                    (= '. h)
                    (let [[target member & operands] args]
                      (with-meta (list* h (rf target)
                                        (if (seq? member) (cons (first member) (mapv rf (rest member))) member)
                                        (mapv rf operands)) (meta x)))
                    (= 'case* h)
                    (with-meta
                      (if (:js-globals env)
                        (let [[test keys values default] args]
                          (list h (rf test) keys (mapv rf values) (rf default)))
                        (let [[test shift mask default table & opts] args]
                          (list* h (rf test) shift mask (rf default)
                                 (into (empty table) (map (fn [[k [v expr]]] [k [v (rf expr)]]) table)) opts)))
                      (meta x))
                    (= 'catch h)
                    (let [[cls local & body] args scope (ioc/bind-locals env [local])]
                      (list* h cls local (walk-body scope body obligations)))
                    :else
                    (if-let [[expanded] (expand env x)]
                      (rf expanded)
                      (if-let [rewritten (when (and rewrite-head (nil? obligations)) (rewrite-head resolved))]
                        (with-meta (cons rewritten (mapv rf args)) (meta x))
                        (with-meta (apply list (map rf x)) (meta x))))))
                (record? x) x
                (vector? x) (with-meta (mapv rf x) (meta x))
                (map? x) (with-meta (into (empty x) (map (fn [[k v]] [(rf k) (rf v)]) x)) (meta x))
                (set? x) (with-meta (into #{} (map rf x)) (meta x))
                :else x)))]
    (walk env form nil)))

;; =============================================================================
;; Free variables
;;
;; Free-variable analysis for spin bodies — compile-time only.
;;
;; `free-variables` returns the set of enclosing lexical locals a body
;; actually references: the variables a spin's closure captures. The
;; `spin` macro records this set so the engine can detect, on
;; re-registration, whether a spin's captured environment changed.
;;
;; This is a real analysis, not the empty-env unresolvable-symbol hack
;; (`distributed-scope`'s `free-variables`). That hack analyses with an
;; *empty* environment and collects symbols the analyzer cannot resolve,
;; which
;;
;;   - silently MISSES a local whose name shadows a var — `name`,
;;     `count`, `type`, `val`, … resolve to clojure.core and are
;;     dropped; a spin capturing one would go stale, and
;;   - THROWS when a captured local is in function position — the
;;     unresolved symbol is replaced by `nil` and `(nil x)` fails the
;;     analyzer's validation pass.
;;
;; Here the enclosing locals (the keys of `&env`) are registered WITH
;; the analyzer. tools.analyzer.jvm (CLJ) then resolves them as locals —
;; shadowing a var correctly, never throwing in call position — and
;; performs the macroexpansion and lexical scope resolution, so a
;; body-internal binding form that shadows an enclosing local is handled.
;; CLJ body-internal locals are uniquified by the analyzer, so
;; intersecting the referenced `:local` names with the enclosing set is
;; exact.
;;
;; Runs at macro-expansion time only. `cljs.analyzer` is required lazily
;; (it is heavy and only needed when expanding for a CLJS target), the
;; same pattern partial-cps's ioc.clj uses.

;; =============================================================================
;; CLJ — tools.analyzer.jvm
;; =============================================================================

#?(:jolt
   (defn- jolt-free-variables [enclosing body]
     ;; Analyze the body as a closure over the actual enclosing locals.
     (let [ctx (jolt-host/ctx-for-ns (str (ns-name *ns*)))
           ast (jolt-ana/analyze ctx (list 'fn* [] body)
                                 {:locals (into #{} (map name) enclosing)})]
       (into #{} (comp (map symbol) (filter enclosing)) (:free-names ast))))
   :clj
   (defn- clj-free-variables
     "Analyse `body` with `enclosing` locals registered as `:binding` nodes;
      return the subset of `enclosing` referenced as `:op :local` in the AST.
      Body-internal locals are uniquified by the analyzer and so fall
      outside `enclosing` — the intersection is exact."
     [enclosing body]
     (let [base   (ana.jvm/empty-env)
           locals (into {}
                        (map (fn [s]
                               [s {:op :binding :name s :form s
                                   :local :let :env base :children []}]))
                        enclosing)
           ast    (ana.jvm/analyze body (assoc base :locals locals))]
       (into #{}
             (comp (filter #(= :local (:op %)))
                   (map :name)
                   (filter enclosing))
             (ana.ast/nodes ast)))))

;; =============================================================================
;; CLJS — cljs.analyzer (lazily resolved)
;; =============================================================================

(defn- cljs-local-names
  "Names referenced by `:op :local` nodes anywhere in a cljs.analyzer AST."
  [node]
  (if-not (map? node)
    #{}
    (reduce (fn [acc k]
              (let [c (get node k)]
                (set/union acc
                           (if (sequential? c)
                             (reduce #(set/union %1 (cljs-local-names %2)) #{} c)
                             (cljs-local-names c)))))
            (if (= :local (:op node)) #{(:name node)} #{})
            (:children node))))

(defn- cljs-free-variables
  "The CLJS analyzer `&env` already carries `:locals` for the enclosing
   scope. Analyse `body` and return the subset of those locals referenced
   as `:op :local`. A body-internal local that shadows an enclosing name
   can over-include it — harmless (a needless equality check)."
  [env body]
  (let [analyze       (requiring-resolve 'cljs.analyzer/analyze)
        warn-handlers (requiring-resolve 'cljs.analyzer/*cljs-warning-handlers*)
        enclosing     (set (keys (:locals env)))
        ast           (with-bindings {warn-handlers []}
                        (analyze env body))]
    (set/intersection (cljs-local-names ast) enclosing)))

;; =============================================================================
;; Free-variable entry points
;; =============================================================================

(defn ^:no-doc enclosing-locals
  "The full set of enclosing lexical locals visible at the macro site."
  [env]
  (if (:js-globals env)
    (set (keys (:locals env)))
    (set (keys env))))

(defn ^:no-doc free-variables
  "Set of enclosing lexical locals referenced by `body`.

   `env`  — the macro `&env` (CLJ: sym→LocalBinding; CLJS: analyzer env
            carrying `:locals`).
   `body` — body forms wrapped in one form, e.g. `(do …)`.

   Result ⊆ the enclosing locals. May throw if the analyzer cannot
   handle `body`; callers wanting resilience use `free-variables-or-all`."
  [env body]
  (if (:js-globals env)
    (cljs-free-variables env body)
    (#?(:jolt jolt-free-variables :clj clj-free-variables) (set (keys env)) body)))

(defn ^:no-doc free-variables-or-all
  "Like `free-variables` but never throws: on any analyzer failure, fall
   back to ALL enclosing locals — a correct, less-precise
   over-approximation (an unchanged spin may re-run, but it is never
   wrongly skipped)."
  [env body]
  (try
    (free-variables env body)
    (catch Throwable _ (enclosing-locals env))))
