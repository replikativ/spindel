(ns org.replikativ.spindel.compiler.frontend
  "JVM inspection of task source. Operations are [op data operands]. Local
  references use definition-local integers, parameters retain their symbols.
  A structured description is not permission to execute or reorder a call."
  (:require [org.replikativ.spindel.impl.cps :as cps]))

(def ^:private trusted-macros
  '#{clojure.core/let clojure.core/loop clojure.core/when
     clojure.core/when-not clojure.core/if-not})

(defn- target [ns env f]
  (when (and (symbol? f) (not (contains? env f)))
    (let [v (try (ns-resolve ns f) (catch Exception _ nil))]
      (when (var? v) v))))

(defn- qualified [^clojure.lang.Var v]
  (when v (symbol (str (.-ns v)) (str (.-sym v)))))

(defn resolve-form
  "Inspect a form in its defining namespace with the given lexical names.
  Snapshot registered breakpoints without invoking handlers or preparers.
  Unknown macros remain opaque. Opted-in macro inspection supplies a
  presence-only &env. It cannot supply compiler LocalBinding objects. A graph consumer can request inspection
  of additional macro bodies, which remain explicit boundaries. project
  receives the source form and the resolved call or effect, after operands
  have been visited in source order."
  ([ns locals form] (resolve-form ns locals form {}))
  ([ns locals form {:keys [project inspect-macro?]}]
   (let [effects (cps/effects)
         expanding (volatile! #{})
         next-id (volatile! -1)]
     (letfn [(block [env forms] [:do nil (mapv #(node env %) forms)])
             (bindings [env op pairs body]
               (loop [env env pairs (seq pairs) ids []]
                 (if pairs
                   (let [[name init & more] pairs
                         value (node env init)
                         id (vswap! next-id inc)]
                     (recur (assoc env name id) more (conj ids [id name value])))
                   [op ids (block env body)])))
             (closure [env form]
               ;; Conservative escape summary. Do not enter a function body.
               (let [xs (tree-seq #(and (coll? %) (not (and (seq? %) (= 'quote (first %))))) seq form)
                     sites? (some #(and (seq? %) (contains? effects (qualified (target ns env (first %))))) xs)]
                 [:closure (when sites? form) (vec (keep env (filter symbol? xs)))]))
             (function [env [_ & tail :as form]]
               (let [named? (symbol? (first tail))
                     env (if named? (assoc env (first tail) nil) env)
                     tail (if named? (rest tail) tail)
                     clauses (if (vector? (first tail)) [tail] tail)
                     summaries (mapv (fn [[params & body]]
                                       (closure (into env (zipmap params (repeat nil))) (vec body)))
                                     clauses)]
                 [:closure (when (some second summaries) form)
                  (into [] (mapcat peek) summaries)]))
             (expand [env form v q]
               ;; The ambient Clojure compiler may have entirely different
               ;; locals. Invoke the resolved macro with the inspected scope.
               (if (contains? @expanding form)
                 [:opaque-macro q (closure env form)]
                 (do
                   (vswap! expanding conj form)
                   (try
                     (let [locals (zipmap (keys env) (repeat true))
                           expansion (binding [*ns* ns] (apply v form locals (rest form)))
                           body (node env expansion)]
                       (if (trusted-macros q) body [:macro q body]))
                     (finally (vswap! expanding disj form))))))
             (call [env form]
               (let [[f & args] form
                     v (target ns env f)
                     q (qualified v)
                     resolved (fn [op data]
                                (let [expr [op data (mapv #(node env %) args)]]
                                  (if project (project form expr) expr)))]
                 (cond
                   (cps/opaque-scopes q) [:task nil (block env args)]
                   ;; Task lowering rewrites append! to a suspending site.
                   ;; Conservatively fence it even under nested body scopes.
                   (= 'org.replikativ.spindel.impl.engine/append! (cps/canonical q))
                   (resolved :effect (cps/canonical q))
                   ;; A registered breakpoint can itself be a macro.
                   (contains? effects q) (resolved :effect (cps/canonical q))
                   (:macro (meta v))
                   (if (or (trusted-macros q) (and inspect-macro? (inspect-macro? q)))
                     (expand env form v q)
                     [:opaque-macro q (closure env form)])
                   :else (resolved :call [q f (when-not q (node env f))]))))
             (node [env x]
               (cond
                 (symbol? x) [:ref (get env x x)]
                 (and (seq? x) (seq x))
                 (let [[op & args] x]
                   (case op
                     quote [:quote (first args)]
                     var [:var]
                     do (block env args)
                     let* (bindings env :let (first args) (rest args))
                     loop* (bindings env :loop (first args) (rest args))
                     recur [:recur nil (mapv #(node env %) args)]
                     if (let [[test then else] args]
                          [:if (nil? else) (mapv #(node env %) [test then else])])
                     case* (let [[test _ _ default arms] args]
                             [:case (node env test) (mapv #(node env %) (cons default (map second (vals arms))))])
                     fn* (function env x)
                     letfn* (let [[pairs & body] args
                                  names (take-nth 2 pairs)
                                  scoped (into env (zipmap names (repeatedly #(vswap! next-id inc))))]
                              [:letfn (mapv #(node scoped %) (take-nth 2 (rest pairs)))
                               (block scoped body)])
                     catch (let [[_ name & body] args
                                 local (vswap! next-id inc)]
                             [:host nil [(block (assoc env name local) body)]])
                     . (let [[obj member & more] args
                             operands (if (seq? member) (rest member) more)]
                         [:host nil (mapv #(node env %) (cons obj operands))])
                     (try finally throw new set! monitor-enter monitor-exit)
                     [:host (when (and (= op 'try) (some #(and (seq? %) (= 'catch (first %))) args)) x)
                      (mapv #(node env %) args)]
                     (if (special-symbol? op) [:opaque x] (call env x))))
                 (map? x) [:map nil (mapv #(node env %) (mapcat identity x))]
                 (vector? x) [:vector nil (mapv #(node env %) x)]
                 (set? x) [:set nil (mapv #(node env %) x)]
                 :else [:literal x]))]
       (node (zipmap locals locals) form)))))
