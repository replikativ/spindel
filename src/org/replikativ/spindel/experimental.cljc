(ns org.replikativ.spindel.experimental
  #?(:cljs (:require-macros [org.replikativ.spindel.experimental :refer [fuse]]))
  (:require [is.simm.partial-cps.sequence :as pseq]
            [org.replikativ.spindel.seq :as sq #?@(:cljs [:include-macros true])]
            #?(:clj [org.replikativ.spindel.impl.cps :as cps])
            [org.replikativ.spindel.impl.engine :as engine #?@(:cljs [:include-macros true])]))

(defn ^:no-doc fold-pages [rf seed xs]
  ;; Projection failures belong to the private source link. Rereading a
  ;; failed link must not repeat the successful prefix of the page.
  (sq/reduce (fn [_ a] a) seed
             (engine/aseq [state [seed xs]]
                          (let [[a v] state]
                            (when (seq v)
                              (let [n (min 1024 (count v))
                                    b (rf a (subvec v 0 n))]
                                [b (when-not (reduced? b) [b (subvec v n)])]))))))

(defn ^:no-doc fold-vector [rf seed xs]
  (fold-pages (partial pseq/reduce-chunk rf) seed xs))

(defn- checked-step [step s]
  (let [out (step s)]
    (if (or (nil? out) (and (vector? out) (= 2 (count out))))
      out
      (throw (engine/invalid-ex :aseq "an aseq step returns [value next-state] or nil" {:value out})))))

(defn- batch [step rf a s]
  ;; A page bounds work, never lookahead. Nothing runs after reduced.
  (loop [a a, s s, left 128]
    (if (zero? left)
      [[false a] [a s]]
      (if-let [[x tail] (checked-step step s)]
        (let [b (rf a x)]
          (if (reduced? b)
            [[true @b] nil]
            (recur b tail (dec left))))
        [[true a] nil]))))

;; A seeded reduce has two independent failure boundaries. A failed
;; producer/projection stays failed. A failed reducer must see exactly
;; the same projected value and accumulator on retry, even in a fork.
(def ^:private skipped #?(:clj (Object.) :cljs (js-obj)))

(defn- source-failure! [e]
  (engine/advance-fold! [:error e])
  (throw e))

(defn- reduce-batch [rf project step a input p]
  ;; Vector offsets stay local until a checkpoint. Generator steps already
  ;; return a pair, so neither path allocates a projected pair per row.
  (let [limit (if step 128 (min 1024 (count input)))]
    (loop [a a, s input, i 0]
      (if (= i limit)
        (if (and (nil? step) (= i (count s)))
          [:done a]
          [:more a (if step s (subvec s i)) p])
        (let [out (when step
                    (try (checked-step step s)
                         (catch #?(:clj Throwable :cljs :default) e (source-failure! e))))]
          (if (and step (nil? out))
            [:done a]
            (let [v (try (project skipped (if step (nth out 0) (nth s i)))
                         (catch #?(:clj Throwable :cljs :default) e (source-failure! e)))
                  tail (if step (nth out 1) s)
                  b (if (identical? skipped v)
                      a
                      (try (rf a v)
                           (catch #?(:clj Throwable :cljs :default) e
                             (engine/advance-fold! [:retry a (if step tail (subvec s (inc i))) p v])
                             (throw e))))]
              (if (reduced? b)
                [:done @b]
                (recur b tail (inc i))))))))))

(defn ^:no-doc fold-reduce [rf seed project step init]
  ;; Cold links provide scheduling boundaries. Only the fold checkpoint
  ;; retains the current input. Successful rows need no individual commits.
  (let [p0 (engine/aseq [s nil] [s nil])]
    (engine/fold-spin [p0 [rf seed project step] [:more seed init p0]]
                      (loop [[tag a s p v] (engine/fold-state)]
                        (case tag
                          :done a
                          :error (throw a)
                          :retry (let [b (rf a v)]
                                   (recur (engine/advance-fold! (if (reduced? b) [:done @b] [:more b s p]))))
                          :more (let [[_ nx] (engine/await p)]
                                  (recur (engine/advance-fold! (reduce-batch rf project step a s nx)))))))))

(defn ^:no-doc fold-generator [rf seed step init]
  (sq/reduce (fn [_ [done? a]] (if done? (reduced a) a)) seed
             (engine/aseq [state [seed init]]
                          (when state (batch step rf (first state) (second state))))))

(defn ^:no-doc plain-vector? [v]
  #?(:clj (identical? (class []) (class v))
     :cljs (instance? cljs.core/PersistentVector v)))

#?(:clj
   (do
     (defn- collect-page [env acc item expr seed xs]
       ;; The transient belongs to one synchronous callback. Only persistent
       ;; values cross a scheduling boundary or enter a fork checkpoint.
       (if (:js-globals env)
         `(fold-pages
           (fn [init# page#]
             (let [out# (reduce (fn [~acc ~item] ~expr) (transient init#) page#)]
               (with-meta (persistent! out#) (meta init#))))
           ~seed ~xs)
         `(fold-pages
           (fn [init# ^Iterable page#]
             (let [it# (.iterator page#)]
               (loop [~acc (transient init#)]
                 (if (.hasNext it#)
                   (let [~item (.next it#)]
                     (recur ~expr))
                   (with-meta (persistent! ~acc) (meta init#))))))
           ~seed ~xs)))

     (defn- op [env form]
       (when (seq? form)
         (case (cps/head-name env (first form))
           org.replikativ.spindel.impl.engine/aseq :aseq
           org.replikativ.spindel.seq/into :into
           org.replikativ.spindel.seq/reduce :reduce
           org.replikativ.spindel.seq/map :map
           org.replikativ.spindel.seq/filter :filter
           org.replikativ.spindel.seq/take :take
           org.replikativ.spindel.seq/for :for
           nil)))

     ;; Never expand a user macro twice or move a breakpoint into a callback.
     (defn- direct? [env x]
       (cond
         (seq? x)
         (let [h (first x)]
           (and (or (keyword? h)
                    (#{'if 'do 'throw} h)
                    (#{'clojure.core/when 'cljs.core/when} (cps/head-name env h))
                    (and (symbol? h)
                         (or (cps/local? env h)
                             (if (:js-globals env)
                               (contains? '#{cljs.core/inc cljs.core/dec cljs.core/odd? cljs.core/even?
                                             cljs.core/zero? cljs.core/pos? cljs.core/neg? cljs.core/<
                                             cljs.core/> cljs.core/= cljs.core/+ cljs.core/- cljs.core/*
                                             cljs.core/count cljs.core/nth cljs.core/identity}
                                          (cps/head-name env h))
                               (let [v (resolve h)]
                                 (and (var? v) (not (:macro (meta v)))
                                      (not (contains? (cps/effects) (cps/head-name env h)))))))))
                (every? #(direct? env %) (rest x))))
         (coll? x) (every? #(direct? env %) x)
         :else true))

     (defn- bind-local [env sym]
       (if (:js-globals env) (assoc-in env [:locals sym] {:name sym}) (assoc env sym true)))

     (defn- generator [env form]
       (when (and (= :aseq (op env form)) (= 3 (count form))
                  (vector? (second form)) (= 2 (count (second form))))
         (let [[s init] (second form) body (nth form 2)]
           (when (and (simple-symbol? s) (direct? (bind-local env s) body))
             [s init body]))))

     (defn- pipeline [env form]
       (loop [form form, stages []]
         (let [kind (op env form)]
           (cond
             (and (#{:map :filter} kind) (= 3 (count form)))
             ;; The emitted callback captures one local per stage. Avoid oversized
             ;; JVM closure constructors and unbounded expression depth.
             (when (< (count stages) 32)
               (recur (nth form 2) (conj stages [kind (second form) (gensym "callback")])))

             (= :for kind)
             (when (and (= 3 (count form)) (vector? (second form)))
               (let [[x src modifier pred :as bindings] (second form)
                     body (nth form 2)]
                 (when (and (simple-symbol? x)
                            (or (= 2 (count bindings)) (and (= 4 (count bindings)) (= :when modifier)))
                            (direct? (bind-local env x) [pred body]))
                   [src stages [x modifier pred body (meta form)]])))

             (or (seq stages) (generator env form)) [form stages nil]))))

     (defn- emit [env form]
       (let [kind (op env form)
             into? (and (= :into kind) (= 3 (count form))
                        (vector? (second form)) (empty? (second form)))
             reduce? (and (= :reduce kind) (= 4 (count form)))]
         (when (or into? reduce?)
           (let [input (last form)
                 take? (and into? (= :take (op env input)) (= 3 (count input)))
                 pipe (if take? (nth input 2) input)]
             (when-let [[src stages comprehension] (pipeline env pipe)]
               ;; Evaluate terminal operands then outer-to-inner callback expressions
               ;; exactly once. Dispatch before demanding the source.
               (let [[x modifier pred body site] comprehension
                     xs (gensym "source") acc (gensym "acc") item (gensym "item")
                     rf (gensym "rf") seed (gensym "seed") n (gensym "limit")
                     [state init producer] (generator env src)
                     ;; Reactive adoption keys off the original creation sites,
                     ;; including the site salt of macro-generated forms.
                     source (if state (with-meta `(engine/aseq [~state ~xs] ~producer) (meta src)) xs)
                     bindings (vec (concat (if reduce? [rf (second form) seed (nth form 2)] [seed (second form)])
                                           (when take? [n (second input)])
                                           (mapcat (fn [[_ arg g]] [g arg]) stages)
                                           [xs (if state init src)]))
                     reference (reduce (fn [in [k _ g]]
                                         (if (= k :map) `(sq/map ~g ~in) `(sq/filter ~g ~in)))
                                       (if x (with-meta `(sq/for [~x ~source ~@(when modifier [:when pred])] ~body) site) source)
                                       (rseq stages))
                     sink (fn [add v]
                            (cond
                              reduce? v
                              take? `(let [out# (conj ~acc ~v)]
                                       (if (= (count out#) ~n) (reduced out#) out#))
                              :else `(~add ~acc ~v)))
                     emit-step (fn [add]
                                 (reduce (fn [emit [k _ g]]
                                           (if (= k :map)
                                             (fn [v] (emit `(~g ~v)))
                                             (fn [v] (let [y (gensym "value")]
                                                       `(let [~y ~v] (if (~g ~y) ~(emit y) ~acc))))))
                                         (partial sink add) stages))
                     expression (fn [step]
                                  (if x
                                    `(let [~x ~item] ~(if modifier `(if ~pred ~(step body) ~acc) (step body)))
                                    (step item)))
                     callback `(fn [~acc ~item] ~(expression (emit-step `conj)))
                     fallback (if reduce?
                                `(sq/reduce ~rf ~seed ~reference)
                                `(sq/into ~seed ~(if take? `(sq/take ~n ~reference) reference)))]
                 `(let ~bindings
                    (if (and (not (engine/in-computation?))
                             ~@(when reduce? [`(not (reduced? ~seed))])
                             ~@(when take? [`(pos-int? ~n)])
                             ;; An existing position can be shared. Its intermediate
                             ;; realizers outlive a cancelled reader and can keep
                             ;; pulling, including advancing subscription credit.
                             ~@(when-not state [`(plain-vector? ~xs)]))
                      ~(cond
                         reduce? `(fold-reduce ~rf ~seed ~callback ~(when state `(fn [~state] ~producer)) ~xs)
                         state `(fold-generator ~callback ~seed (fn [~state] ~producer) ~xs)
                         (and into? (not take?))
                         (collect-page env acc item (expression (emit-step `conj!)) seed xs)
                         :else `(fold-vector ~callback ~seed ~xs))
                      ~fallback))))))))

     (defmacro fuse
       "Experimental hint for a terminal Spindel pipeline. Subject to change.
   The caller promises pure synchronous callbacks over replayable data,
   independent of dynamic bindings, identity and scheduling. They may throw.
   Fuses unary map/filter and simple single-binding for with optional :when
   into seeded reduce or into [] (optionally over take) on persistent vectors.
   A directly nested synchronous aseq can batch its private steps under the
   same purity promise. Existing positions keep their original realizers.
   Unsupported forms and sources retain ordinary execution."
       [form]
       (or (emit &env form) form))))
