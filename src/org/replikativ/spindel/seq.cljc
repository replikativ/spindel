(ns ^:no-doc org.replikativ.spindel.seq
  "Async sequences over positions (C0), documented through the facade
   `org.replikativ.spindel.core` (`sp`). A position is a value: `(await p)`
   returns `[v next-position]`, or nil at the end. Every function here is a
   pull sequence whose state is passed from element to element (no shared
   mutable state), so its elements are realized once per world and forks
   stay independent.

   **Sources.** Each source argument is coerced once, when the sequence is
   constructed (`seq-source`): a position is itself; `nil` is a fresh
   position already at the end (ready, starting nothing); any other plain
   Clojure value (a collection, a lazy seq, an eduction, a string) is read as by
   `from-coll`, its elements replayable values; a signal, cell, task, computation, deferred,
   stream, mailbox or semaphore is refused with a hint, and so is any other
   value, a foreign asynchronous sequence included. Transformers return a
   position, folds (`reduce`, `into`) a computation, also for a collection.

   **Functions** passed in (`f`, `pred`) run synchronously inside the step
   that realizes an element: they must not await (an effect there is a
   runtime error) and should be pure.

   **Transducers.** Transducer state must be a value: a fork, a re-run or a
   ::forked retry may continue the same unread tail, so clojure.core
   transducers, whose state is hidden and mutable, are refused. With one
   argument fewer (`(map f)`, `(filter pred)`, `(take n)`, …, `(dedupe)`, and
   `cat`) these return a Stage, an opaque value that satisfies the rule,
   composed with `comp` and run by `sequence`, `transduce` and `into`,
   which accept Stages only (a check against mistakes, not a security
   boundary). `(xf rf)` of a Stage is an ordinary clojure.core transducer. `(map f)` asserts that `f`
   is pure and returns replayable values, as does every function given to a
   Stage."
  (:refer-clojure :exclude [await map filter keep mapcat take drop take-while concat merge reduce into
                            dedupe partition-all reductions sequence transduce cat comp for
                            remove drop-while take-nth interpose map-indexed keep-indexed distinct
                            partition-by replace partition take-last drop-last interleave cycle
                            first last count some every? group-by])
  (:require [clojure.core :as cc]
            [org.replikativ.spindel.impl.engine :as engine :refer [aseq await await-any fold-spin spin]]
            [is.simm.partial-cps.sequence :as pseq])
  ;; public keywords are spelled out (see impl.engine's ns form)
  #?(:cljs (:require-macros [org.replikativ.spindel.impl.engine :refer [aseq fold-spin spin]])))

;; markers no element can equal
(def ^:private end #?(:clj (Object.) :cljs #js {}))
(def ^:private none #?(:clj (Object.) :cljs #js {}))

(defn ^:no-doc from-coll
  "The elements of `coll` as a sequence, read lazily: `(seq coll)` runs at
   the first read, and each read realizes one element. The elements must be
   replayable values: a lazy seq realizes in host memory that every world
   shares. `nil` is the end, already settled (Q7): a fresh position of the
   current world, ready at once, that starts nothing."
  [coll]
  (if (nil? coll)
    (engine/ended-link)
    (aseq [s coll] (when-let [s (seq s)] [(cc/first s) (rest s)]))))

(defn- type-name [x] #?(:clj (if (nil? x) "nil" (.getName (class x))) :cljs (pr-str (type x))))

(defn- refuse [msg data]
  (throw (engine/invalid-ex :sequence msg data)))

(def ^:private kind-hints
  {:signal "a signal is a current value, not a sequence: read it with track in a body"
   :cell "a cell is a current value, not a sequence: read it with track in a body"
   :task "a task has one value, not a sequence: await it in a body"
   :computation "a computation has one value, not a sequence: await it in a body"
   :deferred "a deferred has one value, not a sequence: await it in a body"
   :stream "readers of a stream hold positions: use (sp/position s)"
   :mailbox "a mailbox is a consuming source: take! from it in a task and append! to a stream"
   :semaphore "a semaphore is a consuming source: acquire! from it in a task and append! to a stream"})

(defn- refuse-kind [kind]
  (refuse (str "not a sequence: " (kind-hints kind (str "a " (name kind) " handle"))) {:kind kind}))

(defn- foreign-async-seq?
  "An explicit implementation of partial-cps's PAsyncSeq (deftype, record,
   reify), not one of the protocol's stock extensions to collections."
  [x]
  #?(:clj (instance? is.simm.partial_cps.sequence.PAsyncSeq x)
     :cljs (and (implements? pseq/PAsyncSeq x)
                (not (or (instance? cljs.core/PersistentVector x) (instance? cljs.core/List x)
                         (instance? cljs.core/EmptyList x) (instance? cljs.core/LazySeq x)
                         (instance? cljs.core/IndexedSeq x) (instance? cljs.core/Range x)
                         (instance? cljs.core/Subvec x) (instance? cljs.core/IntegerRange x))))))

(defn- channel?
  "A core.async channel, recognized by its read-port interface (core.async
   is not a dependency)."
  [x]
  #?(:jolt (when-let [n (find-ns 'clojure.core.async.impl.protocols)]
             (when-let [read-port (ns-resolve n 'ReadPort)]
               (satisfies? @read-port x)))
     :clj (boolean (cc/some #(= "clojure.core.async.impl.protocols.ReadPort" (.getName ^Class %)) (supers (class x))))
     :cljs (let [c (some-> x .-constructor)]
             (and (some? c) (= "cljs.core.async.impl.channels/ManyToManyChannel" (.-cljs$lang$ctorStr c))))))

(defn- as-source [x from-collection]
  (cond
    (engine/handle? x)
    (let [kind (engine/handle-kind x)]
      (case kind
        :link x
        (refuse-kind kind)))
    (nil? x) (engine/ended-link)
    (foreign-async-seq? x) (refuse (str "not a sequence: a foreign asynchronous sequence (" (type-name x) ")")
                                   {:input-type (type x)})
    (or (coll? x) (seq? x) (string? x)
        (instance? #?(:clj clojure.core.Eduction :cljs cljs.core/Eduction) x))
    (from-collection x)
    :else (refuse (str "not a sequence: a " (type-name x)
                       (if (channel? x)
                         "; take from a channel in a task and append! to a stream"
                         "; a sequence is a position or a Clojure collection"))
                  {:input-type (type x)})))

(defn ^:no-doc seq-source
  "The position a sequence function reads for argument `x` (see the
   namespace doc): checked once, at construction, by a handle's kind and
   lineage, which never change once its row is bound; the read checks
   that its row is live. A handle whose creation is still queued is
   admitted by the kind that creation records. Unchecked: a public entry
   checks its user operands first (`check-sources!`, §5.0), so an alias of a
   pending reference (kind unknown) never reaches it."
  [x]
  (as-source x from-coll))

;; ---------------------------------------------------------------------------
;; Transducers: Stage values
;;
;; Transducer state must be a value: a fork, a re-run or a ::forked retry
;; may continue the same unread tail, and each must start from the state
;; that tail was reached with. clojure.core transducers keep hidden mutable
;; state, so they are refused. A Stage is an opaque value (§6.1 S4: its
;; representation is not API). Inside, it holds a vector of ops
;; `[name & args]` (`[:take 3]`, `[:map f]`, `[:partition-all n]`); the
;; implementations (initial state, step, completion) are this namespace's
;; private table, `op-init`, `op-step` and `op-complete`. Admission checks
;; that each op is a known name with its arguments, nothing more: this is
;; not a security boundary, an edited op is either one the constructors make
;; or refused. A step returns [s' tag out stop?] and a completion [tag out],
;; `tag` :none, :one (`out` is the value) or :many (`out` is a seqable of
;; values). The sequence driver keeps the states in its own (value) state,
;; so forks, restarts and adoption copy them; host consumers of a Stage keep
;; them in volatiles, as any clojure.core transducer does.

(defn- check-sources!
  "§5.0: a sequence function's user operands at its public entry. Every
   handle among `srcs` is checked, and waited for while pending, before any
   is converted (`engine/preflight-operands!`); a handle that is not a
   position then gets the kind refusal, still before any conversion.
   A collection given as one source is
   data: its elements are not checked."
  [op srcs]
  (doseq [k (engine/preflight-operands! op srcs)]
    (when (and k (not= :link k)) (refuse-kind k))))

(defn- user-sources [op srcs]
  (check-sources! op srcs)
  (mapv seq-source srcs))

(defn- user-source [op src] (nth (user-sources op [src]) 0))

(defn- unsafe-xf [x]
  (throw (engine/unsafe-transducer-ex (str "not a spindel transducer: a " (type-name x) "; build transducers from sp/map, sp/filter, "
                                           "sp/take, … composed with sp/comp: clojure.core transducers keep host-mutable state "
                                           "that forks and retries would share")
                                      {:value x})))

(defn- expansion [out]
  (if (or (nil? out) (seqable? out))
    out
    (throw (engine/unsafe-transducer-ex (str "a transducer expansion must be a seqable collection, not a " (type-name out))
                                        {:value out}))))

(def ^:private op-arity
  "The ops: each name with its argument count."
  {:map 1 :filter 1 :keep 1 :mapcat 1 :cat 0 :take 1 :drop 1 :take-while 1 :partition-all 1 :dedupe 0
   :drop-while 1 :take-nth 1 :interpose 1 :map-indexed 1 :keep-indexed 1 :distinct 0 :partition-by 1})

(defn- op-init [op]
  (case (nth op 0)
    (:take :drop) (nth op 1)
    :partition-all []
    :dedupe none
    :drop-while true
    (:take-nth :map-indexed :keep-indexed) 0
    :interpose false
    :distinct #{}
    nil))

(defn- op-step [op s x]
  (case (nth op 0)
    :map [s :one ((nth op 1) x) false]
    :filter (if ((nth op 1) x) [s :one x false] [s :none nil false])
    :keep (let [v ((nth op 1) x)] (if (nil? v) [s :none nil false] [s :one v false]))
    :mapcat [s :many ((nth op 1) x) false]
    :cat [s :many x false]
    :take (let [nn (dec s)] [nn (if (pos? s) :one :none) x (not (pos? nn))])
    :drop (if (pos? s) [(dec s) :none nil false] [s :one x false])
    :take-while (if ((nth op 1) x) [s :one x false] [s :none nil true])
    :partition-all (let [acc (conj s x)] (if (= (nth op 1) (cc/count acc)) [[] :one acc false] [acc :none nil false]))
    :dedupe (if (= s x) [s :none nil false] [x :one x false])
    :drop-while (if (and s ((nth op 1) x)) [s :none nil false] [false :one x false])
    :take-nth (if (zero? s) [(dec (nth op 1)) :one x false] [(dec s) :none nil false])
    :interpose (if s [s :many [(nth op 1) x] false] [true :one x false])
    :map-indexed [(inc s) :one ((nth op 1) s x) false]
    :keep-indexed (let [v ((nth op 1) s x)] (if (nil? v) [(inc s) :none nil false] [(inc s) :one v false]))
    :distinct (if (contains? s x) [s :none nil false] [(conj s x) :one x false])
    ;; the state: nil before the first input, then [run key]
    :partition-by (let [k ((nth op 1) x)]
                    (cond (nil? s) [[[x] k] :none nil false]
                          (= k (nth s 1)) [[(conj (nth s 0) x) k] :none nil false]
                          :else [[[x] k] :one (nth s 0) false]))))

(defn- op-complete [op s]
  (case (nth op 0)
    :partition-all (if (seq s) [:one s] [:none nil])
    :partition-by (if s [:one (nth s 0)] [:none nil])
    [:none nil]))

(defn- push-out
  "The rf of a host consumer applied to one stage output."
  [rf acc tag out]
  (case tag
    :none acc
    :one (rf acc out)
    :many (cc/reduce (fn [acc x] (let [r (rf acc x)] (if (reduced? r) (reduced r) r))) acc (expansion out))))

(defn- host-xf
  "The ops as an ordinary transducer over `rf`; the op states in volatiles
   owned by this application."
  [ops rf]
  (cc/reduce (fn [rf op]
               (let [st (volatile! (op-init op))]
                 (fn
                   ([] (rf))
                   ([acc] (let [[tag out] (op-complete op @st)]
                            (rf (if (= :none tag) acc (unreduced (push-out rf acc tag out))))))
                   ([acc x] (let [[s tag out stop?] (op-step op @st x)
                                  _ (vreset! st s)
                                  acc (push-out rf acc tag out)]
                              ;; a refused output: no input is kept (see `cut`)
                              (when (or stop? (reduced? acc)) (vreset! st nil))
                              (if stop? (ensure-reduced acc) acc))))))
             rf (rseq ops)))

(deftype ^:no-doc Stage [ops]
  #?@(:clj [clojure.lang.IFn
            (invoke [_ rf] (host-xf ops rf))
            (applyTo [this args] (clojure.lang.AFn/applyToHelper this args))]
      :cljs [IFn
             (-invoke [_ rf] (host-xf ops rf))]))
#?(:clj (doseq [v [#'->Stage]] (alter-meta! v assoc :no-doc true)))

(defn- stage [& op] (->Stage [(vec op)]))

(defn- stage-ops
  "The ops of Stage `x`: refused unless `x` is a Stage whose every op is a
   known name with its argument count."
  [x]
  (if-not (instance? Stage x)
    (unsafe-xf x)
    (let [ops (.-ops ^Stage x)]
      (doseq [op (if (vector? ops) ops [ops])]
        ;; a tag is looked up, or printed, only when it is a keyword: an
        ;; edited tag may be any value (a lazy seq is not realized)
        (when-not (and (vector? op) (keyword? (nth op 0 nil))
                       (some-> (op-arity (nth op 0)) inc (== (cc/count op))))
          (throw (engine/unsafe-transducer-ex (str "not a known Stage op: "
                                                   (let [tag (when (vector? op) (nth op 0 nil))]
                                                     (if (keyword? tag) (str tag) (str "a " (type-name (if (vector? op) tag op)))))
                                                   "; the ops are " (pr-str (sort (keys op-arity))) ", made by sp/map, sp/take, …")
                                              {:op op}))))
      ops)))

(defn ^:no-doc comp
  "The composition of Stages (`sp/map`, `sp/filter`, … with one argument,
   `sp/cat`), left to right as `clojure.core/comp` of transducers; `(comp)`
   is the identity. Any other argument is refused before anything runs:
   clojure.core transducers keep host-mutable state that forks and retries
   would share."
  [& xfs]
  (->Stage (cc/into [] (cc/mapcat stage-ops) xfs)))

(def ^:no-doc cat
  "The Stage that concatenates its inputs (seqable collections)."
  (stage :cat))

;; Operator heads (.internal/head-tail-design.md): a sequence's operands are
;; its initial state, never captures of its step, so a tail link (which
;; keeps only the step and its own state) does not reach the consumed
;; input. The head's state is an `engine/operands` tuple, which the engine
;; compares element by element on adoption (`same-capture?`, as captures):
;; only these steps read it, through `args`, and only element by element.
;; A tail's state is a plain vector or seq of the same shape.

(defn- args [st] (if (engine/operands? st) (engine/operands-vec st) st))

(defn ^:no-doc map
  "`(f a b …)` of the elements of `src` and `srcs` read in lockstep: one
   element of each per step, read in argument order; the first end or error
   in that order ends or fails the result. `(map f)`: the Stage."
  ([f] (stage :map f))
  ([f src]
   (aseq [p (user-source :map src)] (when-let [[v nx] (await p)] [(f v) nx])))
  ([f a b]
   (aseq [ps (engine/operands (user-sources :map [a b]))]
         (let [ps (args ps)]
           (when-let [[va na] (await (nth ps 0))]
             (when-let [[vb nb] (await (nth ps 1))]
               [(f va vb) [na nb]])))))
  ([f src src2 & srcs]
   (let [n (+ 2 (cc/count srcs))]
     (aseq [ps (engine/operands (user-sources :map (list* src src2 srcs)))]
           (loop [ps (args ps) i 0 vs [] nxs []]
             (if (< i n)
               (when-let [[v nx] (await (nth ps i))]
                 (recur ps (inc i) (conj vs v) (conj nxs nx)))
               [(apply f vs) nxs]))))))

(defn ^:no-doc filter
  "The elements for which `(pred v)` is truthy. `(filter pred)`: the Stage."
  ([pred] (stage :filter pred))
  ([pred src]
   (aseq [p (user-source :filter src)]
         (loop [p p]
           (when-let [[v nx] (await p)]
             (if (pred v) [v nx] (recur nx)))))))

(defn ^:no-doc keep
  "The non-nil values of `(f v)`. `(keep f)`: the Stage."
  ([f] (stage :keep f))
  ([f src]
   (aseq [p (user-source :keep src)]
         (loop [p p]
           (when-let [[v nx] (await p)]
             (let [x (f v)] (if (some? x) [x nx] (recur nx))))))))

(defn- concat-1 [f src]
  (aseq [st (engine/operands [nil (seq-source src)])]
        (loop [buf (nth (args st) 0) p (nth (args st) 1)]
          (if-let [s (seq buf)]
            [(cc/first s) [(rest s) p]]
            (when-let [[v nx] (await p)]
              (recur (f v) nx))))))

(defn ^:no-doc mapcat
  "The concatenation of the collections `(f a b …)` over the elements of
   the sources in lockstep (see `map`). `(mapcat f)`: the Stage."
  ([f] (stage :mapcat f))
  ([f src] (concat-1 f (user-source :mapcat src)))
  ([f src & srcs] (concat-1 identity (apply map f src srcs))))

(defn ^:no-doc take
  "The first `n` elements; `(take 0 src)` never reads `src`. `(take n)`: the
   Stage, which stops on its `n`th input (on its first for 0)."
  ([n] (stage :take n))
  ([n src]
   (aseq [st (engine/operands [n (user-source :take src)])]
         (let [[n p] (args st)]
           (when (pos? n)
             (when-let [[v nx] (await p)] [v [(dec n) nx]]))))))

(defn ^:no-doc drop
  "All but the first `n` elements. `(drop n)`: the Stage."
  ([n] (stage :drop n))
  ([n src]
   (aseq [st (engine/operands [n (user-source :drop src)])]
         (loop [n (nth (args st) 0) p (nth (args st) 1)]
           (when-let [[v nx] (await p)]
             (if (pos? n) (recur (dec n) nx) [v [0 nx]]))))))

(defn ^:no-doc take-while
  "The elements up to the first for which `(pred v)` is falsy.
   `(take-while pred)`: the Stage."
  ([pred] (stage :take-while pred))
  ([pred src]
   (aseq [p (user-source :take-while src)]
         (when-let [[v nx] (await p)]
           (when (pred v) [v nx])))))

(defn- positive-size!
  "`n` when it is a positive integer, else throws ::invalid with `reason`."
  [op reason n]
  (if (and (integer? n) (pos? n))
    n
    ;; a constant message: printing `n` could force user input (an
    ;; infinite or throwing lazy seq passed by mistake)
    (throw (engine/invalid-ex reason (str (name op) " needs a positive integer " (if (= :step reason) "step" "size"))
                              {:op op :value n}))))

(defn- windows
  "Vectors of `n` elements starting every `step` elements. A shorter last
   window, when the source ends inside one: dropped for `:drop`, each one for
   `:all` (as `partition-all`), padded from `pad` for `:pad`."
  [op n step tail pad src]
  ;; the state: [carry skip next], `carry` the elements read for the next
  ;; window (step < n), `skip` those to drop before it (step > n), next nil
  ;; once the source ended. The carry is copied: a subvec would keep every
  ;; earlier window reachable.
  (aseq [st (engine/operands [[] 0 (user-source op src)])]
        (let [[carry skip p] (args st)]
          (loop [acc carry skip skip p p]
            (cond
              (and p (pos? skip)) (if-let [[_ nx] (await p)] (recur acc (dec skip) nx) (recur acc 0 nil))
              (= n (cc/count acc)) [acc [(if (< step n) (cc/into [] (subvec acc step)) []) (max 0 (- step n)) p]]
              p (if-let [[v nx] (await p)] (recur (conj acc v) 0 nx) (recur acc 0 nil))
              (empty? acc) nil
              :else (case tail
                      :drop nil
                      :all [acc [(if (< step (cc/count acc)) (cc/into [] (subvec acc step)) []) 0 nil]]
                      :pad [(cc/into acc (cc/take (- n (cc/count acc))) pad) [[] 0 nil]]))))))

(defn ^:no-doc partition-all
  "Vectors of `n` consecutive elements (a positive integer); the last may be
   shorter. With `step` (a positive integer) a vector starts every `step`
   elements, and each one that the end cuts short is kept, as
   `clojure.core/partition-all`. `(partition-all n)`: the Stage."
  ([n] (stage :partition-all (positive-size! :partition-all :partition-size n)))
  ([n src]
   (positive-size! :partition-all :partition-size n)
   (aseq [p (user-source :partition-all src)]
         (when p
           (loop [p p acc []]
             (if (= n (cc/count acc))
               [acc p]
               (if-let [[v nx] (await p)]
                 (recur nx (conj acc v))
                 (when (seq acc) [acc nil])))))))
  ([n step src]
   (windows :partition-all (positive-size! :partition-all :partition-size n)
            (positive-size! :partition-all :step step) :all nil src)))

(defn ^:no-doc partition
  "Vectors of `n` consecutive elements, starting every `step` elements (`n`
   by default), both positive integers. A last window shorter than `n` is
   dropped, or with `pad` filled from it (and shorter if `pad` runs out)."
  ([n src] (partition n n src))
  ([n step src]
   (windows :partition (positive-size! :partition :partition-size n) (positive-size! :partition :step step)
            :drop nil src))
  ([n step pad src]
   (windows :partition (positive-size! :partition :partition-size n) (positive-size! :partition :step step)
            :pad pad src)))

(defn ^:no-doc dedupe
  "The elements that differ from their predecessor. `(dedupe)`: the Stage."
  ([] (stage :dedupe))
  ([src]
   (aseq [st (engine/operands [none (user-source :dedupe src)])]
         (let [[prev p] (args st)]
           (loop [p p]
             (when-let [[v nx] (await p)]
               (if (and (not (identical? none prev)) (= v prev)) (recur nx) [v [v nx]])))))))

(defn ^:no-doc remove
  "The elements for which `(pred v)` is falsy. `(remove pred)`: the Stage."
  ([pred] (stage :filter (cc/complement pred)))
  ([pred src]
   (aseq [p (user-source :remove src)]
         (loop [p p]
           (when-let [[v nx] (await p)]
             (if (pred v) (recur nx) [v nx]))))))

(defn ^:no-doc drop-while
  "The elements from the first for which `(pred v)` is falsy on.
   `(drop-while pred)`: the Stage."
  ([pred] (stage :drop-while pred))
  ([pred src]
   ;; the head's state is the source; a tail's, [next] once dropping ended
   (aseq [st (user-source :drop-while src)]
         (if (engine/handle? st)
           (loop [p st]
             (when-let [[v nx] (await p)]
               (if (pred v) (recur nx) [v [nx]])))
           (when-let [[v nx] (await (nth st 0))] [v [nx]])))))

(defn ^:no-doc take-nth
  "Every `n`th element (a positive integer), starting with the first.
   `(take-nth n)`: the Stage."
  ([n] (stage :take-nth (positive-size! :take-nth :step n)))
  ([n src]
   (positive-size! :take-nth :step n)
   (aseq [st (engine/operands [0 (user-source :take-nth src)])]
         (let [[k p] (args st)]
           ;; the skipped elements are read on demand, by the next read
           (loop [k k p p]
             (when-let [[v nx] (await p)]
               (if (pos? k) (recur (dec k) nx) [v [(dec n) nx]])))))))

(defn ^:no-doc interpose
  "The elements with `sep` between each two. `(interpose sep)`: the Stage."
  ([sep] (stage :interpose sep))
  ([sep src]
   ;; a tail's state: [:more next] after an element, [:val v next] after a
   ;; separator, `v` already read
   (aseq [st (user-source :interpose src)]
         (if (engine/handle? st)
           (when-let [[v nx] (await st)] [v [:more nx]])
           (case (nth st 0)
             :more (when-let [[v nx] (await (nth st 1))] [sep [:val v nx]])
             :val [(nth st 1) [:more (nth st 2)]])))))

(defn ^:no-doc map-indexed
  "`(f i v)` of each element and its index from 0. `(map-indexed f)`: the
   Stage."
  ([f] (stage :map-indexed f))
  ([f src]
   (aseq [st (engine/operands [0 (user-source :map-indexed src)])]
         (let [[i p] (args st)]
           (when-let [[v nx] (await p)] [(f i v) [(inc i) nx]])))))

(defn ^:no-doc keep-indexed
  "The non-nil values of `(f i v)`, the index counting every element.
   `(keep-indexed f)`: the Stage."
  ([f] (stage :keep-indexed f))
  ([f src]
   (aseq [st (engine/operands [0 (user-source :keep-indexed src)])]
         (let [[i p] (args st)]
           (loop [i i p p]
             (when-let [[v nx] (await p)]
               (let [x (f i v)] (if (nil? x) (recur (inc i) nx) [x [(inc i) nx]]))))))))

(defn ^:no-doc distinct
  "The elements not equal to an earlier one. The elements seen are kept in
   the sequence's state. `(distinct)`: the Stage."
  ([] (stage :distinct))
  ([src]
   (aseq [st (engine/operands [#{} (user-source :distinct src)])]
         (let [[seen p] (args st)]
           (loop [p p]
             (when-let [[v nx] (await p)]
               (if (contains? seen v) (recur nx) [v [(conj seen v) nx]])))))))

(defn ^:no-doc partition-by
  "Vectors of consecutive elements with the same `(f v)`, a new one each
   time the value changes. `(partition-by f)`: the Stage."
  ([f] (stage :partition-by f))
  ([f src]
   ;; a tail's state: [run key next], `run` holding the element that began
   ;; it; nil after the last run
   (aseq [st (user-source :partition-by src)]
         (when-let [[run k p] (if (engine/handle? st)
                                (when-let [[v nx] (await st)] [[v] (f v) nx])
                                st)]
           (loop [run run p p]
             (if-let [[v nx] (await p)]
               (let [k' (f v)]
                 (if (= k k') (recur (conj run v) nx) [run [[v] k' nx]]))
               [run nil]))))))

(defn- replacing [smap]
  (fn [x] (if-let [e (find smap x)] (val e) x)))

(defn ^:no-doc replace
  "The elements, each one that is a key of `smap` replaced by its value.
   `(replace smap)`: the Stage."
  ([smap] (stage :map (replacing smap)))
  ([smap src]
   ;; captures `smap` itself, so a re-run with the same map adopts
   (aseq [p (user-source :replace src)]
         (when-let [[v nx] (await p)]
           [(if-let [e (find smap v)] (val e) v) nx]))))

(defn ^:no-doc reductions
  "The intermediate values of reducing `src` with `f`, as Clojure's
   `reductions`: `init` (read without demanding `src`), or the first element,
   then `(f acc v)` per element. An empty `src` without `init` gives `(f)`. A
   `reduced` accumulator is the last element, unwrapped."
  ([f src]
   (aseq [st (engine/operands [:first nil (user-source :reductions src)])]
         (case (nth (args st) 0)
           :first (if-let [[v nx] (await (nth (args st) 2))]
                    (if (reduced? v) [@v [:done]] [v [:step v nx]])
                    [(f) [:done]])
           :step (when-let [[v nx] (await (nth st 2))]
                   (let [acc (f (nth st 1) v)]
                     (if (reduced? acc) [@acc [:done]] [acc [:step acc nx]])))
           :done nil)))
  ([f init src]
   (aseq [st (engine/operands [:init init (user-source :reductions src)])]
         (case (nth (args st) 0)
           :init (let [[_ acc p] (args st)]
                   (if (reduced? acc) [@acc [:done]] [acc [:step acc p]]))
           :step (when-let [[v nx] (await (nth st 2))]
                   (let [acc (f (nth st 1) v)]
                     (if (reduced? acc) [@acc [:done]] [acc [:step acc nx]])))
           :done nil))))

(defn ^:no-doc concat
  "The elements of each source in turn."
  [& srcs]
  (aseq [ps (engine/operands (user-sources :concat srcs))]
        ;; a list: a tail's state must not share the head's vector
        (loop [ps (if (engine/operands? ps) (seq (apply list (engine/operands-vec ps))) ps)]
          (when ps
            (if-let [[v nx] (await (cc/first ps))]
              [v (cons nx (next ps))]
              (recur (next ps)))))))

(defn ^:no-doc interleave
  "The first element of each source in argument order, then the second of
   each, …: sources read in lockstep, as by `map`, ending with the shortest,
   and only whole rounds are given. `merge` interleaves by readiness."
  ([] (engine/ended-link))
  ([src] (aseq [p (user-source :interleave src)] (await p)))
  ([src & srcs] (concat-1 identity (apply map vector (user-sources :interleave (cons src srcs))))))

(defn ^:no-doc cycle
  "The elements of `src` repeated without end; ended at once when `src` is
   empty. Each round reads the same positions again, so `src` is realized
   once. The result keeps `src`'s first position and with it every element
   read, as `clojure.core/cycle` keeps its collection."
  [src]
  ;; a tail's state: [first next]
  (aseq [st (user-source :cycle src)]
        (let [[head p] (if (engine/handle? st) [st st] st)]
          (loop [p p from-head? (engine/handle? st)]
            (if-let [[v nx] (await p)]
              [v [head nx]]
              ;; ending at the first position: an empty source
              (when-not from-head? (recur head true)))))))

(defn- tagged
  "`[[i v] next]` per element of `src`, then `[[i end] nil]` once."
  [i src]
  (aseq [p src]
        (when p
          (if-let [[v nx] (await p)]
            [[i v] nx]
            [[i end] nil]))))

(defn ^:no-doc merge
  "The elements of all sources in the order they become ready (by
   readiness, `await-any`); ends when every source has ended."
  [& srcs]
  (aseq [ps (engine/operands (cc/into [] (map-indexed tagged) (user-sources :merge srcs)))]
        (loop [ps (args ps)]
          (let [live (vec (cc/keep-indexed (fn [i p] (when p i)) ps))]
            (when (seq live)
              (let [[[i v] nx] (await-any (mapv ps live))]
                (if (identical? end v)
                  (recur (assoc ps i nil))
                  [v (assoc ps i nx)])))))))

(defn ^:no-doc latest
  "Each read yields the newest element available: it waits for one, then
   skips over the elements that are already realized (a sliding window of
   one, for readers that only need the current state). A failed position is
   left for the next read."
  [src]
  (aseq [p (user-source :latest src)]
        (when p
          (when-let [[v nx] (await p)]
            (loop [v v nx nx]
              (if (engine/ready? nx)
                (let [r (try (await nx) (catch #?(:clj Throwable :cljs :default) _ none))]
                  (if (and r (not (identical? none r))) (recur (nth r 0) (nth r 1)) [v nx]))
                [v nx]))))))

(defn- ring-add
  "Window `[buf i]` (at most `n` elements, `i` the oldest once full) with `x`
   added: a full window overwrites its oldest slot, so it never holds more
   than `n` elements."
  [[buf i] n x]
  (let [c (cc/count buf)]
    (if (<= (inc c) n) [(conj buf x) 0] [(assoc buf i x) (rem (inc i) c)])))

(defn- ring-vec
  "The window's elements, oldest first, in a vector of their own."
  [[buf i]]
  (if (zero? i) buf (cc/into (cc/into [] (subvec buf i)) (subvec buf 0 i))))

(defn ^:no-doc take-latest
  "Each read yields a vector of the newest available elements, at most `n`
   (a positive integer): it waits for one, then takes what is already
   realized (a sliding window of `n`). A failed position is left for the
   next read."
  [n src]
  (let [n (positive-size! :take-latest :window n)]
    (aseq [p (user-source :take-latest src)]
          (when p
            (when-let [[v nx] (await p)]
              (loop [ring [[v] 0] nx nx]
                (if (engine/ready? nx)
                  (let [r (try (await nx) (catch #?(:clj Throwable :cljs :default) _ none))]
                    (if (and r (not (identical? none r)))
                      (recur (ring-add ring n (nth r 0)) (nth r 1))
                      [(ring-vec ring) nx]))
                  [(ring-vec ring) nx])))))))

(defn ^:no-doc take-last
  "The last `n` elements, read once `src` has ended; none for `n` <= 0,
   which never reads `src`."
  [n src]
  ;; the head's state is the source; a tail's, the seq of the rest
  (aseq [st (user-source :take-last src)]
        (if (engine/handle? st)
          (when (pos? n)
            (loop [ring [[] 0] p st]
              (if-let [[v nx] (await p)]
                (recur (ring-add ring n v) nx)
                (when-let [s (seq (ring-vec ring))] [(cc/first s) (rest s)]))))
          (when-let [s (seq st)] [(cc/first s) (rest s)]))))

(defn ^:no-doc drop-last
  "All but the last `n` elements (1 by default): each is given once `n`
   more have been read."
  ([src] (drop-last 1 src))
  ([n src]
   ;; a tail's state: [buf i next], `buf` a ring of the `n` elements read
   ;; ahead with `i` the oldest; next nil once `src` ended
   (aseq [st (user-source :drop-last src)]
         (let [[buf i p] (if (engine/handle? st)
                           (loop [buf [] p st]
                             (if (< (cc/count buf) n)
                               (if-let [[v nx] (await p)] (recur (conj buf v) nx) [buf 0 nil])
                               [buf 0 p]))
                           st)]
           (when p
             (when-let [[v nx] (await p)]
               (if (seq buf)
                 [(nth buf i) [(assoc buf i v) (rem (inc i) (cc/count buf)) nx]]
                 [v [buf i nx]])))))))

(defn- chunk-view [chunk start stop]
  ;; reduce-chunk only needs count and indexed access. Preserve demand
  ;; for large leaves and for the tail of an unseeded reduction.
  (cond
    (and (zero? start) (= stop (cc/count chunk))) chunk
    (vector? chunk) (subvec chunk start stop) ; Jolt exposes vector leaves
    :else
    (reify
      #?(:clj clojure.lang.Counted :cljs ICounted)
      (#?(:clj count :cljs -count) [_] (- stop start))
      #?(:clj clojure.lang.Indexed :cljs IIndexed)
      (#?(:clj nth :cljs -nth) [_ i] (nth chunk (+ start i)))
      (#?(:clj nth :cljs -nth) [_ i fallback]
        (if (< -1 i (- stop start)) (nth chunk (+ start i)) fallback)))))

(def ^:private page-size 128)

(defn- reduce-page [f acc page nx]
  ;; The first element of an unseeded reduction is data, even if Reduced.
  (let [seed? (identical? acc none)]
    (if (and seed? (= 1 (cc/count page)))
      [(nth page 0) nx]
      (let [a (if seed?
                (pseq/reduce-chunk f (nth page 0) (chunk-view page 1 (cc/count page)))
                (pseq/reduce-chunk f acc page))]
        (if (reduced? a) [@a nil] [a nx])))))

(defn- saved-fold []
  (let [st (engine/fold-state)]
    (if (and (map? st) (contains? st ::input-error))
      (throw (::input-error st))
      st)))

(defn- initial-cursor [src]
  (if #?(:clj (identical? (class []) (class src))
         :cljs (instance? cljs.core/PersistentVector src))
    (when (pos? (cc/count src)) [nil src 0])
    [src]))

(defn- pull [[src chunk i] left]
  (let [more? (and chunk (< i (cc/count chunk)))
        s (when-not more? (seq (if (and chunk src) (chunk-rest src) src)))]
    (cond
      (or more? (chunked-seq? s))
      (let [c (if more? chunk (chunk-first s))
            start (if more? i 0)
            stop (min (+ start left) (cc/count c))]
        [:chunk (chunk-view c start stop) [(if more? src s) c stop]])

      s [:one (cc/first s) [(rest s)]])))

(defn- readoptable-pages [src]
  ;; The parent can retain this source while changing the fold's reducer
  ;; or seed. Keep its binding frame, realized prefix and failures on
  ;; the links, independent of the replaceable fold cursor.
  (aseq [state (engine/operands [src])]
        (let [cursor (if (engine/operands? state)
                       (initial-cursor (cc/first (args state))) state)]
          (when-let [[kind x tail] (pull cursor page-size)]
            [(if (= :chunk kind) x [x]) tail]))))

(defn- fold-checkpoints [src]
  ;; Only the first demand needs the original source identity. Thereafter
  ;; the reader owns the cursor. Each cold link is a scheduling boundary
  ;; and has no user code to run if its reader has already gone away.
  (aseq [input src] [input nil]))

(defn- terminal-source [op src]
  (check-sources! op [src])
  (cond
    (or (nil? src) (engine/handle? src)) [(seq-source src) nil]
    (engine/in-computation?) [(as-source src readoptable-pages) :pages]
    :else [(as-source src fold-checkpoints) :cursor]))

(defn- pull-owned [cursor left]
  ;; A LazySeq that threw during realization need not throw on a second read.
  (try
    (pull cursor left)
    (catch #?(:clj Throwable :cljs :default) e
      (engine/advance-fold! {::input-error e})
      (throw e))))

(defn- consume [f acc cursor retry!]
  ;; Retry a failed function on the same already-read input. Only an
  ;; exception needs an intermediate checkpoint inside a batch.
  (loop [a acc cursor cursor left page-size]
    (if (zero? left)
      [a cursor]
      (if-let [[kind x tail :as item] (if (map? cursor) (:retry cursor) (pull-owned cursor left))]
        (let [chunk? (= kind :chunk)
              seed? (identical? a none)
              result (try
                       (cond
                         chunk? (reduce-page f a x tail)
                         seed? x
                         :else (f a x))
                       (catch #?(:clj Throwable :cljs :default) e
                         (retry! a {:retry item})
                         (throw e)))]
          (cond
            chunk? result
            (and (not seed?) (reduced? result)) [@result nil]
            :else (recur result tail (dec left))))
        [a nil]))))

(defn- consume-page [mode f acc input nx cursor retry!]
  (if (= :pages mode)
    (reduce-page f acc input nx)
    (let [[a tail] (consume f acc (or cursor (initial-cursor input)) retry!)]
      [a (when tail nx) tail])))

(defn- reduce-source
  "The fold of `src` with the reducer `(make arg)`. `make` and `arg` are the
   fold's inputs, so a re-run with the same ones (a top-level `make`, the
   user's own function as `arg`) adopts the fold."
  [make arg init [src mode]]
  (fold-spin [src [make arg init mode] [init src]]
             (let [f (make arg)]
               (loop [[acc p cursor] (saved-fold)]
                 (if p
                   (if-let [[v nx] (await p)]
                     (recur (engine/advance-fold!
                             (cond
                               mode (let [[a next-p tail] (consume-page mode f acc v nx cursor
                                                                        (fn [a item] (engine/advance-fold! [a p item])))]
                                      [(if (identical? a none) (f) a) next-p tail])
                               (identical? acc none) [v nx]
                               :else (let [a (f acc v)] (if (reduced? a) [@a nil] [a nx])))))
                     (recur (engine/advance-fold! [(if (identical? acc none) (f) acc) nil])))
                   acc)))))

(defn ^:no-doc reduce
  "A lazy, memoized computation reducing an immutable sequence. A pure
   reducer starts from init or the first element (calling (f) for an empty
   source without init). A reduced accumulator ends the fold, unwrapped.
   A rerun reuses completed steps and resumes at the next unread position."
  ([f src] (reduce-source identity f none (terminal-source :reduce src)))
  ([f init src] (reduce-source identity f init (terminal-source :reduce src))))

;; ---------------------------------------------------------------------------
;; The staged driver: `sequence`, `transduce`, `into` with a Stage.
;;
;; Its state is a value {:states [s0 …] :stack [[i outs] …] :src p
;; :phase k :acc a}: `outs` still to be fed into op i (i = n: emitted, or
;; reduced into `acc` by the terminal `f`); `src` nil once the source ended or
;; was cut off; `phase` nil while reading the source, then the next op to
;; complete (n: done). A stop (`reduced`) at op i drops the source, and the
;; remainders and states at ops <= i (so their completion flushes nothing:
;; a clojure.core transducer whose output was refused keeps no input, as
;; partition-by does not keep the one that began a new run); those above
;; are still delivered. Completion runs
;; once per op, first to last, each flush passing through the later ops; a
;; stop during a flush cuts the rest of that flush.

(defn- staged [ops src acc]
  {:states (mapv op-init ops) :stack [] :src src :phase nil :acc acc})

(defn- cut [st i]
  (let [states (:states st)
        k (min (inc i) (cc/count states))]
    (assoc st :stack (filterv (fn [[j _]] (> j i)) (:stack st)) :src nil :phase (or (:phase st) 0)
           :states (cc/into (vec (repeat k nil)) (subvec states k)))))

(defn- drive
  "Runs the pure part of the driver until it emits an element
   ([:emit x st]), needs the source's next element ([:need st]) or ends
   ([:end st]). With a terminal `f`, emitted values are reduced into :acc."
  [ops f st]
  (let [n (cc/count ops)]
    (loop [st st]
      (let [stack (:stack st)]
        (if-let [[i outs] (peek stack)]
          (if-let [s (seq outs)]
            (let [x (cc/first s)
                  st (assoc st :stack (conj (pop stack) [i (rest s)]))]
              (if (== i n)
                (if f
                  (let [acc (f (:acc st) x)]
                    (if (reduced? acc)
                      (recur (cut (assoc st :acc @acc) n))
                      (recur (assoc st :acc acc))))
                  [:emit x st])
                (let [[s' tag out stop?] (op-step (nth ops i) (nth (:states st) i) x)
                      st (cond-> (assoc-in st [:states i] s')
                           (not= tag :none) (update :stack conj [(inc i) (if (= tag :one) (list out) (expansion out))]))]
                  (recur (if stop? (cut st i) st)))))
            (recur (assoc st :stack (pop stack))))
          (let [k (:phase st)]
            (cond
              (nil? k) [:need st]
              (< k n) (let [[tag out] (op-complete (nth ops k) (nth (:states st) k))]
                        ;; a completed op's state is dropped: its tails need not retain it
                        (recur (cond-> (assoc st :phase (inc k) :states (assoc (:states st) k nil))
                                 (not= tag :none) (assoc :stack [[(inc k) (if (= tag :one) (list out) (expansion out))]]))))
              :else [:end st])))))))

(defn- fed [st v nx]
  (assoc st :stack [[0 (list v)]] :src nx))

(defn- source-ended [st]
  (assoc st :src nil :phase 0))

(defn ^:no-doc sequence
  "The position of `src` (`(sequence src)`, a position itself: a host read
   of it uses the world it was made in, `in-world` names another world's
   image), or of its elements transformed by the Stage `xf` (`sp/map`,
   `sp/filter`, … with one argument, composed with `sp/comp`), one element
   per read: an expansion is consumed lazily, one item at a time."
  ([src]
   ;; §5.0: admitted before its kind is read (a refused creation is
   ;; released, a body on a pending alias :unbound); an alias of a pending
   ;; reference (kind unknown) is waited for in the world selected, else
   ;; its home, then taken by its actual kind; a position, also a queued
   ;; one, is itself
   (when (engine/handle? src)
     (engine/admit-sequence-operand! (or (engine/selected-world) (engine/anchor-world src)
                                         (throw (engine/released-ex)))
                                     src))
   (seq-source src))
  ([xf src]
   (let [ops (stage-ops xf)]
     ;; the head's state is the source position, each tail's a driver state
     (aseq [st (user-source :sequence src)]
           (loop [st (if (engine/handle? st) (staged ops st nil) st)]
             (let [r (drive ops nil st)]
               (case (nth r 0)
                 :emit [(nth r 1) (nth r 2)]
                 :end nil
                 :need (let [st (nth r 1)]
                         (if-let [[v nx] (await (:src st))]
                           (recur (fed st v nx))
                           (recur (source-ended st)))))))))))

#?(:clj
   (defn ^:no-doc blocking-seq
     "A lazy Clojure seq over a Spindel source. Each unrealized step blocks
      the consuming host thread via value. Only realize outside bodies and
      world callbacks. The view belongs to the position's world. Keep that
      world live while reading and make a separate view for each fork."
     [src]
     (letfn [(read-position [p]
               (lazy-seq
                (when-let [[v tail] (engine/value p)]
                  (cons v (read-position tail)))))]
       (read-position (sequence src)))))

(def ^:private stateless-xfs {:map cc/map :filter cc/filter :keep cc/keep})

(defn- stateless-step [ops f]
  ;; Only these transforms have no state or completion work. Bound the
  ;; nested call depth. Longer pipelines keep the iterative driver.
  (when (and (<= (cc/count ops) 32) (cc/every? #(contains? stateless-xfs (cc/first %)) ops))
    (cc/reduce (fn [rf [op g]]
                 (let [xf (get stateless-xfs op)]
                   ((xf g) rf)))
               f (rseq ops))))

(defn- feed-position [st step v nx]
  ;; A filtered input passes the accumulator through unchanged. If it is
  ;; already Reduced, only the full driver can distinguish a skip from a stop.
  (if (and step (not (reduced? (:acc st))))
    (let [a (step (:acc st) v)]
      (if (reduced? a)
        (source-ended (assoc st :acc @a))
        (assoc st :acc a :src nx)))
    (fed st v nx)))

(defn- feed-page [mode ops f st step input nx]
  (let [[st next-p tail]
        (if step
          (let [[a p tail] (consume-page mode step (:acc st) input nx (:cursor st)
                                         (fn [a item] (engine/advance-fold! (assoc st :acc a :cursor item))))]
            [(assoc st :acc a) p tail])
          (consume-page mode (fn [st x]
                               (let [[tag st] (drive ops f (fed st x nx))]
                                 (if (= :end tag) (reduced st) st)))
                        (dissoc st :cursor) input nx (:cursor st)
                        (fn [a item] (engine/advance-fold! (assoc a :src (:src st) :cursor item)))))]
    (cond
      next-p (assoc st :cursor tail :src next-p)
      (:phase st) st
      ;; EOF can follow successful steps in this same batch. A failing
      ;; stage flush must resume after those steps.
      :else (engine/advance-fold! (source-ended (dissoc st :cursor))))))

(defn- fold
  "The computation of `transduce`: from `init` when `seed?`, else from `(f)`,
   called inside the fold after admission."
  [xf f seed? init src]
  (let [ops (stage-ops xf)
        [p0 mode] (terminal-source :transduce src)
        step (stateless-step ops f)]
    (fold-spin [p0 [xf f seed? init mode] {:start p0}]
               (let [saved (saved-fold)]
                 (loop [st (if-let [p (:start saved)] (staged ops p (if seed? init (f))) saved)]
                   (if (contains? st :result)
                     (:result st)
                     (let [[tag next-st] (drive ops f st)]
                       (case tag
                         :end (do
                                ;; Completion can fail after all stages have flushed.
                                (engine/advance-fold! next-st)
                                (recur (engine/advance-fold! {:result (f (:acc next-st))})))
                         :need (let [ready (engine/advance-fold! next-st)]
                                 (if-let [[v nx] (await (:src ready))]
                                   (recur (if mode
                                            (feed-page mode ops f ready step v nx)
                                            (feed-position ready step v nx)))
                                   (recur (source-ended ready))))))))))))

(defn ^:no-doc transduce
  "A computation of reducing `src` through the Stage `xf` with `f`, as
   Clojure's `transduce`: from `init` or `(f)`; a `reduced` from `f` stops
   reading, the stages still complete, then `(f acc)`. `f` must be pure."
  ([xf f src] (fold xf f false nil src))
  ([xf f init src] (fold xf f true init src)))

(defn ^:no-doc into
  "A computation of `to` with every element of `src` added (`conj`), or
   every element transformed by the Stage `xf`."
  ([to src]
   (reduce-source identity conj to (terminal-source :into src)))
  ([to xf src] (fold xf conj true to src)))

(defn- first-step [_ x] (reduced x))
(defn- last-step [_ x] x)
(defn- count-step [n _] (inc n))
(defn- some-step [pred] (fn [_ x] (when-let [r (pred x)] (reduced r))))
(defn- every-step [pred] (fn [_ x] (if (pred x) true (reduced false))))
(defn- group-step [f] (fn [m x] (let [k (f x)] (assoc m k (conj (get m k []) x)))))

(defn ^:no-doc first
  "A computation of the first element of `src`, or nil when it is empty. It
   reads one element."
  [src]
  (reduce-source identity first-step nil (terminal-source :first src)))

(defn ^:no-doc last
  "A computation of the last element of `src`, or nil when it is empty."
  [src]
  (reduce-source identity last-step nil (terminal-source :last src)))

(defn ^:no-doc count
  "A computation of the number of elements of `src`."
  [src]
  (reduce-source identity count-step 0 (terminal-source :count src)))

(defn ^:no-doc some
  "A computation of the first truthy `(pred v)`, or nil. It stops reading
   there."
  [pred src]
  (reduce-source some-step pred nil (terminal-source :some src)))

(defn ^:no-doc every?
  "A computation of whether `(pred v)` is truthy for every element; true for
   an empty `src`. It stops reading at the first falsy one."
  [pred src]
  (reduce-source every-step pred true (terminal-source :every? src)))

(defn ^:no-doc group-by
  "A computation of a map from each `(f v)` to the vector of the elements
   with that value, in order."
  [f src]
  (reduce-source group-step f {} (terminal-source :group-by src)))

(defn- resident? [src]
  ;; Exact stock types only. A custom collection may run code in seq.
  #?(:jolt false
     :clj (let [c (class src)]
            (or (identical? c clojure.lang.PersistentVector)
                (identical? c clojure.lang.PersistentArrayMap)
                (identical? c clojure.lang.PersistentHashMap)
                (identical? c clojure.lang.PersistentHashSet)
                (identical? c clojure.lang.PersistentList)
                (string? src)))
     :cljs (or (instance? cljs.core/PersistentVector src)
               (instance? cljs.core/PersistentArrayMap src)
               (instance? cljs.core/PersistentHashMap src)
               (instance? cljs.core/PersistentHashSet src)
               (instance? cljs.core/List src)
               (string? src))))

(defn- resident-page [src]
  ;; Bound a run of rejected rows even on a large resident collection.
  ;; Only stock, already resident collections can be read ahead this way.
  (when (seq src)
    (if (vector? src)
      (let [n (min page-size (cc/count src))]
        [(subvec src 0 n) (subvec src n)])
      (loop [s (seq src), out (transient []), left page-size]
        (if (and s (pos? left))
          (recur (next s) (conj! out (cc/first s)) (dec left))
          [(persistent! out) s])))))

(defn- native-page [s]
  ;; Only stock chunks have inert indexed reads. A custom chunk's nth
  ;; belongs to the cached source link, even if the reader is replaced.
  #?(:jolt nil
     :clj (cond
            (identical? (class s) clojure.lang.LongRange) (chunk-first s)
            (or (identical? (class s) clojure.lang.ChunkedCons)
                (identical? (class s) clojure.lang.PersistentVector$ChunkedSeq))
            (let [c (chunk-first s)]
              (when (and (identical? (class c) clojure.lang.ArrayChunk)
                         (<= (cc/count c) page-size))
                c)))
     :cljs (cond
             ;; IntegerRange chunks use a computed count and indexed
             ;; multiplication. Even safe endpoints can have an inexact span.
             (instance? cljs.core/IntegerRange s)
             (when (and (js/Number.isSafeInteger (.-start s))
                        (js/Number.isSafeInteger (.-end s))
                        (js/Number.isSafeInteger (.-step s))
                        (js/Number.isSafeInteger (- (.-end s) (.-start s))))
               (chunk-first s))

             (and (chunked-seq? s)
                  (or (instance? cljs.core/ChunkedCons s)
                      (instance? cljs.core/ChunkedSeq s)
                      (instance? cljs.core/Range s)))
             (let [c (chunk-first s)]
               (when (and (instance? cljs.core/ArrayChunk c)
                          (<= (cc/count c) page-size))
                 c)))))

(defn- for-pages [src]
  (aseq [xs src]
        (when-let [s (seq xs)]
          (if-let [page (native-page s)]
            [page (chunk-rest s)]
            [[(cc/first s)] (rest s)]))))

(defn ^:no-doc for-source [src]
  ;; The first operand stays the original value or an adoptable position.
  ;; Public positions must never be interpreted as pages of input.
  (cond
    (resident? src) (if (<= (cc/count src) page-size)
                      [src false]
                      [(aseq [xs src] (resident-page xs)) true])
    (or (nil? src) (engine/handle? src)) [(sequence src) false]
    :else [(as-source src for-pages) true]))

;; An immutable page offset survives an await or fork. Only the last
;; input in this page advances to the next private position.
(defn ^:no-doc page-item [chunk i nx]
  (let [j (inc i)]
    [(nth chunk i) (if (< j (cc/count chunk)) [chunk j nx] nx)]))

#?(:clj
   (defmacro ^{:no-doc true :superficie/role :for-form} for
     "Lazy sequential comprehension over collections and Spindel positions.
      Like clojure.core/for, bindings nest with the rightmost varying fastest.
      :let introduces locals, :when skips an item, :while ends its binding.
      The first source expression is evaluated at construction. Later sources,
      modifiers and the body run on demand and may await. The result is an
      aseq position shared by readers. For a stream, pass a position or a
      subscription. Subscribe in the consumer's scope before constructing
      the comprehension. A subscription created inside a step ends with it."
     [bindings body]
     (when-not (and (vector? bindings) (seq bindings) (even? (cc/count bindings))
                    (not (keyword? (cc/first bindings))))
       (throw (IllegalArgumentException. "for requires a vector of one or more binding/source pairs")))
     (letfn [(modify [[[k v] & more :as mods] emit skip]
               (if (seq mods)
                 (let [step (modify more emit skip)]
                   (case k
                     :let `(let ~v ~step)
                     :when `(if ~v ~step ~skip)
                     :while `(when ~v ~step)
                     (throw (IllegalArgumentException. (str "Invalid for modifier " k)))))
                 emit))
             (pull [pos pages]
               `(if (engine/handle? ~pos)
                  (let [item# (await ~pos)]
                    (if (and ~pages item#)
                      (page-item (nth item# 0) 0 (nth item# 1))
                      item#))
                  (if ~pages
                    (page-item (nth ~pos 0) (nth ~pos 1) (nth ~pos 2))
                    (when-let [s# (seq ~pos)] [(cc/first s#) (rest s#)]))))
             (level [[[binding source] & more]]
               (let [[mods nested] (split-with (cc/comp keyword? cc/first) more)
                     pos (gensym "pos") tail (gensym "tail")
                     pages (gensym "pages") input (gensym "input")]
                 `(let [[~input ~pages] (for-source ~source)]
                    ~(with-meta
                       (if (seq nested)
                         ;; An operand tuple compares the original source by
                         ;; identity on adoption. Only the tails are pairs.
                         `(aseq [state# (engine/operands [~input nil])]
                                (loop [[~pos inner#] (if (engine/operands? state#)
                                                       (engine/operands-vec state#) state#)]
                                  (if inner#
                                    (if-let [[v# next#] (await inner#)]
                                      [v# [~pos next#]]
                                      (recur [~pos nil]))
                                    (when-let [[~binding ~tail] ~(pull pos pages)]
                                      ~(modify mods `(recur [~tail ~(level nested)]) `(recur [~tail nil]))))))
                         `(aseq [start# ~input]
                                (loop [~pos start#]
                                  (when-let [[~binding ~tail] ~(pull pos pages)]
                                    ~(modify mods [body tail] `(recur ~tail))))))
                       (meta &form)))))]
       (level (cc/partition 2 bindings)))))
