(ns org.replikativ.spindel.seq
  "Async sequences over positions (C0), documented through the facade
   `org.replikativ.spindel.core` (`sp`). A position is a value: `(await p)`
   returns `[v next-position]`, or nil at the end. Every function here is a
   pull sequence whose state is passed from element to element (no shared
   mutable state), so its elements are realized once per world and forks
   stay independent.

   **Sources.** Each source argument is coerced once, when the sequence is
   constructed (`seq-source`): a position is itself; a plain Clojure value (a
   collection, a lazy seq, a string, nil) is read as by `from-coll`, its
   elements replayable values; a signal, cell, task, computation, deferred,
   stream, mailbox or semaphore is refused with a hint, and so is any other
   value, a foreign asynchronous sequence included. Transformers return a
   position, folds (`reduce`, `into`) a computation, also for a collection.

   **Functions** passed in (`f`, `pred`) run synchronously inside the step
   that realizes an element: they must not await (an effect there is a
   runtime error) and should be pure.

   **Transducers.** With one argument fewer (`(map f)`, `(filter pred)`,
   `(take n)`, …, `(dedupe)`, and `cat`) these return a Stage: a transducer
   whose state is a value, composed with `comp` and run by `sequence`,
   `transduce` and `into`, which accept Stages only. A Stage is also an
   ordinary transducer for clojure.core consumers. `(map f)` asserts that `f`
   is pure and returns replayable values, as does every function given to a
   Stage."
  (:refer-clojure :exclude [await map filter keep mapcat take drop take-while concat merge reduce into
                            dedupe partition-all reductions sequence transduce cat comp])
  (:require [clojure.core :as cc]
            [org.replikativ.spindel.impl.engine :as engine :refer [aseq await await-any spin]]
            [is.simm.partial-cps.sequence :as pseq])
  ;; public keywords are spelled out (see impl.engine's ns form)
  #?(:cljs (:require-macros [org.replikativ.spindel.impl.engine :refer [aseq spin]])))

;; markers no element can equal
(def ^:private end #?(:clj (Object.) :cljs #js {}))
(def ^:private none #?(:clj (Object.) :cljs #js {}))

(defn from-coll
  "The elements of `coll` as a sequence, read lazily: `(seq coll)` runs at
   the first read, and each read realizes one element. The elements must be
   replayable values: a lazy seq realizes in host memory that every world
   shares."
  [coll]
  (aseq [s coll] (when-let [s (seq s)] [(first s) (rest s)])))

(defn- type-name [x] #?(:clj (if (nil? x) "nil" (.getName (class x))) :cljs (pr-str (type x))))

(defn- refuse [msg data]
  (throw (ex-info msg (assoc data :spindel/invalid :sequence))))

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

(defn ^:no-doc seq-source
  "The position a sequence function reads for argument `x` (see the
   namespace doc): checked once, at construction. A handle whose creation is
   still queued is checked by the first read of the result."
  [x]
  (cond
    (engine/handle? x)
    (case (engine/handle-kind x)
      :link x
      nil (aseq [p x]
                (if-let [kind (let [k (engine/handle-kind p)] (when-not (= :link k) k))]
                  (refuse-kind kind)
                  (await p)))
      (refuse-kind (engine/handle-kind x)))
    (nil? x) (from-coll nil)
    (foreign-async-seq? x) (refuse (str "not a sequence: a foreign asynchronous sequence (" (type-name x) ")")
                                   {:type (type x)})
    (or (coll? x) (seq? x) (string? x)) (from-coll x)
    :else (refuse (str "not a sequence: a " (type-name x)
                       (if (re-find #"core\.async" (type-name x))
                         "; take from a channel in a task and append! to a stream"
                         "; a sequence is a position or a Clojure collection"))
                  {:type (type x)})))

;; ---------------------------------------------------------------------------
;; Transducers: Stage values
;;
;; A Stage is a vector of stage descriptors, each with explicit immutable
;; state: `init`; `step`, (fn [s x] -> [s' tag out stop?]); `complete`,
;; (fn [s] -> [tag out]). `tag` is :none, :one (`out` is the value) or
;; :many (`out` is a seqable of values). The sequence driver keeps the
;; states in its own (value) state, so forks, restarts and adoption copy
;; them; host consumers of a Stage keep them in volatiles, as any
;; clojure.core transducer does.

(defn- unsafe-xf [x]
  (throw (ex-info (str "not a spindel transducer: a " (type-name x) "; build transducers from sp/map, sp/filter, "
                       "sp/take, … composed with sp/comp: clojure.core transducers keep host-mutable state "
                       "that forks and retries would share")
                  {:type :org.replikativ.spindel.core/unsafe-transducer :value x})))

(defn- expansion [out]
  (if (or (nil? out) (seqable? out))
    out
    (throw (ex-info (str "a transducer expansion must be a seqable collection, not a " (type-name out))
                    {:type :org.replikativ.spindel.core/unsafe-transducer :value out}))))

(defn- push-out
  "The rf of a host consumer applied to one stage output."
  [rf acc tag out]
  (case tag
    :none acc
    :one (rf acc out)
    :many (cc/reduce (fn [acc x] (let [r (rf acc x)] (if (reduced? r) (reduced r) r))) acc (expansion out))))

(defn- host-xf
  "The descriptors as an ordinary transducer over `rf`; the stage states in
   volatiles owned by this application."
  [descs rf]
  (cc/reduce (fn [rf {:keys [init step complete]}]
               (let [st (volatile! init)]
                 (fn
                   ([] (rf))
                   ([acc] (let [[tag out] (complete @st)]
                            (rf (if (= :none tag) acc (unreduced (push-out rf acc tag out))))))
                   ([acc x] (let [[s tag out stop?] (step @st x)]
                              (vreset! st s)
                              (let [acc (push-out rf acc tag out)]
                                (if stop? (ensure-reduced acc) acc)))))))
             rf (rseq descs)))

(deftype Stage [descs]
  #?@(:clj [clojure.lang.IFn
            (invoke [_ rf] (host-xf descs rf))
            (applyTo [this args] (clojure.lang.AFn/applyToHelper this args))]
      :cljs [IFn
             (-invoke [_ rf] (host-xf descs rf))]))

;; Descriptors carry this token: admission accepts only descriptors the
;; built-in constructors made, whose state is a value (no public Stage
;; constructor in phase 1).
(def ^:private built-in #?(:clj (Object.) :cljs #js {}))

(defn- stage [init step complete]
  (->Stage [{:init init :step step :complete complete ::made-by built-in}]))

(defn- no-flush [_] [:none nil])

(defn- stage-descs [x]
  (let [descs (when (instance? Stage x) (.-descs ^Stage x))]
    (if (and (vector? descs) (every? #(identical? built-in (::made-by %)) descs))
      descs
      (unsafe-xf x))))

(defn comp
  "The composition of Stages (`sp/map`, `sp/filter`, … with one argument,
   `sp/cat`), left to right as `clojure.core/comp` of transducers; `(comp)`
   is the identity. Any other argument is refused before anything runs:
   clojure.core transducers keep host-mutable state that forks and retries
   would share."
  [& xfs]
  (->Stage (cc/into [] (cc/mapcat stage-descs) xfs)))

(def cat
  "The Stage that concatenates its inputs (seqable collections)."
  (stage nil (fn [s x] [s :many x false]) no-flush))

(defn map
  "`(f a b …)` of the elements of `src` and `srcs` read in lockstep: one
   element of each per step, read in argument order; the first end or error
   in that order ends or fails the result. `(map f)`: the Stage."
  ([f] (stage nil (fn [s x] [s :one (f x) false]) no-flush))
  ([f src]
   (aseq [p (seq-source src)] (when-let [[v nx] (await p)] [(f v) nx])))
  ;; the sources are captured one by one and the initial state is a marker,
  ;; so a computation re-run with the same sources adopts the sequence
  ([f a b]
   (let [pa (seq-source a) pb (seq-source b)]
     (aseq [ps ::start]
           (let [[pa pb] (if (identical? ::start ps) [pa pb] ps)]
             (when-let [[va na] (await pa)]
               (when-let [[vb nb] (await pb)]
                 [(f va vb) [na nb]]))))))
  ([f src src2 & srcs]
   (let [ps (mapv seq-source (list* src src2 srcs))
         n (count ps)]
     (aseq [ps ps]
           (loop [i 0 vs [] nxs []]
             (if (< i n)
               (when-let [[v nx] (await (nth ps i))]
                 (recur (inc i) (conj vs v) (conj nxs nx)))
               [(apply f vs) nxs]))))))

(defn filter
  "The elements for which `(pred v)` is truthy. `(filter pred)`: the Stage."
  ([pred] (stage nil (fn [s x] (if (pred x) [s :one x false] [s :none nil false])) no-flush))
  ([pred src]
   (aseq [p (seq-source src)]
         (loop [p p]
           (when-let [[v nx] (await p)]
             (if (pred v) [v nx] (recur nx)))))))

(defn keep
  "The non-nil values of `(f v)`. `(keep f)`: the Stage."
  ([f] (stage nil (fn [s x] (let [v (f x)] (if (nil? v) [s :none nil false] [s :one v false]))) no-flush))
  ([f src]
   (aseq [p (seq-source src)]
         (loop [p p]
           (when-let [[v nx] (await p)]
             (let [x (f v)] (if (some? x) [x nx] (recur nx))))))))

(defn- concat-1 [f src]
  (let [p0 (seq-source src)]
    (aseq [st ::start]
          (let [[buf p] (if (identical? ::start st) [nil p0] st)]
            (loop [buf buf p p]
              (if-let [s (seq buf)]
                [(first s) [(rest s) p]]
                (when-let [[v nx] (await p)]
                  (recur (f v) nx))))))))

(defn mapcat
  "The concatenation of the collections `(f a b …)` over the elements of
   the sources in lockstep (see `map`). `(mapcat f)`: the Stage."
  ([f] (stage nil (fn [s x] [s :many (f x) false]) no-flush))
  ([f src] (concat-1 f src))
  ([f src & srcs] (concat-1 identity (apply map f src srcs))))

(defn take
  "The first `n` elements; `(take 0 src)` never reads `src`. `(take n)`: the
   Stage, which stops on its `n`th input (on its first for 0)."
  ([n] (stage n (fn [n x] (let [nn (dec n)] [nn (if (pos? n) :one :none) x (not (pos? nn))])) no-flush))
  ([n src]
   (let [p0 (seq-source src)]
     (aseq [st ::start]
           (let [[n p] (if (identical? ::start st) [n p0] st)]
             (when (pos? n)
               (when-let [[v nx] (await p)] [v [(dec n) nx]])))))))

(defn drop
  "All but the first `n` elements. `(drop n)`: the Stage."
  ([n] (stage n (fn [n x] (if (pos? n) [(dec n) :none nil false] [n :one x false])) no-flush))
  ([n src]
   (let [p0 (seq-source src)]
     (aseq [st ::start]
           (let [[n p] (if (identical? ::start st) [n p0] st)]
             (loop [n n p p]
               (when-let [[v nx] (await p)]
                 (if (pos? n) (recur (dec n) nx) [v [0 nx]]))))))))

(defn take-while
  "The elements up to the first for which `(pred v)` is falsy.
   `(take-while pred)`: the Stage."
  ([pred] (stage nil (fn [s x] (if (pred x) [s :one x false] [s :none nil true])) no-flush))
  ([pred src]
   (aseq [p (seq-source src)]
         (when-let [[v nx] (await p)]
           (when (pred v) [v nx])))))

(defn partition-all
  "Vectors of `n` consecutive elements; the last may be shorter.
   `(partition-all n)`: the Stage."
  ([n] (stage [] (fn [acc x] (let [acc (conj acc x)] (if (= n (count acc)) [[] :one acc false] [acc :none nil false])))
              (fn [acc] (if (seq acc) [:one acc] [:none nil]))))
  ([n src]
   (aseq [p (seq-source src)]
         (when p
           (loop [p p acc []]
             (if (= n (count acc))
               [acc p]
               (if-let [[v nx] (await p)]
                 (recur nx (conj acc v))
                 (when (seq acc) [acc nil]))))))))

(defn dedupe
  "The elements that differ from their predecessor. `(dedupe)`: the Stage."
  ([] (stage none (fn [prev x] (if (= prev x) [prev :none nil false] [x :one x false])) no-flush))
  ([src]
   (let [p0 (seq-source src)]
     (aseq [st ::start]
           (let [[prev p] (if (identical? ::start st) [none p0] st)]
             (loop [p p]
               (when-let [[v nx] (await p)]
                 (if (and (not (identical? none prev)) (= v prev)) (recur nx) [v [v nx]]))))))))

(defn reductions
  "The intermediate values of reducing `src` with `f`, as Clojure's
   `reductions`: `init` (read without demanding `src`), or the first element,
   then `(f acc v)` per element. An empty `src` without `init` gives `(f)`. A
   `reduced` accumulator is the last element, unwrapped."
  ([f src]
   (let [p0 (seq-source src)]
     (aseq [st ::start]
           (let [[phase acc p] (if (identical? ::start st) [::first nil p0] st)]
             (case phase
               ::first (if-let [[v nx] (await p)]
                         (if (reduced? v) [@v [::done]] [v [::step v nx]])
                         [(f) [::done]])
               ::step (when-let [[v nx] (await p)]
                        (let [acc (f acc v)]
                          (if (reduced? acc) [@acc [::done]] [acc [::step acc nx]])))
               ::done nil)))))
  ([f init src]
   (let [p0 (seq-source src)]
     (aseq [st ::start]
           (let [[phase acc p] (if (identical? ::start st) [::init init p0] st)]
             (case phase
               ::init (if (reduced? acc) [@acc [::done]] [acc [::step acc p]])
               ::step (when-let [[v nx] (await p)]
                        (let [acc (f acc v)]
                          (if (reduced? acc) [@acc [::done]] [acc [::step acc nx]])))
               ::done nil))))))

(defn concat
  "The elements of each source in turn."
  [& srcs]
  (aseq [ps (seq (mapv seq-source srcs))]
        (loop [ps ps]
          (when ps
            (if-let [[v nx] (await (first ps))]
              [v (cons nx (next ps))]
              (recur (next ps)))))))

(defn- tagged
  "`[[i v] next]` per element of `src`, then `[[i end] nil]` once."
  [i src]
  (aseq [p src]
        (when p
          (if-let [[v nx] (await p)]
            [[i v] nx]
            [[i end] nil]))))

(defn merge
  "The elements of all sources in the order they become ready (by
   readiness, `await-any`); ends when every source has ended."
  [& srcs]
  (aseq [ps (vec (map-indexed (fn [i src] (tagged i (seq-source src))) srcs))]
        (loop [ps ps]
          (let [live (vec (keep-indexed (fn [i p] (when p i)) ps))]
            (when (seq live)
              (let [[[i v] nx] (await-any (mapv ps live))]
                (if (identical? end v)
                  (recur (assoc ps i nil))
                  [v (assoc ps i nx)])))))))

(defn latest
  "Each read yields the newest element available: it waits for one, then
   skips over the elements that are already realized (a sliding window of
   one, for readers that only need the current state). A failed position is
   left for the next read."
  [src]
  (aseq [p (seq-source src)]
        (when p
          (when-let [[v nx] (await p)]
            (loop [v v nx nx]
              (if (engine/ready? nx)
                (let [r (try (await nx) (catch #?(:clj Throwable :cljs :default) _ none))]
                  (if (and r (not (identical? none r))) (recur (nth r 0) (nth r 1)) [v nx]))
                [v nx]))))))

(defn take-latest
  "Each read yields a vector of the newest available elements, at most `n`:
   it waits for one, then takes what is already realized (a sliding window
   of `n`). A failed position is left for the next read."
  [n src]
  (aseq [p (seq-source src)]
        (when p
          (when-let [[v nx] (await p)]
            (loop [acc [v] nx nx]
              (if (engine/ready? nx)
                (let [r (try (await nx) (catch #?(:clj Throwable :cljs :default) _ none))]
                  (if (and r (not (identical? none r)))
                    (recur (let [acc (conj acc (nth r 0))] (if (> (count acc) n) (subvec acc 1) acc)) (nth r 1))
                    [acc nx]))
                [acc nx]))))))

(defn reduce
  "A computation of reducing the elements of `src` with `f`, as Clojure's
   `reduce`: from `init`, or from the first element (`(f)` when there is
   none); a `reduced` accumulator ends it, unwrapped."
  ([f src]
   (let [src (seq-source src)]
     (spin (if-let [[v nx] (await src)]
             (loop [acc v p nx]
               (if-let [[v nx] (await p)]
                 (let [acc (f acc v)] (if (reduced? acc) @acc (recur acc nx)))
                 acc))
             (f)))))
  ([f init src]
   (let [src (seq-source src)]
     (spin (loop [acc init p src]
             (if-let [[v nx] (await p)]
               (let [acc (f acc v)] (if (reduced? acc) @acc (recur acc nx)))
               acc))))))

;; ---------------------------------------------------------------------------
;; The staged driver: `sequence`, `transduce`, `into` with a Stage.
;;
;; Its state is a value {:states [s0 …] :stack [[i outs] …] :src p
;; :phase k :acc a}: `outs` still to be fed into stage i (i = n: emitted, or
;; reduced into `acc` by the terminal `f`); `src` nil once the source ended or
;; was cut off; `phase` nil while reading the source, then the next stage to
;; complete (n: done). A stop (`reduced`) at stage i drops the source and the
;; remainders at stages <= i; those above are still delivered. Completion
;; runs once per stage, first to last, each flush passing through the later
;; stages; a stop during a flush cuts the rest of that flush.

(defn- staged [descs src acc]
  {:states (mapv :init descs) :stack [] :src src :phase nil :acc acc})

(defn- cut [st i]
  (assoc st :stack (filterv (fn [[j _]] (> j i)) (:stack st)) :src nil :phase (or (:phase st) 0)))

(defn- drive
  "Runs the pure part of the driver until it emits an element
   ([:emit x st]), needs the source's next element ([:need st]) or ends
   ([:end st]). With a terminal `f`, emitted values are reduced into :acc."
  [descs f st]
  (let [n (count descs)]
    (loop [st st]
      (let [stack (:stack st)]
        (if-let [[i outs] (peek stack)]
          (if-let [s (seq outs)]
            (let [x (first s)
                  st (assoc st :stack (conj (pop stack) [i (rest s)]))]
              (if (== i n)
                (if f
                  (let [acc (f (:acc st) x)]
                    (if (reduced? acc)
                      (recur (cut (assoc st :acc @acc) n))
                      (recur (assoc st :acc acc))))
                  [:emit x st])
                (let [{:keys [step]} (nth descs i)
                      [s' tag out stop?] (step (nth (:states st) i) x)
                      st (cond-> (assoc-in st [:states i] s')
                           (not= tag :none) (update :stack conj [(inc i) (if (= tag :one) (list out) (expansion out))]))]
                  (recur (if stop? (cut st i) st)))))
            (recur (assoc st :stack (pop stack))))
          (let [k (:phase st)]
            (cond
              (nil? k) [:need st]
              (< k n) (let [[tag out] ((:complete (nth descs k)) (nth (:states st) k))]
                        ;; a completed stage's state is dropped: its tails need not retain it
                        (recur (cond-> (assoc st :phase (inc k) :states (assoc (:states st) k nil))
                                 (not= tag :none) (assoc :stack [[(inc k) (if (= tag :one) (list out) (expansion out))]]))))
              :else [:end st])))))))

(defn- fed [st v nx]
  (assoc st :stack [[0 (list v)]] :src nx))

(defn- source-ended [st]
  (assoc st :src nil :phase 0))

(defn sequence
  "The position of `src` (`(sequence src)`), or of its elements transformed
   by the Stage `xf` (`sp/map`, `sp/filter`, … with one argument, composed
   with `sp/comp`), one element per read: an expansion is consumed lazily,
   one item at a time."
  ([src] (seq-source src))
  ([xf src]
   (let [descs (stage-descs xf)
         p0 (seq-source src)]
     (aseq [st ::start]
           (loop [st (if (identical? ::start st) (staged descs p0 nil) st)]
             (let [r (drive descs nil st)]
               (case (nth r 0)
                 :emit [(nth r 1) (nth r 2)]
                 :end nil
                 :need (let [st (nth r 1)]
                         (if-let [[v nx] (await (:src st))]
                           (recur (fed st v nx))
                           (recur (source-ended st)))))))))))

(defn transduce
  "A computation of reducing `src` through the Stage `xf` with `f`, as
   Clojure's `transduce`: from `init` or `(f)`; a `reduced` from `f` stops
   reading, the stages still complete, then `(f acc)`. `f` must be pure."
  ([xf f src] (transduce xf f ::init src))
  ([xf f init src]
   (let [descs (stage-descs xf)
         p0 (seq-source src)]
     ;; (f) supplies the init of the 3-arity inside the fold, after admission
     (spin (loop [st (staged descs p0 (if (identical? ::init init) (f) init))]
             (let [r (drive descs f st)]
               (case (nth r 0)
                 :end (f (:acc (nth r 1)))
                 :need (let [st (nth r 1)]
                         (if-let [[v nx] (await (:src st))]
                           (recur (fed st v nx))
                           (recur (source-ended st)))))))))))

(defn into
  "A computation of `to` with every element of `src` added (`conj`), or
   every element transformed by the Stage `xf`."
  ([to src]
   (let [src (seq-source src)]
     (spin (loop [acc to p src]          ; persistent: a re-entered run resumes with it
             (if-let [[v nx] (await p)]
               (recur (conj acc v) nx)
               acc)))))
  ([to xf src] (transduce xf conj to src)))
