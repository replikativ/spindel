(ns ^:ansatz/lean spindel.kernel-replay-test
  "Kernel-replay certificates: the compiled model agrees with its kernel definition on recorded
  engine traces (ansatz gap 28, `notes/ansatz-fixes.md`).

  The oracle runs the *compiled* `world-step` (ansatz codegen of every `a/defn`). Here every step
  the oracle takes while replaying the recorded single-world samples (`test/spindel/oracle/
  log-sample-*.edn`, replayed with no divergence and no re-sync) is restated as a closed kernel
  theorem `world-step W it = Outcome.mk W' accepted`, proved by `rfl`: the kernel evaluates its own
  definition of `world-step` on the encoded input and must reach exactly the compiled output. Each
  sample's last world also gets `inv W = true` by `rfl` (the compiled `inv` against the kernel's).

  Worlds whose printed form exceeds `max-chars` are left out: the kernel's time grows faster than
  linearly in the world's size (about 0.15 s for a step below 6k characters, 4 s at 11k, 27 s at
  31k on this host), and an `a/defn` of a world literal beyond about 15k characters exceeds the
  JVM's method size when ansatz compiles it. Measured 2026-12-01: 1,125 steps of 53 samples, 43
  distinct items, about 160 s at load 13.

  Values are encoded from the kernel signature (`enc`): a structure by its constructor's field
  types, an inductive by the constructor index the compiled code carries."
  (:require [ansatz.core :as a]
            [ansatz.surface.pp :as pp]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is]]
            [spindel.oracle :as o]
            [spindel.top]))

(def max-chars 6000)

(defn- env [] @a/ansatz-env)
(defn- lookup [n] (.lookup ^ansatz.kernel.Env (env) (ansatz.kernel.Name/fromString (str n))))

(defn- strip [t]
  (let [t (str/trim t)]
    (if (and (str/starts-with? t "(") (str/ends-with? t ")")) (recur (subs t 1 (dec (count t)))) t)))

(defn- split-arrows
  "The parameter types of a non-dependent arrow type, then its result type."
  [t]
  (loop [cs (seq t) depth 0 cur [] out []]
    (if (empty? cs)
      (mapv strip (conj out (apply str cur)))
      (let [c (first cs)]
        (cond (= c \() (recur (rest cs) (inc depth) (conj cur c) out)
              (= c \)) (recur (rest cs) (dec depth) (conj cur c) out)
              (and (zero? depth) (= c \u2192)) (recur (rest cs) depth [] (conj out (apply str cur)))
              :else (recur (rest cs) depth (conj cur c) out))))))

(def ^:private arg-types (memoize (fn [ctor] (vec (butlast (split-arrows (pp/pp (env) (.type (lookup ctor)))))))))
(def ^:private ind-ctors (memoize (fn [ind] (mapv str (.ctors (lookup ind))))))

(defn enc
  "The kernel term of the compiled value `v` of kernel type `t` (a printed type)."
  [t v]
  (let [t (strip t)
        [head arg] (str/split t #" " 2)]
    (cond
      (= t "Nat") (do (assert (integer? v) [t v]) v)
      (= t "Bool") (do (assert (boolean? v) [t v]) (if v 'true 'false))
      (= head "List") (reduce (fn [tail e] (list 'List.cons '_ (enc arg e) tail)) '(List.nil _) (reverse v))
      (get @a/structure-registry t)
      (let [fields (:fields (get @a/structure-registry t))
            ctor (str t ".mk")]
        (cons (symbol ctor) (map (fn [ft f] (enc ft (get v (keyword f)))) (arg-types ctor) fields)))
      :else
      (let [[tag & args] (if (vector? v) v [v])
            c ((ind-ctors t) tag)]
        (cons (symbol c) (map enc (arg-types c) args))))))

(defn samples
  "The recorded single-world samples, in name order."
  []
  (->> (file-seq (io/file "test/spindel/oracle"))
       (map #(.getName ^java.io.File %))
       (filter #(re-matches #"log-sample-\d+[a-z]?(-w)?\.edn" %))
       sort))

(defn steps
  "The oracle's model steps on sample `f`, [w it out], when it replays with no divergence and no
  re-sync; nil otherwise."
  [f]
  (let [acc (atom [])
        cs (fn [w it] (let [out (o/step-checked w it)] (swap! acc conj [w it out]) out))
        r (o/replay (o/read-log (str "test/spindel/oracle/" f)) :checked-step cs)]
    (when (and (zero? (:n-divergences r)) (zero? (:resyncs r))) @acc)))

(defn- small? [w] (< (count (pr-str w)) max-chars))

(defn certificate-forms
  "One `a/defn` per distinct world and one `rfl` theorem per step of sample `f`, and `inv` of its
  last kept world."
  [f]
  (let [tag (str/replace (subs f (count "log-sample-") (- (count f) 4)) #"[^a-z0-9]" "")
        kept (filterv (fn [[w _ out]] (and (small? w) (small? (:world out)))) (steps f))
        names (atom {})
        forms (atom [])
        world (fn [w]
                (or (@names w)
                    (let [n (symbol (str "kr-" tag "-w" (count @names)))]
                      (swap! names assoc w n)
                      (swap! forms conj `(a/defn ~n [] ~'World ~(enc "World" w)))
                      n)))]
    (doseq [[i [w it out]] (map-indexed vector kept)]
      (let [wn (world w) on (world (:world out))]
        (swap! forms conj `(a/theorem ~(symbol (str "kr-" tag "-step" i)) []
                             (~'= (~'world-step ~wn ~(enc "Item" it)) (~'Outcome.mk ~on ~(if (:accepted out) 'true 'false)))
                             (~'rfl)))))
    (when-let [[_ _ out] (peek kept)]
      (swap! forms conj `(a/theorem ~(symbol (str "kr-" tag "-inv")) [] (~'= (~'inv ~(world (:world out))) ~'true) (~'rfl))))
    {:sample f :steps (count kept) :items (set (map (comp first second) kept)) :forms @forms}))

(defonce ^:private summary (atom nil))

(defmacro certify-samples []
  (let [cs (mapv certificate-forms (samples))]
    (reset! summary {:samples (count (filter #(pos? (:steps %)) cs))
                     :steps (reduce + (map :steps cs))
                     :items (count (reduce into #{} (map :items cs)))
                     :theorems (vec (for [c cs, f (:forms c) :when (= 'ansatz.core/theorem (first f))] (second f)))})
    `(do ~@(mapcat :forms cs))))

(certify-samples)

(deftest kernel-agrees-with-compiled-model
  (let [{:keys [samples steps items theorems]} @summary]
    (is (<= 50 samples) "samples replayed in lockstep")
    (is (<= 1000 steps) "steps certified")
    (is (<= 40 items) "distinct item kinds")
    (doseq [t theorems]
      (is (some? (lookup t)) (str t)))))
