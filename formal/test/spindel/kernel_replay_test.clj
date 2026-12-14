(ns ^:ansatz/lean spindel.kernel-replay-test
  "Kernel-replay certificates: the compiled model agrees with its kernel definition on recorded
  engine traces (ansatz gap 28, `notes/ansatz-fixes.md`).

  The oracle runs the *compiled* `world-step` (ansatz codegen of every `a/defn`). Here every step
  the oracle takes while replaying the recorded single-world samples (`test/spindel/oracle/
  log-sample-*.edn`, replayed with no divergence and no re-sync) is restated as a closed kernel
  theorem `world-step W it = Outcome.mk W' accepted`, proved by `rfl`: the kernel evaluates its own
  definition of `world-step` on the encoded input and must reach exactly the compiled output. The
  last kept world of each sample (the output of its last certified step) also gets `inv W = true` by
  `rfl` (the compiled `inv` against the kernel's). `certificate-discriminates` checks that a perturbed
  output world fails `rfl`.

  Worlds whose printed form exceeds `max-chars` are left out: the kernel's time grows faster than
  linearly in the world's size (about 0.15 s for a step below 6k characters, 4 s at 11k, 27 s at
  31k on this host), and an `a/defn` of a world literal beyond about 15k characters exceeds the
  JVM's method size when ansatz compiles it. Measured 2026-12-01 (with T27 an `Item`, its replay
  goes through `checked-step`): 1,133 steps of 54 samples, 44 of the 52 `Item` kinds, including the
  three `rerun` steps of samples 85, 86 and 87 (87's is refused after a release). Never certified, because no sample has a
  small enough world with them: `never-certified` (C0 `close`, the cross-world `fire`,
  the owned-fork `own`, `owned-done` and `drain`). In a single-world sample `inherit` (a derived
  world's first state, applied before its log, `spindel.oracle/inherit`) is no recorded step.

  The router families (`log-sample-router.edn`: eof, scope, release, fork, unborn, activate) are
  replayed the same way, every world of a family (`router-steps`); they certify `router-create`,
  `router-create-top`, `router-sub`, `router-serve` and `router-stage`, and three kinds no
  single-world sample reaches: C0's `append` (the worker appending to a topic stream), and the
  instances' first commit, T28 `retire-local` and the `inherit` that follows it there. No sample has a `router-sealed` (a `pub` queued
  behind a seal) and none journals `router-ev`, so both stay in `never-certified`.

  Values are encoded from the kernel signature (`enc`): a structure by its constructor's field
  types, an inductive by the constructor index the compiled code carries."
  (:require [ansatz.core :as a]
            [ansatz.surface.pp :as pp]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [spindel.oracle :as o]
            [spindel.trust :as trust]
            ;; the model constants the certificates use: World, Item and Outcome, world-step, inv
            [spindel.state]
            [spindel.step]
            [spindel.engine]
            [spindel.top]
            ;; the lexical family (`family-lexical-raw`, `Cell`, `LexicalItem`)
            [spindel.layer2.sys]))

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

(def ^:private ctor-binders
  "The binder names of constructor `ctor`'s type, outermost first: a structure's field names, as the
  kernel has them."
  (memoize (fn [ctor]
             (loop [^ansatz.kernel.Expr e (.type (lookup ctor)) out []]
               (if (= 5 (int (.tag e))) (recur (.o2 e) (conj out (str (.o0 e)))) out)))))
(def ^:private ind-ctors (memoize (fn [ind] (mapv str (.ctors (lookup ind))))))

(defn enc
  "The kernel term of the compiled value `v` of kernel type `t` (a printed type)."
  [t v]
  (let [t (strip t)
        [head arg] (str/split t #" " 2)]
    (cond
      (= t "Nat") (do (assert (integer? v) [t v]) v)
      (= t "Bool") (do (assert (boolean? v) [t v]) (if v 'true 'false))
      ;; the compiled code represents an empty list as nil as well as ()
      (= head "List") (do (assert (or (nil? v) (sequential? v)) [t v])
                          (reduce (fn [tail e] (list 'List.cons '_ (enc arg e) tail)) '(List.nil _) (reverse v)))
      (get @a/structure-registry t)
      (let [fields (mapv str (:fields (get @a/structure-registry t)))
            ctor (str t ".mk")
            types (arg-types ctor)
            names (ctor-binders ctor)]
        ;; the registry, the constructor's arity and its binder names agree, and every field is present:
        ;; a missing key is an error, never an empty list
        (assert (= (count fields) (count types) (count names)) [t fields names])
        (assert (= fields names) [t fields names])
        (cons (symbol ctor) (map (fn [ft f] (let [k (keyword f)]
                                              (assert (contains? v k) [t f v])
                                              (enc ft (get v k))))
                                 types names)))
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

(defn router-steps
  "The oracle's model steps on each family of the router samples (`log-sample-router.edn`), name -> [w it out]
  over all its worlds, when every world replays strictly (as `oracle_test`'s `router-samples-replay-strictly`)
  with no divergence and no re-sync; nil steps otherwise."
  []
  (into (sorted-map)
        (for [[nm {:keys [spec]}] (:samples (o/read-log "test/spindel/oracle/log-sample-router.edn"))]
          (let [acc (atom [])
                cs (fn [w it] (let [out (o/step-checked w it)] (swap! acc conj [w it out]) out))
                fam (o/replay-family spec :strict? true :logged-only? true :checked-step cs)]
            [nm (when (every? (fn [[_ {:keys [res]}]] (and (zero? (:n-divergences res)) (zero? (:resyncs res)))) fam)
                  @acc)]))))

(defn- small? [w] (< (count (pr-str w)) max-chars))

(defn- sample-tag [f] (str/replace (subs f (count "log-sample-") (- (count f) 4)) #"[^a-z0-9]" ""))

(defn certificate-forms
  "One `a/defn` per distinct world and one `rfl` theorem per step of `all-steps` (a sample's, named `tag`),
  and `inv` of its last kept world."
  [tag all-steps]
  (let [kept (filterv (fn [[w _ out]] (and (small? w) (small? (:world out)))) all-steps)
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
    {:sample tag :steps (count kept) :items (set (map (comp first second) kept)) :forms @forms}))

(defonce ^:private summary (atom nil))

(def never-certified
  "The `Item` kinds no certified step has (see the namespace docstring)."
  #{"Item.close" "Item.drain" "Item.fire" "Item.own" "Item.owned-done" "Item.router-sealed" "Item.router-ev"
    ;; the one-argument `[:finally-enter r]` of archived logs: the engine logs a region's entry as the lexical
    ;; `[:finally-enter r region]` since 2405952d (certified below as `LexicalItem.register`)
    "Item.finally-enter"})

(defmacro certify-samples []
  (let [cs (into (mapv (fn [f] (certificate-forms (sample-tag f) (steps f))) (samples))
                 (map (fn [[nm st]] (certificate-forms (str "router" (name nm)) st)) (router-steps)))]
    (reset! summary {:samples (count (filter #(pos? (:steps %)) cs))
                     :steps (reduce + (map :steps cs))
                     :items (count (reduce into #{} (map :items cs)))
                     :item-set (reduce into #{} (map :items cs))
                     :first-step (some (fn [f] (first (filterv (fn [[w _ out]] (and (small? w) (small? (:world out))))
                                                               (or (steps f) []))))
                                       (samples))
                     :theorems (vec (for [c cs, f (:forms c) :when (= 'ansatz.core/theorem (first f))] (second f)))})
    `(do ~@(mapcat :forms cs))))

;; Kernel-check every constructor of the mailbox extension, including
;; admission refusal, parked siblings and an immediate rendezvous.
(defmacro certify-mail []
  (let [step (fn [w it]
               (let [out (o/step-checked w it)]
                 (assert (:accepted out) it)
                 (:world out)))
        base (reduce step spindel.state/empty-world
                     [[(o/ctor-idx :create-source-top) 2 spindel.state/sk-mailbox 1 3]
                      [(o/ctor-idx :spawn-top) 2 7 4 [] false]
                      [(o/ctor-idx :schedule) 5]])
        parked (step base [:select 5 [[:put 3 99] [:take 3]] 8 7 nil])
        peer (reduce step parked [[(o/ctor-idx :spawn-top) 2 7 10 [] false]
                                  [(o/ctor-idx :schedule) 11]])
        cases [[base [:mailbox-post 3 8] false]
               [base [:put 5 [[:put 3 0]] 8 7] true]
               [base [:select 5 [[:put 3 99] [:take 3]] 8 7 nil] true]
               [parked [:mailbox-post 3 8] true]
               [parked [:mailbox-close 3] true]
               [peer [:mailbox-take 11 [[:take 3]] 9 13] true]
               [peer [:select 11 [[:take 3]] 9 13 0] true]
               [peer [:select 11 [[:take 3]] 9 13 1] false]]]
    `(do ~@(for [[i [w it accepted]] (map-indexed vector cases)
                 :let [out (o/step-checked w it)]]
             (do (assert (= accepted (:accepted out)) it)
                 `(a/theorem ~(symbol (str "kr-mail-" i)) []
                    (~'= (~'mail-step ~(enc "World" w) ~(enc "MailItem" (o/mail-item it)))
                         (~'Outcome.mk ~(enc "World" (:world out)) ~(if accepted 'true 'false)))
                    (~'rfl)))))))

(defmacro certify-credit []
  (let [step (fn [w it]
               (let [out (o/step-checked w it)]
                 (assert (:accepted out) it)
                 (:world out)))
        base (reduce step spindel.state/empty-world
                     [[(o/ctor-idx :create-source-top) 2 spindel.state/sk-stream 1 3]
                      [(o/ctor-idx :spawn-top) 2 7 5 [] false]
                      [(o/ctor-idx :schedule) 6]])
        full (step base [:credit-append 3 9 8])
        parked (step full [:append-park 6 3 10 11 9])
        cases [[base [:credit-append 3 9 8] true]
               [full [:credit-append 3 10 9] false]
               [full [:append-park 6 3 10 11 9] true]
               [parked [:stream-read 3 4 1 [[10 11]]] true]
               [parked [:stream-read 3 8 1 [[10 11]]] false]
               [parked [:stream-read 3 4 1 []] false]
               [parked [:stream-read 3 4 1 [[99 11]]] false]]]
    `(do ~@(for [[i [w it accepted]] (map-indexed vector cases)
                 :let [out (o/step-checked w it)]]
             (do (assert (= accepted (:accepted out)) it)
                 `(a/theorem ~(symbol (str "kr-credit-" i)) []
                    (~'= (~'credit-step ~(enc "World" w) ~(enc "StreamItem" (o/stream-item it)))
                         (~'Outcome.mk ~(enc "World" (:world out)) ~(if accepted 'true 'false)))
                    (~'rfl)))))))

(certify-credit)
(certify-mail)
(certify-samples)

(deftest kernel-agrees-with-compiled-model
  (let [{:keys [samples steps items item-set theorems]} @summary
        kinds (ind-ctors "Item")]
    (is (<= 50 samples) "samples replayed in lockstep")
    (is (<= 1000 steps) "steps certified")
    (is (<= 40 items) "distinct item kinds")
    (is (= never-certified (set (remove (set (map kinds (map #(if (vector? %) (first %) %) item-set))) kinds)))
        "the item kinds no certificate covers")
    (doseq [t theorems]
      (is (some? (lookup t)) (str t)))))

;; ---------------------------------------------------------------------------
;; The lexical family (finally regions, finalizers, cleanup waits: `spindel.layer2.sys/family-lexical-raw`).
;; The oracle steps these items outside `world-step` (`o/*lexical-steps*`): each is restated as
;; `family-lexical-raw cells k it = Outcome.mk W' accepted` by `rfl`, `cells` the oracle's family of the step (every
;; world id a cell of the step's world, owned as the item's owner path says).

(defn lexical-steps
  "The lexical-family steps of sample `f` (`o/*lexical-steps*`) when it replays with no divergence and no
  re-sync; nil otherwise."
  [f]
  (let [acc (atom [])
        r (binding [o/*lexical-steps* acc] (o/replay (o/read-log (str "test/spindel/oracle/" f))))]
    (when (and (zero? (:n-divergences r)) (zero? (:resyncs r))) @acc)))

(def ^:private cell-fields
  ["world" "live" "parent" "owner" "dormant" "unborn" "pending" "kids" "complete" "joins" "norm" "sealed" "rpend"
   "rworld" "mergeable" "used"])

(defn- cell-term
  "The oracle's cell of world `wn` owned by `owner` (`map->Cell` with :world :owner :unborn :rpend; a field it
  leaves out is false, 0 or empty, `rworld` the world itself)."
  [wn owner]
  (assert (= cell-fields (mapv str (:fields (get @a/structure-registry "Cell")))) "Cell's fields")
  (list 'Cell.mk wn 'false 0 owner '(List.nil _) 'false 0 '(List.nil _) 'false '(List.nil _) '(List.nil _)
        'false 'false wn 'false 'false))

(defn lexical-certificate-forms
  "Per kept lexical step of sample `f`: its worlds, its `cells` and the `rfl` theorem."
  [f]
  (let [tag (str/replace (subs f (count "log-sample-") (- (count f) 4)) #"[^a-z0-9]" "")
        kept (filterv (fn [{:keys [w out]}] (and (small? w) (small? (:world out)))) (lexical-steps f))
        names (atom {})
        forms (atom [])
        world (fn [w]
                (or (@names w)
                    (let [n (symbol (str "krl-" tag "-w" (count @names)))]
                      (swap! names assoc w n)
                      (swap! forms conj `(a/defn ~n [] ~'World ~(enc "World" w)))
                      n)))]
    (doseq [[i {:keys [w owners world-id item out]}] (map-indexed vector kept)]
      (let [wn (world w) on (world (:world out))
            cn (symbol (str "krl-" tag "-cells" i))]
        (swap! forms conj `(a/defn ~cn [~'id :- ~'Nat] ~'Cell
                             ~(reduce (fn [else [id owner]] (list 'if (list 'Nat.beq 'id id) (cell-term wn owner) else))
                                      (cell-term wn 0) (sort-by key owners))))
        (swap! forms conj `(a/theorem ~(symbol (str "krl-" tag "-step" i)) []
                             (~'= (~'family-lexical-raw ~cn ~world-id ~(enc "LexicalItem" item))
                              (~'Outcome.mk ~on ~(if (:accepted out) 'true 'false)))
                             (~'rfl)))))
    {:sample f :steps (count kept) :kinds (set (map (comp first :item) kept)) :forms @forms}))

(defn lexical-samples
  "The single-world samples, and the two single-world Z#66 samples: the only ones whose regions wait for a
  finalization and deliver its cleanup (`LexicalItem.wait`, `LexicalItem.deliver`)."
  []
  (concat (samples) ["log-sample-z66-w.edn" "log-sample-z66-operations.edn"]))

(defonce ^:private lexical-summary (atom nil))

(defmacro certify-lexical []
  (let [cs (mapv lexical-certificate-forms (lexical-samples))]
    (reset! lexical-summary {:steps (reduce + (map :steps cs))
                             :kinds (reduce into #{} (map :kinds cs))
                             :theorems (vec (for [c cs, f (:forms c) :when (= 'ansatz.core/theorem (first f))] (second f)))})
    `(do ~@(mapcat :forms cs))))

(certify-lexical)

(def lexical-never-certified
  "The `LexicalItem` kinds no certified lexical step has."
  #{})

(deftest kernel-agrees-on-lexical-steps
  (let [{:keys [steps kinds theorems]} @lexical-summary
        all (ind-ctors "LexicalItem")]
    (is (pos? steps) "lexical steps certified")
    (is (= lexical-never-certified (set (remove (set (map all kinds)) all))) "the lexical kinds no certificate covers")
    (doseq [t theorems]
      (is (some? (lookup t)) (str t)))))

(deftest certificate-discriminates
  (testing "a perturbed output world (allocator + 1) fails `rfl`: the certificates are not vacuous"
    (let [[w it out] (:first-step @summary)
          bad (update (:world out) :next-id inc)
          forms [`(a/defn ~'kr-neg-w0 [] ~'World ~(enc "World" w))
                 `(a/defn ~'kr-neg-w1 [] ~'World ~(enc "World" bad))
                 `(a/theorem ~'kr-neg-step []
                    (~'= (~'world-step ~'kr-neg-w0 ~(enc "Item" it)) (~'Outcome.mk ~'kr-neg-w1 ~(if (:accepted out) 'true 'false)))
                    (~'rfl))]
          ev (fn [f] (binding [*ns* (the-ns 'spindel.kernel-replay-test)] (eval f)))]
      (is (some? w))
      (ev (forms 0))
      (ev (forms 1))
      (is (thrown? Throwable (ev (forms 2))))
      (is (nil? (lookup 'kr-neg-step))))))

(deftest certificates-rest-on-no-extra-axiom
  (testing "the model and every certificate refer to no axiom but Lean's standard ones (and
            Init's own `lcProof` users): no certificate holds a `sorry`"
    (is (= trust/init-axiom-users (trust/axiom-users))))
  (testing "NEGATIVE: a positive certificate whose `rfl` is replaced by `sorry` fails that check"
    (let [[w it out] (:first-step @summary)
          ev (fn [f] (binding [*ns* (the-ns 'spindel.kernel-replay-test)] (eval f)))
          saved @a/ansatz-env]
      (is (some? w))
      (try
        (ev `(a/defn ~'kr-sorry-w0 [] ~'World ~(enc "World" w)))
        (ev `(a/defn ~'kr-sorry-w1 [] ~'World ~(enc "World" (:world out))))
        (ev `(a/theorem ~'kr-sorry-step []
               (~'= (~'world-step ~'kr-sorry-w0 ~(enc "Item" it)) (~'Outcome.mk ~'kr-sorry-w1 ~(if (:accepted out) 'true 'false)))
               (~'sorry)))
        (is (some? (lookup 'kr-sorry-step)))
        (is (= ["kr-sorry-step"] (get (trust/axiom-users) "sorryAx")))
        (is (not= trust/init-axiom-users (trust/axiom-users)))
        ;; the environment is persistent: drop the sorried certificate again, so that nothing
        ;; else in this JVM (spindel.trust-test in a full run) sees it
        (finally (reset! a/ansatz-env saved)))
      (is (nil? (lookup 'kr-sorry-step))))))
