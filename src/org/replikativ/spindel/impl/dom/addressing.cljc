(ns ^:no-doc org.replikativ.spindel.impl.dom.addressing
  "DOM element addresses (phase-d design §2.3-§2.4, A3).

  An element's address hashes its source location, its parent's address
  and its slot in the parent. The parent and slot reach an element in one
  of two ways:

  - Lexically: element macros bind the reserved locals `__dom-parent` and
    `__dom-slot` around each child form. A nested element macro reads them
    from its environment; they survive suspension (continuations close over
    them), and a computation created inside captures them as inputs.
  - Synchronously: a plain function component cannot see its caller's
    locals. The caller runs it under `call-with-context`; its root element
    reads `current`. The context is valid only on the calling thread and
    only until the call returns: it holds a lifetime token, never a run, so
    a binding frame conveyed to a future, a deferred callback or a child
    computation retains only a small dead record. Within one call, the
    repeated reads of one source location are counted: the first reads
    the context's slot, the n-th a sub-slot by n (`sub-slot`), so a
    component call that builds several roots of one call site
    (`(mapv card xs)`) places them by order. A read under `with-key` keys
    entered within the call reads a sub-slot by those keys: keyed
    computations and roots keep their places in any order. Element `:key`s are counted
    apart (their addresses are keyed already). Each call counts afresh,
    so reruns read the same contexts. A computation body run inside the
    call (a blocking host read) is another run: it reads no context.
    The lexical path has no counter: a continuation resumed in a fork
    would share it."
  (:require [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.hash :as h]
            #?(:clj [clojure.string :as str])
            #?(:clj [replikativ.logging :as log])))

;; ---------------------------------------------------------------------------
;; Known addresses (JavaScript)
;;
;; A rerun asks for the addresses of the previous one again, and a SHA-256
;; per element dominates an update there. Only what the name below tells apart
;; exactly is remembered: Clojure equality does not suffice, a list equals a
;; vector and hashes differently.

#?(:cljs
   (defn- exact-name
     "A string that names the hashed value `x` exactly, or nil when `x` holds
      anything but nil, strings, keywords, integers, booleans, UUIDs and
      vectors of these."
     [x]
     (cond
       (nil? x) "_"
       (string? x) (str "s" (.-length x) ":" x)
       (keyword? x) (let [q (namespace x) n (name x)]
                      (str "k" (if (nil? q) "" (str (.-length q))) ":" q (.-length n) ":" n))
       (number? x) (when (js/Number.isSafeInteger x) (str "n" x ";"))
       (boolean? x) (if x "t" "f")
       (uuid? x) (str "u" (.-uuid x) ";")
       (vector? x)
       (reduce (fn [acc e] (if-some [n (exact-name e)] (str acc n) (reduced nil)))
               (str "v" (count x) ":") x)
       :else nil)))

#?(:cljs (def ^:private ^:const generation-size 8192))
#?(:cljs (def ^:private young (volatile! (js/Map.))))
#?(:cljs (def ^:private old (volatile! (js/Map.))))

#?(:cljs
   (defn- remembered
     "`(make)`, or its earlier result for `name` (nil: not remembered). Holds at
      most two generations: a full one replaces the older, and a hit there
      carries over."
     [name make]
     (if (nil? name)
       (make)
       (let [hit (.get @young name)]
         (if (some? hit)
           hit
           (let [v (or (.get @old name) (make))]
             (when (>= (.-size @young) generation-size)
               (vreset! old @young)
               (vreset! young (js/Map.)))
             (.set @young name v)
             v))))))

(defn ^:no-doc element-address
  "The address of the element at source location `loc` (a map of :file
   :line :column) under `parent` (an address, nil at the root) in `slot`."
  [loc parent slot]
  (let [make #(keyword (str "el-" (h/content-hash [loc parent slot])))]
    #?(:clj (make)
       :cljs (remembered (when (and (= 3 (count loc)) (contains? loc :file) (contains? loc :line) (contains? loc :column))
                           (some->> (exact-name [(:file loc) (:line loc) (:column loc) parent slot]) (str "el")))
                         make))))

(defn ^:no-doc keyed-child-address
  "The address of a child keyed by `k` under `parent`: independent of its
   position."
  [parent k]
  (let [make #(keyword (str "keyed-" (h/content-hash [parent :keyed k])))]
    #?(:clj (make)
       :cljs (remembered (some->> (exact-name [parent k]) (str "keyed")) make))))

(defn ^:no-doc sub-slot
  "A slot under `slot` told apart by `x` (an item index, a read count):
   a string, compared by value where a computation captures it (a
   capture is compared by identity or as a scalar)."
  [slot x]
  (let [make #(str "slot-" (h/content-hash [slot x]))]
    #?(:clj (make)
       :cljs (remembered (some->> (exact-name [slot x]) (str "slot")) make))))

(defn ^:no-doc check-keys!
  "Throws unless the item keys `ks` of a keyed list are distinct and
   neither nil nor false: ::invalid-key, ::duplicate-key (ex-data :type).
   The keyed diff drops nil and false keys, and the commit keeps one item
   per key."
  [ks]
  (reduce (fn [seen k]
            (cond
              (or (nil? k) (false? k))
              (throw (ex-info "a keyed list item has a nil or false key" {:type ::invalid-key :key k}))
              (contains? seen k)
              (throw (ex-info "a keyed list has a duplicate key" {:type ::duplicate-key :key k}))
              :else (conj seen k)))
          #{} ks)
  nil)

;; ---------------------------------------------------------------------------
;; The synchronous context

(defrecord ^:no-doc Ctx [parent slot live run keys reads])
#?(:clj (doseq [v [#'->Ctx #'map->Ctx]] (alter-meta! v assoc :no-doc true)))

(def ^:no-doc ^:dynamic *context*
  "The synchronous context of a plain component call (a Ctx), or nil."
  nil)

(defn ^:no-doc call-with-context
  "Calls `(f)` with the synchronous context `parent`, `slot`: `current`
   returns them on this thread, in this run, until `f` returns. Each call
   starts its read counts afresh, so a rerun or a re-evaluation of the
   call reads the same contexts in the same order."
  [parent slot f]
  (let [live (volatile! #?(:clj (Thread/currentThread) :cljs true))
        reads (volatile! {})]
    (try (binding [*context* (->Ctx parent slot live (engine/run-id) (engine/active-keys) reads)] (f))
         (finally (vreset! live nil) (vreset! reads nil)))))

#?(:clj (def ^:private diagnose?
          "Development builds (assertions on) report a context read outside its call."
          *assert*))

#?(:clj (defonce ^:private diagnosed (atom #{})))

#?(:clj
   (defn- diagnose!
     "Logs ::uncaptured-context once per call site."
     [site]
     (when (and diagnose? (not (contains? @diagnosed site)))
       (swap! diagnosed conj site)
       (log/warn ::uncaptured-context
                 {:site site
                  :note "a context read outside its component call: create the computation with el/component"}))))

(defn- inner-keys
  "The `with-key` keys `ks` entered after `entry` (the keys at the call's
   entry), or nil for none."
  [entry ks]
  (let [e (count entry)]
    (cond (nil? ks) nil
          (and (<= e (count ks)) (or (zero? e) (= entry (subvec ks 0 e))))
          (when (< e (count ks)) (subvec ks e))
          :else ks)))

(defn ^:no-doc current
  "[parent slot] of the synchronous context, or [nil nil] at the root or
   when the context's call has returned or the read runs on another thread
   or in another run. `site` names the reading element (its source
   location); it is also the JVM diagnostic's; `k` is its `:key`, or nil.
   Within one call the reads of one site are counted, per the `with-key`
   keys `ks` entered within the call and `k`: the n-th (from 0) reads slot
   `(sub-slot slot [ks n])`, `slot` itself when `ks` is empty and `n` 0.
   So the roots of one call site built repeatedly by one component call,
   `(mapv card xs)`, are placed by their order, keyed ones by their keys,
   and a single unkeyed read keeps `slot`."
  ([] (current nil nil))
  ([site] (current site nil))
  ([site k]
   (let [c *context*]
     (if (nil? c)
       [nil nil]
       (let [o @(:live c)]
         (if (and (some? o) #?(:clj (identical? o (Thread/currentThread)) :cljs true)
                  (= (:run c) (engine/run-id)))
           (if (nil? site)
             [(:parent c) (:slot c)]
             (let [reads (:reads c)
                   ks (inner-keys (:keys c) (engine/active-keys))
                   at (if (or ks (some? k)) [site ks k] site)
                   n (get @reads at 0)
                   slot (:slot c)]
               (vswap! reads assoc at (inc n))
               [(:parent c) (if (and (nil? ks) (zero? n)) slot (sub-slot slot [ks n]))]))
           (do #?(:clj (diagnose! site))
               [nil nil])))))))

#?(:clj
   (defn ^:no-doc lexical-context?
     "Macro time: whether the reserved locals are bound in `env`."
     [env]
     (if (:js-globals env)
       (contains? (:locals env) '__dom-parent)
       (contains? env '__dom-parent))))

;; ---------------------------------------------------------------------------
;; Macro time: the source identity an address hashes

#?(:clj
   (defn ^:no-doc canonical-source
     "The classpath-relative path of source file `path`, as a compiler names
      it: a resource path (the JVM's `*file*`, shadow-cljs), a path relative
      to the working directory `cwd` or an absolute one (the stock
      ClojureScript compiler), a file: or jar: URL. A file path under one of
      the directories `roots` loses the longest such root; a path under none
      is returned unchanged."
     [path cwd roots]
     (let [p (str path)]
       (cond
         (str/starts-with? p "jar:") (subs p (+ 2 (str/index-of p "!/")))
         (str/starts-with? p "file:") (recur (.getPath (java.net.URI. p)) cwd roots)
         :else
         (let [norm (fn [f] (str (.normalize (.toAbsolutePath (.toPath ^java.io.File f)))))
               abs (norm (let [f (java.io.File. p)] (if (.isAbsolute f) f (java.io.File. (str cwd) p))))
               root (->> roots
                         (map #(norm (let [f (java.io.File. (str %))] (if (.isAbsolute f) f (java.io.File. (str cwd) (str %))))))
                         (filter #(str/starts-with? abs (str % "/")))
                         (sort-by count >)
                         first)]
           (if root (subs abs (inc (count root))) p))))))

#?(:clj
   (def ^:private classpath-dirs
     (delay (->> (str/split (System/getProperty "java.class.path") (re-pattern java.io.File/pathSeparator))
                 (filter #(.isDirectory (java.io.File. ^String %)))
                 vec))))

#?(:clj
   (defn ^:no-doc source-file
     "Macro time: the canonical source path of the form being compiled in
      `env`. The JVM names it in `*file*`; ClojureScript compilers in
      `cljs.analyzer/*cljs-file*` (shadow-cljs leaves `*file*` as
      NO_SOURCE_PATH), as a resource path or a file path."
     [env]
     (canonical-source (if (:js-globals env)
                         (some-> (resolve 'cljs.analyzer/*cljs-file*) deref)
                         *file*)
                       (System/getProperty "user.dir")
                       @classpath-dirs)))
