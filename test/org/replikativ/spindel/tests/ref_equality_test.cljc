(ns org.replikativ.spindel.tests.ref-equality-test
  "World refs (design note §3): equality fixed by the first row read. A
   bound ref compares by family and origin row with a hash fixed at
   construction; a pending ref is identity-only for life."
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.savepoint :as sp]
            [org.replikativ.spindel.trace :as trace]
            #?@(:clj [[clojure.string :as str]
                      [org.replikativ.spindel.impl.engine :as engine]
                      [org.replikativ.spindel.impl.rows :as rw]])))

(defn- in-fresh-world [f]
  (let [w (core/world {:slice-ms 0})]
    (try (f w) (finally (core/release-world! w)))))

(deftest bound-refs-compare-by-family-and-origin-row
  (in-fresh-world
   (fn [w]
     (let [s (core/signal w 1)
           t (core/signal w 1)
           a (core/world-ref s)
           b (core/world-ref s)]
       (testing "two bound refs of one row"
         (is (= a b))
         (is (= (hash a) (hash b)))
         (is (= :found (get {a :found} b))))
       (testing "another row of the family"
         (is (not= a (core/world-ref t))))
       (testing "a fork alias shares the origin row"
         (let [child (core/fork! w)]
           (try
             (let [alias (core/in-world child s)]
               (core/write! alias 2)
               (is (= a (core/world-ref alias)))
               (is (= (hash a) (hash (core/world-ref alias)))))
             (finally (core/release-world! child)))))
       (testing "the hash is fixed: a write does not change it"
         (let [h0 (hash a)]
           (core/write! s 3)
           (is (= h0 (hash (core/world-ref s))))))))))

(deftest refs-of-another-family-differ
  ;; fresh families allocate the same row ids: the family tells them apart
  (in-fresh-world
   (fn [w1]
     (in-fresh-world
      (fn [w2]
        (let [s1 (core/signal w1 :x)
              s2 (core/signal w2 :x)]
          #?(:clj (is (= (core/host-call! w1 #(rw/g (engine/row-of s1) rw/ID))
                         (core/host-call! w2 #(rw/g (engine/row-of s2) rw/ID)))
                      "same-id rows"))
          (is (not= (core/world-ref s1) (core/world-ref s2)))))))))

(deftest opaque-values-print-without-their-state
  ;; §3: printing an opaque value never walks its state. A world's state
  ;; reaches the world itself: printed as an array, it overflowed on CLJS
  (in-fresh-world
   (fn [w]
     (let [s (core/signal w 1)
           child (core/fork! w)
           session (sp/open! child)]
       (try
         (doseq [[label x] [[:world w] [:fork child] [:ref (core/world-ref s)] [:handle s]
                            [:session session] [:anchor-id (trace/->AnchorId 1 2 3)]]]
           (let [p (pr-str x)]
             (is (< (count p) 200) (str label " prints " (subs p 0 (min 200 (count p)))))))
         #?(:cljs (is (= (str "#world[" (core/world-id child) "]") (pr-str child))))
         (finally ((sp/close-op session) identity identity)
                  (core/release-world! child)))))))

#?(:cljs
   (defn- keyword-subclass
     "An instance of a JavaScript subclass of Keyword, carrying `w`."
     [w]
     (let [ctor (fn [])]
       (set! (.-prototype ctor) (js/Object.create (.-prototype Keyword)))
       (set! (.. ctor -prototype -constructor) ctor)
       (doto (js/Object.assign (new ctor) (keyword "k"))
         (aset "world" w)))))

(deftest next-seed-keys-on-both-hosts
  ;; §3 key domain: NaN has no stable count (it equals nothing); a CLJS
  ;; Keyword subclass passes keyword? and could carry a world
  (in-fresh-world
   (fn [w]
     (let [s (sp/open! w {:seed 1})
           refused #(try (sp/next-seed! s w %) nil (catch #?(:clj Exception :cljs :default) e (:reason (ex-data e))))]
       (try
         (doseq [[label k] [["NaN" ##NaN]
                            ["NaN nested" [:k ##NaN]]
                            #?@(:cljs [["a Keyword subclass" (keyword-subclass w)]
                                       ["a symbol named by a world" (symbol nil w)]])]]
           (is (= :seed-key (refused k)) label))
         (is (empty? @(.-seed-counts s)) "nothing counted")
         #?(:cljs (let [k (doto (keyword "x") (aset "world" w))]
                    (sp/next-seed! s w k)
                    (is (nil? (aget (some #(when (= :x %) %) (keys (get @(.-seed-counts s) (core/world-id w)))) "world"))
                        "the stored keyword is rebuilt")))
         (finally ((sp/close-op s) identity identity)))))))

#?(:clj
   (defn- queued-world
     "A world whose items run only when `drain!` is called."
     []
     (let [queued (atom clojure.lang.PersistentQueue/EMPTY)
           executor (reify java.util.concurrent.Executor
                      (execute [_ f] (swap! queued conj f)))]
       [(core/world {:executor executor})
        #(loop []
           (when-let [^Runnable f (peek @queued)]
             (swap! queued pop) (.run f) (recur)))])))

#?(:clj
   (deftest a-pending-ref-is-identity-only-for-life
     (let [[w drain!] (queued-world)]
       (try
         (let [h (engine/no-inline (core/with-world w (core/signal :value)))
               pending (core/world-ref h)
               hc (hash pending)
               m {pending :found}]
           (is (nil? (engine/row-of h)) "the creation is queued")
           (is (= pending pending))
           (is (not= pending (core/world-ref h)) "another pending ref of the row")
           (drain!)
           (is (some? (engine/row-of h)))
           (is (= :found (get m pending)) "still found as a key after the row binds")
           (is (= hc (hash pending)))
           (let [bound (core/world-ref h)]
             (is (not= pending bound))
             (is (not= bound pending))
             (is (nil? (get m bound)))
             (is (= bound (core/world-ref h))))
           (is (identical? (engine/row-of h) (engine/row-of (core/resolve-ref w pending)))
               "it still resolves"))
         (finally (drain!) (core/release-world! w) (drain!))))))

#?(:clj
   (deftest a-ref-filled-by-the-race-recheck-stays-pending
     ;; the row is published between the ref's first read and its
     ;; registration with the creation: the registration returns the row,
     ;; which fills the cell, and the ref stays identity-only
     (let [[w drain!] (queued-world)]
       (try
         (let [h (engine/no-inline (core/with-world w (core/signal :value)))
               register @#'engine/register-pending!
               raced (atom false)
               r (with-redefs-fn {#'engine/register-pending! (fn [& args]
                                                               (when (compare-and-set! raced false true) (drain!))
                                                               (apply register args))}
                   #(core/world-ref h))]
           (is @raced)
           (is (some? (engine/row-of h)))
           (is (identical? (engine/row-of h) (engine/row-of (core/resolve-ref w r))) "the recheck filled it")
           (is (not= r (core/world-ref h)))
           (is (= r r)))
         (finally (drain!) (core/release-world! w) (drain!))))))

#?(:clj
   (deftest handles-have-one-constructor
     ;; §3.1: every handle is made by `new-handle`, which admits its world;
     ;; capsules are inserted only by it, by the binds and by the watch
     ;; installation. Each occurrence is located in its top-level form.
     (let [files (filter #(re-find #"\.clj[cs]?$" (.getName ^java.io.File %))
                         (file-seq (java.io.File. "src")))
           forms (fn [^java.io.File f]
                   (let [text (slurp f)]
                     (map (fn [form] [(.getPath f) (second (re-find #"^\((?:defn-?|def|defmacro|deftype)\s+(?:\^:\S+\s+)*(\S+)" form)) form])
                          (str/split text #"\n(?=\()"))))
           sites (fn [needle]
                   (set (for [f files [path fname form] (forms f)
                              :when (str/includes? form needle)]
                          [(.getName (java.io.File. ^String path)) fname])))]
       (is (= #{["engine.cljc" "new-handle"]} (sites "(Handle. ")) "one construction site")
       (is (nil? (resolve 'org.replikativ.spindel.impl.engine/->Handle)) "no factory")
       (is (= #{["engine.cljc" "attach-watch-token!"]} (sites "(lt/source-token! ")))
       (is (= #{["engine.cljc" "handle-watch-at!"] ["engine.cljc" "atom-watch-op!"]} (sites "(lt/owned-token! ")))
       (is (= #{["engine.cljc" "new-handle"] ["engine.cljc" "bind-alias!"] ["engine.cljc" "bind-handle!"]}
              (sites "(attach-watch-token! "))))))
