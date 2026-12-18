(ns org.replikativ.spindel.tests.seq-reservations-test
  "0.2 API cut §6.1 and §2.8, on both platforms: `nil` is a fresh position
   already at the end (S2, Q7), derived positions are links of their own
   with opaque automatic stream ids (S3), size arguments are positive
   integers, and `reductions` has Clojure's semantics."
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing async]])
            [org.replikativ.spindel.core :as sp :refer [task spin await]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.incremental.interval :as iv]
            #?(:clj [org.replikativ.spindel.testing.verify :as verify])))

(defn- then
  "Calls `(k v)` with `h`'s settled value (`[:err e]` for an error). CLJS:
   on a later JS task, outside every world's turn, with the caller's world
   current again."
  [h k]
  #?(:clj (k (try (sp/value h 3000 ::timeout) (catch Exception e [:err e])))
     :cljs (let [w (sp/current-world)]
             (sp/value-async h (fn [v err?]
                                 (js/setTimeout #(sp/with-world w (k (if err? [:err v] v))) 0))))))

(defn- in-world
  "Runs `(f w done)` with a fresh world; the test ends at `(done)`. JVM: a
   checked world (`verify/checking-hook`: Rule R and the creation keys are
   checked after every commit; this is not a model replay)."
  [f]
  #?(:clj (let [acc (atom [])
                w (sp/world {:verify? true :hook (verify/checking-hook acc)})
                p (promise)]
            (try (sp/with-world w (f w #(deliver p true)))
                 (is (true? (deref p 10000 false)) "the test completes")
                 (finally (sp/release-world! w)))
            (is (empty? @acc) (str "Rule R divergences: " (vec (take 3 @acc)))))
     :cljs (async done
                  (let [w (sp/world)
                        over (atom false)
                        end (fn [] (when (compare-and-set! over false true)
                                     (sp/release-world! w) (js/setTimeout done 0)))
                        t (js/setTimeout #(when-not @over (is false "the test completes") (end)) 10000)]
                    (sp/with-world w (f w (fn [] (js/clearTimeout t) (end))))))))

(defn- refusal
  "`[invalid reason]` of what `f` throws, or :none."
  [f]
  (try (f) :none
       (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e
         ((juxt :type :reason) (ex-data e)))))

(defn- link-id [p] (aget ^objects (engine/row-of p) rw/ID))

;; ---------------------------------------------------------------------------
;; S2: nil

(deftest nil-is-a-settled-end-on-the-host
  (in-world
   (fn [w done]
     (let [a (sp/sequence nil)
           b (sp/sequence nil)
           c (sp/from-coll nil)
           empty (sp/sequence [])]
       (is (sp/ready? a) "ready once its creation committed")
       (is (sp/ready? c))
       (is (not (identical? a b)) "no shared handle")
       (is (not= (sp/position-id a) (sp/position-id b)) "two links of their own")
       (is (not (sp/ready? empty)) "an empty collection stays a lazy pull link")
       (then (task [(await a) (await c)])
             (fn [v]
               (is (= [nil nil] v))
               (is (not (sp/ready? empty)) "readiness never demands")
               (then (task (await empty))
                     (fn [v]
                       (is (nil? v))
                       (is (sp/ready? empty) "a read does")
                       (done)))))))))

(deftest nil-is-a-settled-end-in-bodies
  (in-world
   (fn [w done]
     (let [in-task (task (let [p (sp/sequence nil)] [(sp/ready? p) (await p)]))
           s (sp/signal nil)
           in-spin (spin (let [p (sp/sequence (iv/get-new (sp/track s)))] [(sp/ready? p) (await p)]))]
       (then in-task
             (fn [v]
               (is (= [true nil] v) "a task body")
               (then in-spin
                     (fn [v]
                       (is (= [true nil] v) "a computation body")
                       (done)))))))))

(deftest a-forks-alias-of-a-settled-end-is-its-own
  (in-world
   (fn [w done]
     (let [p (sp/sequence nil)
           child (sp/fork! w)
           cp (sp/in-world child p)]
       (is (sp/ready? cp))
       (then (sp/with-world child (task (await cp)))
             (fn [v]
               (is (nil? v))
               (is (sp/ready? p) "the parent's link is untouched")
               (sp/release-world! child)
               (done)))))))

;; ---------------------------------------------------------------------------
;; S3: derived positions and stream ids

(deftest derived-positions-are-links-of-their-own
  (in-world
   (fn [w done]
     (let [p (sp/sequence [1 2 3])
           s (sp/stream)
           t (sp/stream)
           [sid i] (sp/position-id p)]
       (is (identical? p (sp/sequence p)) "the only identity passthrough")
       (is (not (identical? p (sp/drop 0 p))))
       (is (not (identical? p (sp/take 3 p))))
       (is (zero? i))
       (is (not (number? sid)) "an automatic id is opaque")
       (is (= (sp/position-id p) (sp/position-id p)) "value-equal")
       (is (not= (first (sp/position-id (sp/position s))) (first (sp/position-id (sp/position t)))))
       (let [w2 (sp/world)]
         (try
           (is (not= (first (sp/position-id (sp/position (sp/with-world w2 (sp/stream)))))
                     (first (sp/position-id (sp/position (sp/with-world w (sp/stream))))))
               "automatic ids of two families never collide")
           (finally (sp/release-world! w2))))
       (is (= [::sp/invalid :stream-id] (refusal #(sp/stream {:id sid}))) "reserved: refused as an explicit :id")
       (let [e (sp/stream {:id 7})]
         (is (= [7 0] (sp/position-id (sp/position e))) "an explicit id is returned as given"))
       (let [f (sp/stream {:id false})
             fp (sp/position f)]
         (is (= [false 0] (sp/position-id fp)) "an explicit false id is kept")
         (sp/append! f :x)
         (then (task (await fp))
               (fn [[v nx]]
                 (is (= :x v))
                 (is (= [false 1] (sp/position-id nx)) "and on the next tail")
                 (then (task (await (sp/drop 1 p)))
                       (fn [[v _]]
                         (is (= 2 v))
                         (done))))))))))

;; ---------------------------------------------------------------------------
;; §2.8 sizes

(deftest sizes-are-positive-integers
  (in-world
   (fn [w done]
     (let [p (sp/sequence [1 2 3])]
       (doseq [n [0 -1 0.5 nil]]
         (is (= [::sp/invalid :partition-size] (refusal #(sp/partition-all n p))) (pr-str n))
         (is (= [::sp/invalid :partition-size] (refusal #(sp/partition-all n))) (pr-str n))
         (is (= [::sp/invalid :window] (refusal #(sp/take-latest n p))) (pr-str n))
         (is (= [::sp/invalid :partition-size] (refusal #(sp/partition n p))) (pr-str n))
         (is (= [::sp/invalid :step] (refusal #(sp/partition 2 n p))) (pr-str n))
         (is (= [::sp/invalid :step] (refusal #(sp/partition 2 n [:pad] p))) (pr-str n))
         (is (= [::sp/invalid :step] (refusal #(sp/partition-all 2 n p))) (pr-str n))
         (is (= [::sp/invalid :step] (refusal #(sp/take-nth n p))) (pr-str n))
         (is (= [::sp/invalid :step] (refusal #(sp/take-nth n))) (pr-str n)))
       (doseq [n [0 0.5 -2]]
         (is (= [::sp/invalid :semaphore] (refusal #(sp/semaphore n))) (pr-str n)))
       ;; the permit count is one the host counts exactly
       #?(:clj (do (is (= :none (refusal #(sp/semaphore Long/MAX_VALUE))))
                   (is (= [::sp/invalid :semaphore] (refusal #(sp/semaphore (inc' Long/MAX_VALUE))))))
          :cljs (do (is (= :none (refusal #(sp/semaphore js/Number.MAX_SAFE_INTEGER))))
                    (is (= [::sp/invalid :semaphore] (refusal #(sp/semaphore (inc js/Number.MAX_SAFE_INTEGER)))))
                    (is (= [::sp/invalid :semaphore] (refusal #(sp/semaphore (js/Math.pow 2 54)))))))
       ;; a refusal never forces its argument: a lazy seq passed by mistake
       (let [forced (atom 0)
             trap (lazy-seq (swap! forced inc) (throw (ex-info "forced" {})))
             data (fn [f] (try (f) nil (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e (ex-data e))))]
         (doseq [[nm f reason] [["partition-all 1" #(sp/partition-all trap) :partition-size]
                                ["partition-all 2" #(sp/partition-all trap p) :partition-size]
                                ["take-latest" #(sp/take-latest trap p) :window]
                                ["partition" #(sp/partition trap p) :partition-size]
                                ["partition step" #(sp/partition 2 trap p) :step]
                                ["take-nth" #(sp/take-nth trap p) :step]]]
           (let [d (data f)]
             (is (= [::sp/invalid reason] ((juxt :type :reason) d)) nm)
             (is (identical? trap (:value d)) (str nm ": the original value"))))
         (is (zero? @forced) "never forced"))
       (is (= {:op :take-latest :value 0}
              (try (sp/take-latest 0 p) nil
                   (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e (select-keys (ex-data e) [:op :value]))))
           "the refusal names the operation and the value")
       (then (task (await (sp/partition-all 2 p)))
             (fn [[v _]]
               (is (= [1 2] v))
               (done)))))))

;; ---------------------------------------------------------------------------
;; reductions: Clojure parity

(defn- capped
  "`+`, ending (reduced) once the sum exceeds `cap`."
  [cap]
  (fn ([] 0) ([a x] (let [s (+ a x)] (if (> s cap) (reduced s) s)))))

(defn- drain [p]
  (task (loop [p p acc []]
          (if-let [[v nx] (await p)] (recur nx (conj acc v)) acc))))

(def ^:private parity-cases
  (for [xs [[] [1] [1 2 3] [5 -1 7 2 9 4] (vec (range 12))]
        cap [3 10 1000]
        seeded? [false true]]
    [xs cap seeded?]))

(deftest reductions-has-clojure-parity
  (in-world
   (fn [w done]
     (let [reads (atom 0)
           counted (fn [xs] (sp/aseq [s (seq xs)] (when s (swap! reads inc) [(first s) (next s)])))
           check (fn check [cases]
                   (if-let [[xs cap seeded?] (first cases)]
                     (let [f (capped cap)
                           expected (vec (if seeded? (clojure.core/reductions f 1 xs) (clojure.core/reductions f xs)))
                           _ (reset! reads 0)
                           p (if seeded? (sp/reductions f 1 (counted xs)) (sp/reductions f (counted xs)))]
                       (then (drain p)
                             (fn [v]
                               (is (= expected v) (pr-str [xs cap seeded?]))
                               ;; no demand after termination: the elements read are
                               ;; those Clojure's reductions consumed
                               (is (= (cond seeded? (dec (count expected)) (empty? xs) 0 :else (count expected))
                                      @reads)
                                   (str "reads " (pr-str [xs cap seeded?])))
                               (check (rest cases)))))
                     (done)))]
       (check parity-cases)))))

#?(:clj
   (defn- items [w]
     (sp/host-call! w #(into [] (comp (filter :accepted) (map :item)) (seq (aget ^objects w rw/W-LOG))))))

#?(:clj
   (deftest nil-commits-a-creation-and-its-end
     ;; S2 in the journal: the creation, then [:link-realize L 0 nil 0] in
     ;; the same operation; never a demand (no realizer, no T12)
     (in-world
      (fn [w done]
        (let [p (sp/sequence nil)
              t (task (let [q (sp/sequence nil)] (await q) q))
              q (sp/value t 3000 ::timeout)
              l (link-id p) m (link-id q)
              its (items w)
              at (fn [pred] (first (keep-indexed (fn [i x] (when (pred x) i)) its)))
              top (at #(and (= :create-link-top (first %)) (= l (nth % 2))))
              body (at #(and (= :create-link (first %)) (= m (nth % 2))))]
          (is (= [:link-realize l 0 0 0] (nth its (inc top))) "the host creation, then its end (nil interned as 0)")
          (is (= [:link-realize m 0 0 0] (nth its (inc body))) "the body creation, then its end")
          (is (not-any? #(and (= :link-demand (first %)) (#{l m} (second %))) its) "nothing demanded")
          (done))))))

#?(:clj
   (deftest nil-created-while-queued-is-ready-for-the-same-thread
     ;; a host creation queued behind a busy world returns at once; a later
     ;; ready? from the same thread is ordered after it (H1)
     (let [w (sp/world {:inline? false})
           entered (promise)]
       (try
         (sp/with-world w
           (sp/task (deliver entered true) (Thread/sleep 200) :busy)
           (deref entered 2000 nil)
           (let [p (sp/sequence nil)]
             (is (sp/ready? p))
             (is (nil? (sp/value (sp/task (await p)) 3000 ::timeout)))))
         (finally (sp/release-world! w))))))

#?(:clj
   (deftest a-computation-readopts-its-settled-end
     ;; re-entry of a computation re-adopts its end: the creation item names
     ;; the same link and nothing realizes it again (the checked world checks
     ;; Rule R and the creation keys after every commit; no model replay)
     (in-world
      (fn [w done]
        (let [s (sp/signal 0)
              c (spin (let [v (iv/get-new (sp/track s))
                            p (sp/sequence nil)]
                        [v p]))
              u (sp/observe! c (fn [_ _]))   ; held: its basis survives between runs
              [_ p0] (sp/value c 3000 ::timeout)
              l (link-id p0)
              _ (sp/write! s 1)
              [v1 p1] (sp/value c 3000 ::timeout)
              its (items w)
              creations (filterv #(and (= :create-link (first %)) (= l (nth % 2))) its)]
          (is (= 1 v1))
          (is (= l (link-id p1)) "the same link")
          (is (= 2 (count creations)) "created, then readopted")
          (is (= [[:link-realize l 0 0 0]] (filterv #(and (= :link-realize (first %)) (= l (second %))) its))
              "realized once")
          (u)
          (done))))))

#?(:clj
   (deftest nil-and-a-collection-leave-later-keys-alone
     ;; the end has a creation site of its own: an input flipping [] -> nil
     ;; -> [] does not shift the positional keys of the sources created
     ;; after it, so each is readopted as itself, with its value
     (in-world
      (fn [w done]
        (let [in (sp/signal [])
              c (spin (let [xs (iv/get-new (sp/track in))
                            _ (sp/sequence xs)
                            a (sp/signal :a0)
                            b (sp/signal :b0)]
                        [a b]))
              u (sp/observe! c (fn [_ _]))   ; held: its basis survives between runs
              [a b] (sp/value c 3000 ::timeout)
              ida (link-id a) idb (link-id b)]
          (sp/write! a :a1)
          (sp/write! b :b1)
          (doseq [x [nil []]]
            (sp/write! in x)
            (let [[a' b'] (sp/value c 3000 ::timeout)]
              (is (= [ida idb] [(link-id a') (link-id b')]) (str "identities after " (pr-str x)))
              (is (= [:a1 :b1] [(sp/value a' 1000 ::t) (sp/value b' 1000 ::t)]) (str "values after " (pr-str x)))))
          (u)
          (done))))))
