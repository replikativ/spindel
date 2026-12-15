(ns org.replikativ.spindel.tests.seq-test
  "C0 async sequences: positions are values, elements are realized at most
   once per world and shared by every reader (.internal/c-async-seq-design.md)."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task track await await-any aseq]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 500) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defn- drain
  "A task collecting every element from position `p` (and the error, if the
   sequence fails)."
  [p]
  (task (loop [p p acc []]
          (let [step (try (await p) (catch Exception e [::error e]))]
            (cond (nil? step) acc
                  (= ::error (first step)) (conj acc [:error (ex-message (second step))])
                  :else (recur (second step) (conj acc (first step))))))))

(defn- census [w]
  (verify/gc-settle! w)
  (core/host-call! w #(frequencies (map (fn [r] (aget ^objects r rw/TYPE)) (vals (aget ^objects w rw/W-REG))))))

(deftest a-pull-sequence-is-a-value
  (checked
   (let [w (vworld) calls (atom 0)]
     (core/with-world w
       (let [nats (aseq [n 0] (swap! calls inc) (when (< n 4) [n (inc n)]))]
         (is (= [0 1 2 3] (core/value (drain nats) 2000 ::timeout)))
         (is (= [0 1 2 3] (core/value (drain nats) 2000 ::timeout)) "reading never consumes")
         (is (= 5 @calls) "each element (and the end) is realized once")
         (is (core/ready? nats))
         (is (= [(first (core/position-id nats)) 0] (core/position-id nats)))))
     (core/release-world! w))))

(deftest concurrent-readers-share-one-realization
  (checked
   (let [w (vworld) calls (atom 0)]
     (core/with-world w
       (let [xs (aseq [n 0] (swap! calls inc) (core/sleep 20) (when (< n 3) [(* 10 n) (inc n)]))
             a (drain xs) b (drain xs)]
         (is (= [0 10 20] (core/value a 2000 ::timeout)))
         (is (= [0 10 20] (core/value b 2000 ::timeout)))
         (is (= 4 @calls))))
     (core/release-world! w))))

(deftest errors-are-memoized-per-position
  (checked
   (let [w (vworld) calls (atom 0)]
     (core/with-world w
       (let [xs (aseq [n 0] (swap! calls inc) (if (= n 2) (throw (ex-info "boom" {})) [n (inc n)]))]
         (is (= [0 1 [:error "boom"]] (core/value (drain xs) 2000 ::timeout)))
         (is (= [0 1 [:error "boom"]] (core/value (drain xs) 2000 ::timeout)))
         (is (= 3 @calls) "the failing step ran once")
         (is (thrown-with-msg? Exception #"returns \[value next-state\]"
                               (core/value (aseq [_ 0] :not-a-step) 2000 ::timeout)))))
     (core/release-world! w))))

(deftest a-lookalike-forked-error-is-memoized
  ;; only the engine's own ::forked injection restarts a realizer: a user
  ;; exception carrying the same data is an ordinary error (provenance)
  (checked
   (let [w (vworld) calls (atom 0)]
     (core/with-world w
       (let [xs (aseq [n 0] (swap! calls inc)
                      (if (= n 1) (throw (ex-info "lookalike" {:type ::core/forked :fork-local? false})) [n (inc n)]))]
         (is (= [0 [:error "lookalike"]] (core/value (drain xs) 2000 ::timeout)))
         (is (= [0 [:error "lookalike"]] (core/value (drain xs) 2000 ::timeout)))
         (is (= 2 @calls) "the failing step ran once: not retried")))
     (core/release-world! w))))

(deftest a-propagated-cancellation-is-memoized
  (checked
   (let [w (vworld) calls (atom 0)]
     (core/with-world w
       (let [victim (task (core/sleep 5000))
             _ (core/cancel-task! victim)
             xs (aseq [n 0] (swap! calls inc) (await victim) [n (inc n)])]
         (is (thrown? Exception (core/value xs 2000 ::timeout)) "the realizer's body failed: readers get it")
         (is (core/ready? xs))
         (is (thrown? Exception (core/value xs 2000 ::timeout)))
         (is (= 1 @calls))))
     (core/release-world! w))))

(deftest a-cancelled-reader-does-not-cancel-the-realization
  (checked
   (let [w (vworld) calls (atom 0) done (atom 0) gate (promise)]
     (core/with-world w
       (let [xs (aseq [n 0] (swap! calls inc) (core/offload #(deref gate 2000 :late)) (swap! done inc) [n (inc n)])
             reader (task (await xs))]
         (is (wait-until #(= 1 @calls)))
         (core/cancel-task! reader)
         (deliver gate :go)
         (is (wait-until #(= 1 @done)) "the realizer finished without its reader")
         (is (= 0 (first (core/value xs 2000 ::timeout))))
         (is (= 1 @calls))))
     (core/release-world! w))))

(deftest await-any-over-positions-and-deferreds
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/stream)
             d (core/deferred)
             t (task (let [[v _] (await-any [(core/position s) d])] v))]
         (core/append! s :msg)
         (is (= :msg (core/value t 2000 ::timeout)))
         (let [t2 (task (await-any [(core/position s) d]))]
           (core/deliver! d :done)
           (is (= :done (core/value t2 2000 ::timeout))))))
     (core/release-world! w))))

(deftest the-realizer-runs-with-the-creation-bindings
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [xs (binding [*print-length* 7] (aseq [n 0] (when (zero? n) [*print-length* 1])))]
         (is (= [7] (core/value (drain xs) 2000 ::timeout)))))
     (core/release-world! w))))

(deftest a-computation-reads-a-sequence
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [xs (aseq [n 0] (when (< n 3) [n (inc n)]))
             c (spin (let [[a nx] (await xs) [b _] (await nx)] (+ a b)))]
         (is (= 1 (core/value c 2000 ::timeout)))))
     (core/release-world! w))))

(deftest a-computation-adopts-its-sequence-with-the-same-captures
  (checked
   (let [w (vworld) calls (atom 0)]
     (core/with-world w
       (let [a (core/signal 1)
             k (core/signal 10)
             c (spin (let [v (iv/get-new (track a))
                           step (iv/get-new (track k))
                           xs (aseq [n 0] (swap! calls inc) [(* step n) (inc n)])
                           [_ nx] (await xs)]
                       [v (first (await nx))]))
             ;; observed, so it stays live: an idle computation drops its creations
             unobserve (core/observe! c (fn [_ _]))]
         (is (= [1 10] (core/value c 2000 ::timeout)))
         (is (= 2 @calls))
         (core/write! a 2)
         (is (= [2 10] (core/value c 2000 ::timeout)))
         (is (= 2 @calls) "V4: re-entry with the same captures adopts the sequence and its elements")
         (core/write! k 20)
         (is (= [2 20] (core/value c 2000 ::timeout)))
         (is (= 4 @calls) "a changed capture is a new sequence")
         (unobserve)))
     (core/release-world! w))))

;; ---------------------------------------------------------------------------
;; Streams

(deftest a-stream-reader-sees-appends-after-its-position
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/stream)]
         (core/append! s :before)
         (let [p (core/position s)
               r1 (drain p) r2 (drain p)]
           (is (not (core/ready? p)))
           (core/append! s 1)
           (is (core/ready? p))
           (core/append! s 2)
           (core/close! s)
           (core/append! s :refused)
           (is (= [1 2] (core/value r1 2000 ::timeout)))
           (is (= [1 2] (core/value r2 2000 ::timeout)) "every reader sees every element")
           (is (= [1 2] (core/value (drain p) 2000 ::timeout)) "a position is a value: read again")
           (is (thrown-with-msg? Exception #"read through its positions" (core/value s 2000 ::timeout)))
           (let [got (promise)]
             (core/observe! s (fn [v err?] (deliver got [err? (ex-message v)])))
             (is (= [true "a stream is read through its positions: (position s)"] (deref got 2000 ::timeout))
                 "observe! on a stream is refused like value")))))
     (core/release-world! w))))

(deftest a-computation-stream-ends-when-it-leaves-the-basis
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [c (spin (let [s (core/stream) p (core/position s)] (core/append! s 1) p))
             p (core/value c 2000 ::timeout)]
         ;; the host read was the only demand: the computation goes idle and
         ;; drops its basis, so its stream ends (like its tasks are cancelled)
         (is (= [1] (core/value (drain p) 2000 ::timeout)))))
     (core/release-world! w))))

(deftest a-stream-closed-with-an-error
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/stream) r (drain (core/position s))]
         (core/append! s 1)
         (core/close! s (ex-info "broken" {}))
         (is (= [1 [:error "broken"]] (core/value r 2000 ::timeout)))))
     (core/release-world! w))))

(deftest a-task-stream-ends-when-the-task-retires
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [out (core/deferred)
             producer (task (let [s (core/stream)]
                              (core/deliver! out (core/position s))
                              (core/append! s :a)
                              (core/append! s :b)
                              :done))
             _ (is (= :done (core/value producer 2000 ::timeout)))
             p (core/value out 2000 ::timeout)]
         (is (= [:a :b] (core/value (drain p) 2000 ::timeout)) "Z#18: the producer's retirement ends the stream")))
     (core/release-world! w))))

(defn- weak-row [h] (java.lang.ref.WeakReference. (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0)))

(defn- collected? [^java.lang.ref.WeakReference r]
  (loop [n 0] (cond (nil? (.get r)) true (> n 50) false :else (do (System/gc) (Thread/sleep 10) (recur (inc n))))))

(deftest the-head-retains-the-prefix-a-position-only-the-suffix
  ;; production retention (no verify registry): rows live by their handles
  (let [w (core/world) n 200]
    (core/with-world w
      (let [s (core/stream)
            head (atom (core/position s))
            first-row (weak-row @head)
            reader (atom (drain @head))]   ; a task's body keeps what it captured while its handle is held
        (dotimes [i n] (core/append! s i))
        (core/close! s)
        (let [mid (atom (loop [p @head i 0] (if (= i 100) p (recur (second (core/value p)) (inc i)))))
              mid-row (weak-row @mid)]
          (is (= (range n) (core/value @reader 5000 ::timeout)))
          (reset! reader nil)
          (System/gc)
          (is (some? (.get ^java.lang.ref.WeakReference first-row)) "holding the head keeps the realized chain")
          (reset! head nil)
          (is (collected? first-row) "behind every position, links are collected")
          (is (some? (.get ^java.lang.ref.WeakReference mid-row)) "a held position keeps its suffix")
          (reset! mid nil)
          (is (collected? mid-row))
          (is (= 200 (second (core/position-id (core/position s)))) "the producer keeps only its tail"))))
    (core/release-world! w)))

(deftest a-reader-walking-a-stream-frees-what-it-passed
  ;; production retention; the verify registry holds a link until its handle's
  ;; T19, so there a chain unwinds one link per collection
  (let [w (core/world) n 300]
    (core/with-world w
      (let [s (core/stream)
            first-row (weak-row (core/position s))
            seen (atom 0)
            reader (task (loop [p (core/position s) sum 0]
                           (if-let [[v nx] (await p)] (do (swap! seen inc) (recur nx (+ sum v))) sum)))]
        (dotimes [i n] (core/append! s i))
        (is (wait-until #(= n @seen)))
        (is (collected? first-row) "the parked reader holds only its position")
        (core/close! s)
        (is (= (reduce + (range n)) (core/value reader 5000 ::timeout)))))
    (core/release-world! w)))

;; ---------------------------------------------------------------------------
;; Forks: at most once per world

(deftest a-fork-finishes-a-pure-realization-in-both-worlds
  (checked
   (let [w (vworld) started (atom 0) finished (atom 0)]
     (core/with-world w
       (let [xs (aseq [n 0] (swap! started inc) (core/sleep 50) (swap! finished inc) [n (inc n)])
             reader (task (first (await xs)))
             _ (is (wait-until #(= 1 @started)))
             child (core/fork! w)]
         (is (= 0 (core/value reader 2000 ::timeout)))
         (is (= 0 (core/value (core/in-world child reader) 2000 ::timeout)))
         (is (= 1 @started) "the realization started once, before the fork")
         (is (= 2 @finished) "its run finished in each world (a timer re-arms in a fork)")
         (core/release-world! child)))
     (core/release-world! w))))

(deftest a-fork-restarts-a-realization-cut-by-the-fork
  (checked
   (let [w (vworld) started (atom 0) gate (promise)]
     (core/with-world w
       (let [xs (aseq [n 0] (swap! started inc) [(core/offload #(deref gate 2000 :late)) (inc n)])
             reader (task (first (await xs)))
             _ (is (wait-until #(= 1 @started)))
             child (core/fork! w)
             in-child (promise)]
         ;; the child's first turn activates its dormant resources (§8.1)
         (core/value-async (core/in-world child reader) (fn [v _] (deliver in-child v)))
         (is (wait-until #(= 2 @started)) "V2: ::forked is not memoized; the child's reader restarts it")
         (deliver gate :value)
         (is (= :value (core/value reader 2000 ::timeout)))
         (is (= :value (deref in-child 2000 ::timeout)))
         (core/release-world! child)))
     (core/release-world! w))))

(deftest forked-streams-diverge
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/stream)
             p (core/position s)
             r (drain p)
             child (core/fork! w)
             cs (core/in-world child s)]
         (core/append! s :parent)
         (core/append! cs :child)
         (core/close! s)
         (core/close! cs)
         (is (= [:parent] (core/value r 2000 ::timeout)))
         (is (= [:child] (core/value (core/in-world child r) 2000 ::timeout)))
         (is (= [:child] (core/value (core/with-world child (drain p)) 2000 ::timeout))
             "the parent's position names the child's own element in the child")
         (core/release-world! child)))
     (core/release-world! w))))

(deftest release-before-vector-start
  (doseq [release-world? [false true]]
    (let [w (core/world {:verify? true :slice-ms 0})
          delivered (atom false)]
      (try
        (core/with-world w
          (let [p (core/from-coll [1])]
            (core/host-call! w
                             (fn []
                               (let [withdraw (core/value-async p (fn [_ _] (reset! delivered true)))]
                                 (withdraw)
                                 (if release-world?
                                   (core/release-world! w)
                                   (core/release! p)))))))
        (finally
          (core/release-world! w)
          (is (true? (core/await-complete w 5000 ::timeout)))))
      (is (false? @delivered))
      (let [items (map :item (verify/log w))]
        (is (some #(= :link-demand (first %)) items))
        (is (not-any? #(= :link-realize (first %)) items))))))
