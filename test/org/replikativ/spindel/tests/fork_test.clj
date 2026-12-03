(ns org.replikativ.spindel.tests.fork-test
  "M5 stage 1b: copy-on-write forks (§8.1, design v3)."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task track await]]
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

(deftest fork-isolation
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [x (core/signal 1)
             c (spin (* 10 (iv/get-new (track x))))
             seen-p (atom [])
             _ (core/observe! c (fn [v _] (swap! seen-p conj v)))
             child (core/fork! w)
             cx (core/in-world child x)
             cc (core/in-world child c)
             seen-c (atom [])
             _ (core/observe! cc (fn [v _] (swap! seen-c conj v)))]
         (is (= [10] @seen-p))
         (is (= [10] @seen-c) "the child sees the fork-time state")
         (core/write! cx 2)
         (is (= [10 20] @seen-c) "the child recomputes on its own write")
         (is (= [10] @seen-p) "the parent's observer is not called by the child (Z#45)")
         (is (= 10 (core/value c)) "the parent is unchanged")
         (core/write! x 3)
         (is (= [10 30] @seen-p))
         (is (= 20 (core/value cc)) "the child is unchanged by the parent's write"))))))

(deftest releasing-a-fork-does-not-call-the-parent-s-callbacks
  ;; Z#45 at T21: the revoked roots a fork inherited belong to the parent's
  ;; host, which is not told the fork was released
  (let [w (core/world) pubs (atom []) seen (atom [])]
    (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
    (let [t (binding [core/*world* w] (task (core/sleep 30) (inc (core/savepoint :s nil))))
          c (binding [core/*world* w] (spin 1))]
      (core/observe! t (fn [v err?] (swap! seen conj [:task v err?])))
      (core/observe! c (fn [v err?] (swap! seen conj [:comp v err?])))
      (is (wait-until #(seq @pubs)))
      (let [host-fork (core/fork! w)
            inst (doto (core/instantiate (first @pubs)) (core/activate! 41))]
        (is (= 42 (core/value (core/in-world inst t) 1000 ::timeout)))
        (core/release-world! inst)
        (core/release-world! host-fork)
        (Thread/sleep 50)
        (is (= [[:comp 1 false]] @seen) "only the parent's own deliveries")
        (core/resume! (first @pubs) 1)
        (is (= 2 (core/value t 1000 ::timeout)))
        (core/release-world! w)
        (Thread/sleep 50)
        (is (= [[:comp 1 false] [:task 2 false]] (take 2 @seen)))))))

(deftest parking-in-a-fork-copies-no-inherited-observe-edge
  ;; an instance parking again reads its task's out-edges to find blocked
  ;; creditors; the observe edges it inherited (Z#45) are only read, so they
  ;; stay shared with the parent instead of being copied into every fork
  (let [w (core/world) pubs (atom [])]
    (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
    ;; observed before its first savepoint, so the publication and every
    ;; instance inherit the five observe edges
    (let [t (binding [core/*world* w] (task (core/sleep 50) (let [a (core/savepoint :s 0)] (core/savepoint :s a))))]
      (dotimes [_ 5] (core/observe! t (fn [_ _])))
      (is (wait-until #(seq @pubs)))
      (let [inst (doto (core/instantiate (first @pubs)) (core/activate! 1))]
        (is (wait-until #(= 2 (count @pubs))) "the instance parks at its next savepoint")
        (is (zero? (count (filter #(and (== rw/T-EDGE (long (aget ^objects % rw/TYPE)))
                                        (== rw/EK-OBSERVE (long (aget ^objects % rw/E-KIND))))
                                  (vals (aget ^objects inst rw/W-FWD))))))
        (core/release-world! inst)
        (core/release-world! w)))))

(deftest repeated-forks
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [x (core/signal 1)
             c (spin (+ 100 (iv/get-new (track x))))
             _ (core/observe! c (fn [_ _]))
             a (core/fork! w)
             _ (core/write! (core/in-world a x) 2)
             b (core/fork! a)
             _ (core/write! (core/in-world b x) 3)]
         (is (= 101 (core/value c)))
         (is (= 102 (core/value (core/in-world a c))))
         (is (= 103 (core/value (core/in-world b c))))
         (core/write! (core/in-world a x) 4)
         (is (= 104 (core/value (core/in-world a c))))
         (is (= 103 (core/value (core/in-world b c))) "a grandchild is isolated from its parent's later writes"))))))

(deftest parked-task-forks
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [d (core/deferred)
             t (task (* 2 (await d)))
             child (core/fork! w)]
         (core/deliver! (core/in-world child d) 21)
         (is (= 42 (core/value (core/in-world child t) 1000 ::timeout)) "the child's copy of the task resumes")
         (is (= ::pending (core/value t 50 ::pending)) "the parent's task still waits")
         (core/deliver! d 5)
         (is (= 10 (core/value t 1000 ::timeout))))))))

(deftest fork-churn-leaves-the-parent-alone
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [x (core/signal 0)
             c (spin (iv/get-new (track x)))
             _ (core/observe! c (fn [_ _]))
             before (count (vals (aget ^objects w rw/W-REG)))]
         (dotimes [i 200]
           (let [f (core/fork! w)]
             (core/write! (core/in-world f x) i)
             (assert (= i (core/value (core/in-world f c))))))
         (is (= before (count (vals (aget ^objects w rw/W-REG)))) "forks never add rows to the parent")
         (is (= 0 (core/value c))))))))

(deftest fork-effect-in-a-task
  ;; D3/Q4: the parent continues with [:parent child]; the child's copy of
  ;; the run resumes at the effect with [:child nil].
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [x (core/signal 1)
             out (promise)
             gate (core/deferred)
             t (task (let [[side child] (core/fork)]
                       (core/write! x (if (= side :child) 20 10))
                       (when (= side :parent) (deliver out child))
                       (when (= side :parent) (await gate))
                       side))
             child (deref out 1000 nil)]
         (is (some? child))
         (is (= 10 (core/value x)) "the parent wrote 10")
         (is (= :child (core/value (core/in-world child t) 1000 ::timeout))
             "the child's copy resumed with the child-side result")
         (is (= 20 (core/value (core/in-world child x))) "and wrote in the child")
         (core/deliver! gate :done)
         (is (= :parent (core/value t 1000 ::timeout)))
          ;; F2: the fork is owned by the task's run scope, released when it retires
         (is (wait-until #(aget ^objects child rw/W-RELEASED)) "the task's end releases its fork"))))))

(deftest dormant-resources-in-a-fork
  ;; §8.1: a timer re-arms in the fork; an offload fails with err ::forked.
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [release (promise)
             sleeper (task (core/sleep 50) :woke)
             waiter (task (try (core/offload #(deref release 5000 :late))
                               (catch Exception e (if (:spindel/forked (ex-data e)) :forked (throw e)))))
             child (core/fork! w)]
         (is (= :woke (core/value (core/in-world child sleeper) 2000 ::timeout)) "the timer re-armed in the child")
         (is (= :forked (core/value (core/in-world child waiter) 2000 ::timeout)) "the offload has no counterpart in the child")
         (is (= :woke (core/value sleeper 2000 ::timeout)))
         (deliver release :done)
         (is (= :done (core/value waiter 2000 ::timeout)) "the parent's offload is unaffected"))))))

(deftest idle-validity-reads-the-child-copy
  ;; reactivation compares each validity version against this world's copy of
  ;; the debtor, not the frozen basis row
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [x (core/signal 1)
             c (spin (* 10 (iv/get-new (track x))))
             unobserve (core/observe! c (fn [_ _]))]
         (unobserve)                                   ; c is idle with validity [x 1]
         (let [child (core/fork! w)
               cx (core/in-world child x)
               cc (core/in-world child c)
               seen (atom [])]
           (core/write! cx 2)
           (core/observe! cc (fn [v _] (swap! seen conj v)))
           (is (= [20] @seen) "the child's write invalidates the idle result")
           (is (= 10 (core/value c)) "the parent keeps its own")))))))

(deftest releasing-a-fork-leaves-an-untouched-inherited-source-to-its-parent
  ;; T21's handle revocation acts on the fork's own copy, never on the
  ;; basis row it shares with its parent
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [s (core/signal :b)
             c (core/fork! w)]
         (core/release-world! c)
         (is (= :b @s))
         (reset! s :c)
         (is (= :c @s))))
     (core/release-world! w))))

(deftest a-body-may-fork-another-world
  (checked
   (let [w (vworld) other (vworld)]
     (binding [core/*world* other] (core/signal 1))
     (binding [core/*world* w]
       (let [t (task (let [c (core/fork! other)]
                       (core/release-world! c)
                       :forked))]
         (is (= :forked (core/value t 2000 ::timeout)))
         (is (thrown? Exception (core/value (task (core/fork! w)) 2000 ::timeout))
             "its own world: refused, use the (fork) effect")))
     (core/release-world! other)
     (core/release-world! w))))

(deftest a-host-fork-may-name-its-owner
  ;; F2 with another owner: the fork outlives the world it copies and is
  ;; released with its owner
  (let [root (core/world)
        a (core/fork! root)
        x (binding [core/*world* a] (core/signal 1))
        b (core/fork! a {:owner root})
        c (core/fork! a)]
    (core/release-world! a)
    (Thread/sleep 50)
    (is (= 1 (core/value (core/in-world b x))) "b is owned by root: it outlives a")
    (is (thrown? Exception (core/value (core/in-world c x))) "c is owned by a: released with it")
    (core/release-world! root)
    (Thread/sleep 50)
    (is (thrown? Exception (core/value (core/in-world b x))) "released with its owner")
    (is (thrown? clojure.lang.ExceptionInfo (core/fork! root {:owner (core/world)})) "an unrelated owner")))

(defn- holding-the-gate
  "Starts a slice of `w` that holds its gate for `ms`; returns once it runs."
  [w ms]
  (let [entered (promise)]
    (future (binding [core/*world* w] (task (deliver entered true) (Thread/sleep ms))))
    (deref entered 1000 false)))

(deftest host-forks-of-a-busy-world-wait-for-their-fork
  ;; R5: a host fork is a host call; it used to return nil (and fail) when
  ;; another thread held the world's gate
  (let [w (core/world)]
    (holding-the-gate w 200)
    (let [forks (mapv deref (doall (repeatedly 8 #(future (core/fork! w)))))]
      (is (every? some? forks))
      (is (= 8 (count (set forks))))
      (run! core/release-world! forks))
    (core/release-world! w)))

(deftest a-body-forking-a-busy-world-is-refused
  ;; B7: a body of another world may not wait for the world it forks
  (let [w (core/world) other (core/world)]
    (holding-the-gate w 300)
    (let [r (core/value (binding [core/*world* other]
                          (task (try (core/fork! w) :forked
                                     (catch clojure.lang.ExceptionInfo e (:spindel/invalid (ex-data e))))))
                        2000 ::timeout)]
      (is (= :busy r)))
    (Thread/sleep 350)
    (is (= :forked (core/value (binding [core/*world* other]
                                 (task (core/release-world! (core/fork! w)) :forked))
                               2000 ::timeout))
        "an idle world forks at once")
    (core/release-world! other)
    (core/release-world! w)))

;; Rows inherited from the fork's basis must be resolved before they are written:
;; a basis row is shared with the other world.

(deftest a-computation-parked-at-the-fork-resumes-in-both-worlds
  (doseq [order [[:child :parent] [:parent :child]]]
    (testing (str "delivered " order)
      (checked
       (let [w (vworld)]
         (binding [core/*world* w]
           (let [d (core/deferred)
                 c (spin [:got (await d)])
                 seen-p (atom [])
                 _ (core/observe! c (fn [v _] (swap! seen-p conj v)))
                 child (core/fork! w)
                 seen-c (atom [])
                 _ (core/observe! (core/in-world child c) (fn [v _] (swap! seen-c conj v)))]
             (doseq [who order]
               (if (= who :child) (core/deliver! (core/in-world child d) :child) (core/deliver! d :parent)))
             (is (wait-until #(and (seq @seen-p) (seq @seen-c))))
             (is (= [[:got :parent]] @seen-p))
             (is (= [[:got :child]] @seen-c))
             (core/release-world! child)))
         (core/release-world! w))))))

(deftest a-mailbox-waiter-at-the-fork-is-served-in-both-worlds
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [mb (core/mailbox)
             t (task (core/take! mb))
             child (core/fork! w)]
         ((core/in-world child mb) :child)
         (mb :parent)
         (is (= :child (core/value (core/in-world child t) 1000 ::timeout)))
         (is (= :parent (core/value t 1000 ::timeout)))
         (core/release-world! child)))
     (core/release-world! w))))

(deftest a-run-retiring-in-a-fork-closes-only-the-fork-s-sources
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [box (atom nil)
             d (core/deferred)
             t (task (let [s (core/signal 0)] (reset! box s) (await d) :done))
             _ (wait-until #(some? @box))
             s @box
             child (core/fork! w)]
         (core/deliver! (core/in-world child d) :go)
         (is (= :done (core/value (core/in-world child t) 1000 ::timeout)))
         (core/write! s 1)
         (is (= 1 (core/value s)) "the parent's source stays open")
         (core/deliver! d :go)
         (is (= :done (core/value t 1000 ::timeout)))
         (core/release-world! child)))
     (core/release-world! w))))

(deftest an-explicit-scope-open-at-the-fork-closes-in-each-world
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [d (core/deferred)
             t (task (core/with-scope (let [v (await d)] (await (task [:sub v])))))
             child (core/fork! w)]
         (core/deliver! (core/in-world child d) :c)
         (is (= [:sub :c] (core/value (core/in-world child t) 1000 ::timeout)))
         (core/deliver! d :p)
         (is (= [:sub :p] (core/value t 1000 ::timeout)) "the child's scope close did not close the parent's")
         (core/release-world! child)))
     (core/release-world! w))))

(deftest a-readoption-in-a-fork-takes-over-the-inherited-handle
  ;; Z#29: `handles` counts live handle objects, at most one per row; an
  ;; adoption reuses it and adds 1 only with `handle-new` (from 0). A row
  ;; copied into a fork inherits its count but no handle object in the fork
  ;; (handles are per world). The fork's readoption makes the fork's handle
  ;; object, which takes over the inherited count: no second handle, no item.
  ;; Once that handle is collected the count reaches 0, so a child the fork's
  ;; computation no longer creates is removed there (§3.4).
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [s (core/signal 0)
             ids (atom [])
             c (spin (let [v (iv/get-new (track s))]
                       (if (< v 2)
                         (let [a (spin 1)]
                           (swap! ids conj (aget ^objects (core/row-of a) rw/ID))
                           (+ v (await a)))
                         v)))
             _ (core/observe! c (fn [_ _]))
             _ (is (= 1 (core/value c 1000 ::timeout)))
             child (core/fork! w)
             cc (core/in-world child c)
             proj #(core/host-call! child (fn [] (verify/projection child)))
             _ (core/observe! cc (fn [_ _]))]
         (core/write! (core/in-world child s) 1)
         (is (= 2 (core/value cc 1000 ::timeout)))
         (let [[a a'] @ids]
           (is (= a a') "the fork readopts the inherited child")
           ;; 0 only if a collection already dropped the fork's handle
           (let [n (get-in (proj) [:comps a :handles])]
             (is (= 0 n) (str "an inherited count is not the fork's (projected 0); got " n)))
           (is (not-any? #(= [:handle-new a] (:item %)) (verify/log child)))
           (core/write! (core/in-world child s) 2)
           (is (= 2 (core/value cc 1000 ::timeout)))
           (verify/gc-settle! child)
           ;; fork = snapshot: the readopted child was inherited (created
           ;; before the cut), so the fork keeps it until T21
           (is (some? (get-in (proj) [:comps a])) "the fork keeps its inherited child")
           (is (some? (get-in (core/host-call! w #(verify/projection w)) [:comps a])) "the parent's is untouched"))
         (core/release-world! child)))
     (core/release-world! w))))

(deftest a-readopted-handle-rebinds-into-the-creator-and-a-sibling
  ;; S1: the fork's rerun readopts the inherited child and returns a handle
  ;; whose row is the fork's own copy. The row was created by the root, so
  ;; the root and an untouched sibling (which inherited it) reach it through
  ;; that handle too, each with its own image: the copy keeps the creator's
  ;; row as its origin. Both modes.
  (doseq [opts [{} {:verify? true}]]
    (testing (pr-str opts)
      (let [w (core/world opts)]
        (binding [core/*world* w]
          (let [s (core/signal 0)
                box (atom nil)
                c (spin (let [v (iv/get-new (track s))]
                          (if (< v 2)
                            (let [a (spin 1)]
                              (reset! box a)
                              (+ v (await a)))
                            v)))
                _ (core/observe! c (fn [_ _]))
                _ (is (= 1 (core/value c 1000 ::timeout)))
                sibling (core/fork! w)
                child (core/fork! w)
                cc (core/in-world child c)
                _ (core/observe! cc (fn [_ _]))]
            (core/write! (core/in-world child s) 1)
            (is (= 2 (core/value cc 1000 ::timeout)))
            (let [a-child @box
                  copy (core/host-call! child #(core/row-of a-child))]
              (is (= 1 (core/value a-child 1000 ::timeout)))
              (is (not (identical? copy (rw/origin copy))) "the fork holds its own copy")
              (is (identical? (rw/origin copy) (core/host-call! w #(core/row-of (core/in-world w a-child))))
                  "whose origin is the root's own row")
              (is (= 1 (core/value (core/in-world w a-child) 1000 ::timeout)) "the creator reaches its row")
              (is (= 1 (core/value (core/in-world sibling a-child) 1000 ::timeout)) "so does an untouched sibling")
              (is (= 1 (core/value (core/resolve-ref w (core/world-ref a-child)) 1000 ::timeout)) "and a ref of it")
              (let [grandchild (core/fork! child)]
                (is (= 1 (core/value (core/in-world grandchild a-child) 1000 ::timeout)) "and the fork's own fork")
                (core/release-world! grandchild)))
            (core/release-world! child)
            (core/release-world! sibling)))
        (core/release-world! w)))))
