(ns org.replikativ.spindel.tests.fork-local-test
  "Z#77: a fork-local task (`task-with {:fork-local true}`) and every task
   its runs create under their scopes are retired in every fork of their
   world at the fork's first gate entry (T28): nothing of theirs runs there
   (no slice, finalizer, timer, resource), their tasks fail with ::forked
   (:spindel/fork-local) for the inherited waiters, and the sources their
   scopes own close. Everything else is inherited live.

   `*mark*` false runs the same scenarios with plain tasks: the assertions
   marked NEGATIVE then fail (today's inheritance), which is how each test is
   checked against the behaviour it changes."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [task task-with await]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.verify :as verify]))

(def ^:dynamic *mark* true)

(def ^:dynamic *divergences* nil)
(defn- vworld [] (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))
(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- wid [] (core/world-id (core/current-world)))
(defn- in-child? [c [_ id]] (= id (core/world-id c)))
(defn- settle [] (Thread/sleep 60))
(defn- done! [& ws]
  (doseq [w (reverse ws)] (core/release-world! w))
  (doseq [w ws] (is (true? (core/await-complete w 3000 ::timeout)))))

(defmacro ltask
  "A fork-local task, or a plain one when `*mark*` is false."
  [& body]
  `(task-with {:fork-local *mark*} ~@body))

(deftest a-local-loop-does-not-tick-in-a-fork
  (checked
   (doseq [entry [:task-start :swap-world :stream-append]]
     (testing (str "entered by " entry)
       (let [log (atom [])
             w (vworld)
             s (binding [core/*world* w] (core/stream))
             _ (binding [core/*world* w]
                 (ltask (loop [] (core/sleep 15) (swap! log conj [:tick (wid)]) (recur))))
             _ (Thread/sleep 50)
             c (core/fork! w)]
         (case entry
           :task-start (binding [core/*world* c] (task :x))
           :swap-world (core/swap-world! c assoc :x 1)
           :stream-append (core/append! (core/in-world c s) 1))
         (Thread/sleep 120)
         (is (not-any? #(in-child? c %) @log) "NEGATIVE: no tick in the child")
         (is (some #(= [:tick (core/world-id w)] %) @log) "the parent keeps ticking")
         (done! c w))))))

(deftest a-local-run-mid-offload-runs-nothing-in-a-fork
  (checked
   (let [log (atom [])
         w (vworld)
         entered (promise)
         reply (promise)
         h (binding [core/*world* w]
             (ltask (try (core/offload (fn [] (deliver entered true) (deref reply 15000 ::timeout)))
                         (swap! log conj [:replied (wid)])
                         (catch Throwable e (swap! log conj [:caught (wid) (ex-data e)]))
                         (finally (swap! log conj [:finally (wid)])))))
         _ (is (true? (deref entered 5000 false)) "the parent offload entered before the fork")
         c (core/fork! w)]
     (try
       (core/swap-world! c assoc :x 1)
       (let [r (try (core/value (core/in-world c h) 1000 ::timeout)
                    (catch clojure.lang.ExceptionInfo e (ex-data e)))]
         (is (= {:spindel/forked true :spindel/fork-local true} r) "NEGATIVE: the child's copy is retired"))
       (finally (deliver reply :reply)))
     (is (true? (core/await-joined h 5000 ::timeout)))
     (done! c w)
     (is (not-any? #(in-child? c %) @log) "NEGATIVE: no catch or finally in the child")
     (is (= [[:replied (core/world-id w)] [:finally (core/world-id w)]] @log) "the parent replies"))))

(deftest an-untouched-fork-runs-no-local-finalizer-at-release
  (checked
   (let [log (atom [])
         w (vworld)
         d (binding [core/*world* w] (core/deferred))
         _ (binding [core/*world* w]
             (ltask (try (await d) (finally (swap! log conj [:finally (wid)])))))
         _ (settle)
         c (core/fork! w)]
     (core/release-world! c)
     (is (true? (core/await-complete c 3000 ::timeout)))
     (is (not-any? #(in-child? c %) @log) "NEGATIVE: no finalizer in the released child")
     (core/deliver! d 1)
     (settle)
     (is (= [[:finally (core/world-id w)]] @log))
     (done! w))))

(deftest the-fork-effect-retires-local-siblings
  (checked
   (let [log (atom [])
         w (vworld)
         d (binding [core/*world* w] (core/deferred))
         _ (binding [core/*world* w]
             (ltask (try (await d) (finally (swap! log conj [:sibling-finally (wid)])))))
         _ (settle)
         child (promise)
         _ (binding [core/*world* w]
             (task (let [[side c] (core/fork)]
                     (if (= :parent side)
                       (do (deliver child c) (await d))   ; its scope owns the child (F2)
                       (swap! log conj [:child-side (wid)])))))
         c (deref child 1000 ::timeout)]
     (settle)
     (is (some #(= [:child-side (core/world-id c)] %) @log) "the forker resumes in the child")
     (core/release-world! c)
     (is (true? (core/await-complete c 3000 ::timeout)))
     (is (not-any? #(= [:sibling-finally (core/world-id c)] %) @log) "NEGATIVE: no sibling finalizer in the child")
     (core/deliver! d 1)
     (done! w))))

(deftest unmarked-work-is-inherited-live
  (checked
   (let [log (atom [])
         w (vworld)
         d (binding [core/*world* w] (core/deferred))
         h (binding [core/*world* w] (task (let [v (await d)] (swap! log conj [:got v (wid)]) v)))
         _ (binding [core/*world* w] (task (core/sleep 250) (swap! log conj [:timer (wid)])))
         _ (settle)
         c (core/fork! w)]
     (core/deliver! (core/in-world c d) 7)
     (is (= 7 (core/value (core/in-world c h) 1000 ::timeout)) "the child's copy resumes")
     (Thread/sleep 400)
     (is (some #(= [:got 7 (core/world-id c)] %) @log))
     (is (some #(= [:timer (core/world-id c)] %) @log) "the timer re-arms in the child")
     (core/deliver! d 1)
     (done! c w))))

(deftest cancel-before-the-first-turn-finds-the-task-retired
  (checked
   (let [log (atom [])
         w (vworld)
         d (binding [core/*world* w] (core/deferred))
         lh (binding [core/*world* w]
              (ltask (try (await d) (finally (swap! log conj [:loop-finally (wid)])))))
         _ (binding [core/*world* w]
             (task (try (await lh)
                        (catch Throwable e (swap! log conj [:waiter (wid) (ex-data e)])))))
         _ (settle)
         c (core/fork! w)]
     (core/cancel-task! (core/in-world c lh))
     (settle)
     (is (not-any? #(= [:loop-finally (core/world-id c)] %) @log) "NEGATIVE: no finalizer in the child")
     (is (some #(= [:waiter (core/world-id c) {:spindel/forked true :spindel/fork-local true}] %) @log)
         "NEGATIVE: the unmarked waiter gets ::forked (fork-local), not ::cancelled")
     (core/deliver! d 1)
     (done! c w))))

(deftest waiters-and-joins-in-the-fork
  (checked
   (let [w (vworld)
         d (binding [core/*world* w] (core/deferred))
         lh (binding [core/*world* w] (ltask (await d)))
         _ (settle)
         host-calls (atom 0)
         _ (core/value-async lh (fn [_ _] (swap! host-calls inc)))
         c (core/fork! w)
         joined (promise)]
     (core/on-joined (core/in-world c lh) #(deliver joined true))
     (is (true? (deref joined 1000 ::timeout)) "NEGATIVE: the retired task is complete in the child")
     (is (zero? @host-calls) "the parent's host wait is not called by the child")
     (is (= ::timeout (core/await-joined lh 50 ::timeout)) "the parent's task is unaffected")
     (core/deliver! d 1)
     (is (true? (core/await-joined lh 1000 ::timeout)))
     (settle)
     (is (= 1 @host-calls))
     (done! c w))))

(deftest the-mark-is-structured
  (checked
   (let [w (vworld)
         res (promise)
         _ (binding [core/*world* w]
             (task-with {:fork-local true}
                        (let [a (task 1)
                              b (core/with-scope (task 2))
                              comp-task (promise)
                              cr (core/spin (deliver comp-task (task 3)) 0)]
                          (await cr)
                          (deliver res [a b @comp-task])
                          (await (core/deferred)))))
         [a b ct] (deref res 1000 ::timeout)]
     (is (true? (core/fork-local? a)) "a child of a fork-local run")
     (is (true? (core/fork-local? b)) "a child inside its explicit scope")
     (is (false? (core/fork-local? ct)) "a task of a computation it created is not")
     (is (false? (core/fork-local? (binding [core/*world* w] (task 1)))))
     (testing "the option in a computation body is refused"
       (is (= :fork-local
              (:spindel/invalid
               (binding [core/*world* w]
                 (core/value (core/spin (try (task-with {:fork-local true} 1) nil
                                             (catch clojure.lang.ExceptionInfo e (ex-data e))))
                             1000 ::timeout))))))
     (testing "unknown options are refused"
       (is (thrown? clojure.lang.ExceptionInfo (binding [core/*world* w] (task-with {:nope 1} 1)))))
     (done! w))))

(deftest refusals
  (checked
   (let [w (vworld)]
     (testing "(fork) in a fork-local run"
       (is (= :fork-local
              (binding [core/*world* w]
                (core/value (task-with {:fork-local true}
                                       (try (core/fork) nil
                                            (catch clojure.lang.ExceptionInfo e (:spindel/invalid (ex-data e)))))
                            1000 ::timeout)))))
     (testing "detach of an unmarked task into a fork-local scope"
       (let [scope (promise) inner (promise) d (binding [core/*world* w] (core/deferred))]
         (binding [core/*world* w]
           (task-with {:fork-local true}
                      (let [s (core/open-scope!)] (deliver scope s) (await d) (core/close-scope-fx! s))))
         (binding [core/*world* w]
           (task (deliver inner (task (await d))) (await d)))
         (let [k (deref inner 1000 ::timeout)]
           (core/detach! k (deref scope 1000 ::timeout))
           (settle)
           (is (some #(and (= :detach (first (:item %))) (false? (:accepted %))) (verify/log w)) "refused")
           (is (false? (core/fork-local? k)) "it stays unmarked"))
         (core/deliver! d 1)))
     (testing "a local task detached to the root keeps its mark and is retired in a later fork"
       (let [log (atom []) inner (promise) d (binding [core/*world* w] (core/deferred))]
         (binding [core/*world* w]
           (task-with {:fork-local true}
                      (deliver inner (task (try (await d) (finally (swap! log conj [:fin (wid)])))))
                      (await d)))
         (let [k (deref inner 1000 ::timeout)]
           (core/detach! k (core/root-scope w))
           (is (true? (core/fork-local? k)))
           (let [c (core/fork! w)]
             (core/release-world! c)
             (is (true? (core/await-complete c 3000 ::timeout)))
             (is (not-any? #(= [:fin (core/world-id c)] %) @log))))
         (core/deliver! d 1)))
     (done! w))))

(deftest savepoints-of-a-local-run
  (checked
   (let [w (vworld)
         pubs (atom [])
         _ (core/install-handlers! w {:sp (fn [pub] (swap! pubs conj pub))})
         h (binding [core/*world* w] (task-with {:fork-local true} (inc (core/savepoint :sp 1))))]
     (settle)
     (let [pub (first @pubs)]
       (is (true? (:fork-local pub)))
       (is (= :fork-local (:spindel/invalid (try (core/instantiate pub) nil
                                                 (catch clojure.lang.ExceptionInfo e (ex-data e))))))
       (is (= :fork-local (:spindel/invalid (try (core/consume pub 1) nil
                                                 (catch clojure.lang.ExceptionInfo e (ex-data e))))))
       (core/resume! pub 41)
       (is (= 42 (core/value h 1000 ::timeout)) "in-place resume still works"))
     (done! w))))

(deftest forks-of-forks-and-instances
  (checked
   (testing "a fork entered, then forked: the grandchild retires what the child started"
     (let [log (atom [])
           w (vworld)
           d (binding [core/*world* w] (core/deferred))
           _ (binding [core/*world* w] (ltask (try (await d) (finally (swap! log conj [:a (wid)])))))
           _ (settle)
           c (core/fork! w)
           _ (binding [core/*world* c] (ltask (try (await (core/in-world c d)) (finally (swap! log conj [:b (wid)])))))
           _ (settle)
           gc (core/fork! c)]
       (core/release-world! gc)
       (is (true? (core/await-complete gc 3000 ::timeout)))
       (is (not-any? #(in-child? gc %) @log) "NEGATIVE")
       (core/deliver! (core/in-world c d) 1)
       (core/deliver! d 1)
       (settle)
       (is (= #{[:a (core/world-id w)] [:b (core/world-id c)]} (set @log)))
       (done! c w)))
   (testing "an instance of an unmarked publication retires a local sibling"
     (let [log (atom [])
           w (vworld)
           pubs (atom [])
           _ (core/install-handlers! w {:sp (fn [pub] (swap! pubs conj pub))})
           d (binding [core/*world* w] (core/deferred))
           _ (binding [core/*world* w] (ltask (try (await d) (finally (swap! log conj [:sib (wid)])))))
           _ (settle)
           h (binding [core/*world* w] (task (inc (core/savepoint :sp 1))))
           _ (settle)
           pub (first @pubs)
           inst (core/instantiate pub)]
       (core/activate! inst 10)
       (is (= 11 (core/value (core/in-world inst h) 1000 ::timeout)))
       (core/release-world! inst)
       (is (true? (core/await-complete inst 3000 ::timeout)))
       (is (not-any? #(in-child? inst %) @log) "NEGATIVE: the sibling is retired in the instance")
       (core/resume! pub 1)
       (core/deliver! d 1)
       (done! w)))))

(deftest sources-of-the-subtree-close-in-the-fork
  (checked
   (let [w (vworld)
         mb (promise)
         d (binding [core/*world* w] (core/deferred))
         _ (binding [core/*world* w]
             (ltask (deliver mb (core/mailbox)) (await d)))
         m (deref mb 1000 ::timeout)
         taker (binding [core/*world* w]
                 (task (try (core/take! m) (catch Throwable e (ex-data e)))))
         _ (settle)
         c (core/fork! w)]
     (core/swap-world! c assoc :x 1)
     (is (= {:spindel/closed true} (core/value (core/in-world c taker) 1000 ::timeout))
         "NEGATIVE: the subtree's mailbox closes in the child, its taker wakes")
     (is (= ::timeout (core/value taker 50 ::timeout)) "the parent's taker still waits")
     (core/post! m :x)
     (is (= :x (core/value taker 1000 ::timeout)))
     (core/deliver! d 1)
     (done! c w))))

(deftest a-mergeable-fork-merges-once-its-inherited-local-run-is-retired
  ;; the child is entered by the write and the seal before merge! (T28 runs
  ;; there), so this covers the retirement before the merge, not a raw
  ;; two-world entry of a never-entered child
  (checked
   (let [w (vworld)
         sig (binding [core/*world* w] (core/signal 0))
         d (binding [core/*world* w] (core/deferred))
         _ (binding [core/*world* w] (ltask (await d)))
         _ (settle)
         c (core/fork! w {:mergeable? true})]
     (core/write! (core/in-world c sig) 5)
     (core/seal! c)
     (is (true? (core/merge! w c)) "NEGATIVE: quiescent once its local run is retired")
     (core/deliver! d 1)
     (done! w))))

(deftest census-after-retirement
  (checked
   (let [w (vworld)
         d (binding [core/*world* w] (core/deferred))
         hs (binding [core/*world* w] (vec (for [_ (range 20)] (ltask (core/with-scope (await d))))))]
     (settle)
     (dotimes [_ 50]
       (let [c (core/fork! w)]
         (core/swap-world! c assoc :x 1)
         (core/release-world! c)
         (is (true? (core/await-complete c 3000 ::timeout)))))
     (core/deliver! d 1)
     (doseq [h hs] (is (true? (core/await-joined h 1000 ::timeout))))
     (done! w))))

(deftest stress-forks-race-local-completions
  (checked
   (dotimes [i 100]
     (let [log (atom [])
           w (vworld)
           _ (binding [core/*world* w]
               (ltask (try (core/offload (fn [] (Thread/sleep (rand-int 3)) :x))
                           (core/sleep (rand-int 3))
                           (finally (swap! log conj [:fin (wid)])))))
           _ (Thread/sleep (rand-int 4))
           c (core/fork! w)]
       (when (even? i) (core/swap-world! c assoc :x 1))
       (done! c w)
       (is (not-any? #(in-child? c %) @log) "NEGATIVE")))))

(defn- waiters [c h]
  (core/host-call! c #(.size ^java.util.ArrayDeque
                       (aget ^objects (core/row-of (core/in-world c h)) org.replikativ.spindel.impl.rows/X-WAITERS))))

(deftest a-retired-consuming-waiter-leaves-the-fifo
  (checked
   (let [w (vworld)
         m (binding [core/*world* w] (core/mailbox))
         sem (binding [core/*world* w] (core/semaphore 1))
         d (binding [core/*world* w] (core/deferred))
         _ (binding [core/*world* w] (task (core/acquire! sem) (await d) (core/sem-release! sem)))   ; holds the permit
         _ (settle)
         _ (binding [core/*world* w] (ltask (core/take! m)))
         _ (binding [core/*world* w] (ltask (core/acquire! sem)))
         _ (settle)
         c (core/fork! w)]
     (core/swap-world! c assoc :x 1)
     (is (zero? (waiters c m)) "NEGATIVE: the mailbox FIFO lets go of the retired taker")
     (is (zero? (waiters c sem)) "NEGATIVE: the semaphore FIFO lets go of the retired acquirer")
     (is (= 1 (waiters w m)) "the parent's taker still waits")
     (core/post! m :x)
     (core/deliver! d 1)
     (done! c w))))

(deftest a-collected-alias-in-an-untouched-fork-does-nothing
  ;; fork = snapshot: an alias of an inherited row carries no allowance, so
  ;; its collection enters no world (no T19, no item before T28)
  (checked
   (let [w (vworld)
         s (binding [core/*world* w] (core/signal 0))
         d (binding [core/*world* w] (core/deferred))
         _ (binding [core/*world* w] (ltask (await d)))
         _ (settle)
         c (core/fork! w)
         a ((fn [] (hs/weak (core/in-world c s))))]   ; an alias nobody keeps
     (loop [i 0]
       (when (and (< i 100) (some? (hs/deref-weak a)))
         (System/gc) (Thread/sleep 20) (recur (inc i))))
     (is (nil? (hs/deref-weak a)) "the alias was collected")
     (Thread/sleep 50)
     (is (empty? (verify/log c)) "nothing entered the fork")
     (core/deliver! d 1)
     (done! c w))))
