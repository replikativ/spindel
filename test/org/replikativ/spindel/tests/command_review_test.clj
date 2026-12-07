(ns org.replikativ.spindel.tests.command-review-test
  "Witnesses for the review of the command-outcome change (#451): each
   failed before its fix."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task await]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defn- queued [w] (count (seq (rw/g w rw/W-INGRESS))))

(defn- instance
  "An unborn instance of a savepoint of a fresh world, and a handle in it of
   a signal the world made before the savepoint."
  []
  (let [w (core/world {:verify? true}) pubs (atom [])
        s (core/signal w 0)]
    (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
    (core/with-world w (task (core/savepoint :s nil)))
    (assert (wait-until #(seq @pubs)))
    (let [i (core/instantiate (first @pubs))]
      [w i (core/in-world i s)])))

(defn- released? [e] (= ::core/released (:type (ex-data e))))

(deftest t21-routes-before-the-operand-of-value-async
  (testing "the calling thread processes its own item behind the release: it throws"
    (let [[w i h] (instance)
          lk (rw/g i rw/W-LOCK)
          calls (atom 0)]
      (hs/lock! lk)
      (try (future (core/release-world! i))
           (is (wait-until #(= 1 (queued i))) "the release is queued")
           (finally (hs/unlock! lk)))
      (is (= ::core/released (try (core/value-async h (fn [_ _] (swap! calls inc))) :returned
                                  (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))
      (Thread/sleep 30)
      (is (zero? @calls))
      (core/release-world! w)))
  (testing "another drainer decides: value-async's callback and demand!'s :on-error get ::released"
    (let [[w i h] (instance)
          lk (rw/g i rw/W-LOCK)
          got (promise) err (promise)]
      (hs/lock! lk)
      (try (future (core/release-world! i))
           (is (wait-until #(= 1 (queued i))))
           (is (fn? (deref (future (core/value-async h (fn [v _] (deliver got v)))) 2000 ::timeout)))
           (deref (future (comb/demand! h {:on-error #(deliver err %)})) 2000 ::timeout)
           (is (wait-until #(= 3 (queued i))))
           (finally (hs/unlock! lk)))
      (#'engine/process! i)
      (is (released? (deref got 2000 nil)))
      (is (released? (deref err 2000 nil)))
      (core/release-world! w)))
  (testing "a registration behind T21 whose handle is released before its item"
    (let [[w i h] (instance)
          lk (rw/g i rw/W-LOCK)
          got (promise)]
      (hs/lock! lk)
      (try (future (core/release-world! i))
           (is (wait-until #(= 1 (queued i))))
           (deref (future (core/value-async h (fn [v _] (deliver got v)))) 2000 ::timeout)
           (is (wait-until #(= 2 (queued i))))
           (core/release! h)
           (finally (hs/unlock! lk)))
      (#'engine/process! i)
      (is (released? (deref got 2000 nil)))
      (core/release-world! w))))

(deftest on-joined-across-the-completion-cut
  ;; JVM: completion may clear the handle's anchor between two reads; the
  ;; anchor is read once (simulated: the first read sees the world, every
  ;; later one sees it let go)
  (let [w (core/world) t (core/with-world w (task :done))]
    (is (= :done (core/value t 2000 ::timeout)))
    (core/release-world! w)
    (is (true? (core/await-complete w 2000 ::timeout)))
    (let [n (atom 0) joined (promise)]
      (with-redefs [engine/anchor-world (fn [_] (when (= 1 (swap! n inc)) w))]
        (is (= :returned (try (core/on-joined t #(deliver joined true)) :returned
                              (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))))
      (is (true? (deref joined 2000 false)) "joined: the task is complete"))))

(defn- entries [w tag]
  (keep (fn [{:keys [item accepted reason]}] (when (= tag (first item)) [accepted reason])) (verify/log w)))

(deftest the-cleanup-exception-is-per-command
  ;; Z#40: a finalizer of a cancelled run after T21 still delivers; it may
  ;; not invalidate a computation, detach a task or append to a stream: each
  ;; is the refused command (:released), not a throw
  (let [w (core/world {:verify? true})
        d (core/deferred w)
        st (core/stream w)
        c (core/with-world w (spin 1))
        t2 (core/with-world w (task (await (core/deferred))))
        out (promise)
        status (fn [f] (try (f) (catch Exception e [(:type (ex-data e)) (:reason (ex-data e))])))
        _ (core/with-world w
            (task (try (await (core/deferred))
                       (finally
                         (deliver out [(status #(core/deliver! d :fin))
                                       (status #(core/rerun! c))
                                       (status #(core/detach! t2))
                                       (status #(core/append! st 1))])))))]
    (Thread/sleep 50)
    (core/release-world! w)
    (is (= [true false false false] (deref out 2000 ::timeout)))
    ;; the delivery reaches a row nothing retains after T21: no item (Z#40)
    (is (= [[false :released]] (entries w :rerun)))
    (is (= [[false :released]] (entries w :detach)))
    (is (= [[false :released]] (entries w :append)))))

(deftest sealed-activation-and-detach
  (testing "activate! of a sealed unborn instance: refused at admission"
    (let [[w i] (instance)]
      (core/seal! i)
      (is (= ::core/sealed (try (core/activate! i 1) :returned (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))
      (is (true? (core/sealed? i)))
      (core/release-world! w)))
  (testing "... and in the item when the seal landed while it was queued"
    (let [[w i] (instance)
          lk (rw/g i rw/W-LOCK)]
      (hs/lock! lk)
      (let [sealing (future (core/seal! i))
            _ (is (wait-until #(= 1 (queued i))))
            r (future (core/activate! i 1))]
        (is (wait-until #(= 2 (queued i))))
        (hs/unlock! lk)
        (#'engine/process! i)
        (deref sealing 2000 nil)
        (is (nil? (deref r 2000 ::timeout)))
        (is (= [false :sealed] ((juxt :accepted :reason) (last (verify/log i)))))
        (core/release-world! w))))
  (testing "detach! in a sealed world from the host: refused at admission"
    (let [w (core/world {:verify? true})
          t (core/with-world w (task (await (core/deferred))))]
      (core/seal! w)
      (is (= ::core/sealed (try (core/detach! t) :returned (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))
      (core/unseal! w)
      (core/release-world! w)))
  (testing "an unborn instance without a pending ID: :missing"
    (let [[w i] (instance)]
      (aset ^objects i rw/W-PENDING-ACT nil)
      (is (false? (core/activate! i 1)))
      (is (= :missing (:reason (last (verify/log i)))))
      (core/release-world! w))))

(deftest a-pending-world-ref-does-not-retain-the-handle
  ;; the ref links only its creation's verification record, never the
  ;; creating handle's cell, whose carrier ends the generation when collected
  (doseq [verify? [false true]]
    (testing (if verify? "verify mode" "production")
      (let [queued (atom clojure.lang.PersistentQueue/EMPTY)
            executor (reify java.util.concurrent.Executor (execute [_ f] (swap! queued conj f)))
            drain! #(loop [] (when-let [^Runnable f (peek @queued)] (swap! queued pop) (.run f) (recur)))
            w (core/world {:inline? false :executor executor :verify? verify?})
            r (let [h (core/with-world w (core/signal :value))]
                (core/world-ref h))]
        (drain!)
        (let [row (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Ref r) 0)
              ^java.lang.ref.WeakReference carrier (aget ^objects (aget ^objects row rw/HREF) 5)]
          (is (some? row) "bound")
          (is (loop [n 0] (cond (nil? (.get carrier)) true (> n 50) false
                                :else (do (System/gc) (Thread/sleep 10) (recur (inc n)))))
              "only the ref is kept: the handle's carrier is collected"))
        (is (some? r))
        (core/release-world! w)
        (drain!)))))

;; ---------------------------------------------------------------------------
;; Review round 2 (c058cf88)

(defn- outcome
  "[condition-type reason] of what `(f)` threw, or [:returned value]."
  [f]
  (try [:returned (f)]
       (catch clojure.lang.ExceptionInfo e [(:type (ex-data e)) (:reason (ex-data e))])))

(deftest a-swap-decides-against-the-world-its-updater-left
  (testing "an updater that seals the world: the write is refused :sealed"
    (let [w (core/world {:verify? true})
          s (core/signal w 0)]
      (is (= [::core/sealed nil] (outcome #(swap! s (fn [v] (core/seal! w) (inc v))))))
      (is (= 0 (core/value s)) "unchanged")
      (is (= [[false :sealed]] (entries w :write)))
      (core/release-world! w)))
  (testing "a closed source is refused before the updater runs"
    (let [w (core/world {:verify? true})
          s (core/value (core/with-world w (task (core/signal 0))) 2000 ::timeout)
          ran (atom false)]
      (is (wait-until #(false? (core/write! s 1))) "closed once its owner retired")
      (is (= [::core/closed nil] (outcome #(swap! s (fn [_] (reset! ran true) (throw (ex-info "updater" {})))))))
      (is (false? @ran))
      (core/release-world! w))))

(deftest a-queued-swap-throws-its-refusal
  ;; JVM swap! returns the new value, so it waits for its decision and throws
  ;; a refusal another drainer decided; the refusal is journaled once
  (let [w (core/world {:verify? true})
        s (core/signal w 0)
        lk (rw/g w rw/W-LOCK)]
    (hs/lock! lk)
    (let [r (try (future (core/seal! w))
                 (assert (wait-until #(= 1 (queued w))))
                 (let [r (future (outcome #(swap! s inc)))]
                   (is (wait-until #(= 2 (queued w))) "the swap is queued behind the seal")
                   r)
                 (finally (hs/unlock! lk)))]
      (#'engine/process! w)
      (is (= [::core/sealed nil] (deref r 2000 ::timeout)))
      (is (= [[false :sealed]] (entries w :write)) "one journaled refusal")
      (is (= 0 (core/value s))))
    (core/release-world! w)))

(deftest on-joined-delivers-across-a-refused-creation
  ;; release, then a task creation (refused: its handle stays unbound), then
  ;; the join, all queued: the join meets a complete world and delivers
  (let [w (core/world)
        lk (rw/g w rw/W-LOCK)
        called (promise)]
    (hs/lock! lk)
    (try (future (core/release-world! w))
         (assert (wait-until #(= 1 (queued w))))
         (let [h (deref (future (core/with-world w (task 1))) 2000 ::timeout)]
           (assert (wait-until #(= 2 (queued w))))
           (is (fn? (deref (future (core/on-joined h #(deliver called true))) 2000 ::timeout)))
           (is (wait-until #(= 3 (queued w)))))
         (finally (hs/unlock! lk)))
    (#'engine/process! w)
    (is (true? (deref called 2000 ::timeout)))))

;; ---------------------------------------------------------------------------
;; Review round 3 (2148018e)

(defmacro ^:private effect-outcome
  "[condition-type reason] of what the body effect `form` failed with, or
   [:returned value] (lexical in the body, unlike `outcome`'s thunk)."
  [form]
  `(try [:returned ~form]
        (catch clojure.lang.ExceptionInfo e# [(:type (ex-data e#)) (:reason (ex-data e#))])))

(deftest every-handle-operation-compares-families-before-the-cell
  ;; §4.4 handle admission: from a body of family B (or naming world B), a
  ;; handle of family A fails :lineage, live or released, of any kind; in
  ;; its own family the released cell decides
  (let [a (core/world) b (core/world)
        st (core/stream a)
        src {:signal (core/signal a 0) :deferred (core/deferred a) :mailbox (core/mailbox a)
             :semaphore (core/semaphore a 1) :stream st :position (core/position st)
             :task (core/with-world a (task (core/sleep 60000))) :computation (core/with-world a (spin 1))}
        handle (fn [k released?] (cond-> (core/in-world a (src k)) released? (doto core/release!)))
        host [[:write! :signal #(core/write! % 1)] [:reset! :signal #(reset! % 1)] [:swap! :signal #(swap! % inc)]
              [:swap-changed! :signal #(core/swap-changed! % inc)] [:swap-deltas! :signal #(core/swap-deltas! % identity)]
              [:value-async :signal #(core/value-async % (fn [& _]))] [:observe! :signal #(core/observe! % (fn [& _]))]
              [:add-watch :signal #(add-watch % ::k (fn [& _]))] [:remove-watch :signal #(remove-watch % ::k)]
              [:pin! :signal core/pin!] [:unpin! :signal core/unpin!] [:release! :signal core/release!]
              [:world-ref :signal core/world-ref] [:handle-kind :signal engine/handle-kind]
              [:reset! :deferred #(reset! % 1)] [:deliver! :deferred #(core/deliver! % 1)] [:invoke :deferred #(% 1)]
              [:post! :mailbox #(core/post! % 1)] [:invoke :mailbox #(% 1)]
              [:release-permit! :semaphore core/release-permit!] [:permits :semaphore engine/permits]
              [:append! :stream #(core/append! % 1)] [:close! :stream core/close!] [:position :stream core/position]
              [:ready? :position core/ready?] [:position-id :position core/position-id] [:seq/map :position #(core/map inc %)]
              [:rerun! :computation core/rerun!] [:demand! :computation comb/demand!]
              [:cancel-task! :task core/cancel-task!] [:fork-local? :task core/fork-local?] [:detach! :task core/detach!]
              [:on-joined :task #(core/on-joined % (fn [& _]))]]
        effects [[:await :deferred #(task (effect-outcome (await %)))] [:await :task #(task (effect-outcome (await %)))]
                 [:await :computation #(task (effect-outcome (await %)))] [:track :signal #(task (effect-outcome (core/track %)))]
                 [:take! :mailbox #(task (effect-outcome (core/take! %)))]
                 [:acquire! :semaphore #(task (effect-outcome (core/acquire! %)))]]
        lineage [::core/invalid :lineage]]
    (doseq [released? [false true]
            :let [label #(str (name %1) " " (name %2) (when released? ", released"))]]
      ;; operands are made (and released) outside B: only `f` runs there
      (doseq [[op k f] host :let [h (handle k released?)]]
        (is (= lineage (core/value (core/with-world b (task (outcome #(f h)))) 2000 ::timeout)) (label op k)))
      (doseq [[op k f] effects :let [h (handle k released?)]]
        (is (= lineage (core/value (core/with-world b (f h)) 2000 ::timeout)) (label op k)))
      (let [h (handle :signal released?)]
        (is (= lineage (outcome #(core/in-world b h))) (label :in-world :signal))
        (is (= lineage (outcome #(core/with-world b (engine/handle-kind h)))) (label :handle-kind-in :signal))))
    ;; within its family the operation's own target decides
    (let [pending (let [lk (rw/g a rw/W-LOCK)]
                    (hs/lock! lk)
                    (try (let [h (deref (future (core/signal a 0)) 2000 ::timeout)]
                           (assert (wait-until #(= 1 (queued a))))
                           (core/value (core/with-world b (task (outcome #(core/handle? (core/in-world a h))))) 2000 ::timeout))
                         (finally (hs/unlock! lk) (#'engine/process! a))))
          after-completion (let [c (core/world)
                                 h (doto (core/signal c 0) core/release!)]
                             (core/release-world! c)
                             (assert (wait-until #(core/complete? c)))
                             (outcome #(core/release! h)))]
      (doseq [[what actual expected]
              [["a released handle" (outcome #((handle :deferred true) 1)) [::core/released nil]]
               ["a second release" (outcome #(core/release! (handle :signal true))) [:returned nil]]
               ["a second release after its world completed" after-completion [:returned nil]]
               ["in-world naming the creating world of a queued creation, from another family's body"
                pending [:returned true]]]]
        (is (= expected actual) what)))
    (core/release-world! a) (core/release-world! b)))

(deftest a-release-flip-is-recorded-after-its-world-completed
  ;; release! pauses after flipping the slot; the queued write is refused
  ;; :released-handle and the world completes (letting go of the handles'
  ;; anchor) before release! records the flip: it is recorded through the
  ;; handle's family
  (let [w (core/world {:verify? true})
        s (core/signal w 0)
        ^objects cell (.-cell ^org.replikativ.spindel.impl.engine.Handle s)
        lk (rw/g w rw/W-LOCK)
        paused (promise) resume (promise)
        releaser (atom nil)
        anchor-world @#'engine/anchor-world
        intern-handle! @#'engine/intern-handle!
        ;; the first call after the flip, on the releasing thread, waits
        pause (fn [x] (when (and (identical? (Thread/currentThread) @releaser) (identical? x s)
                                 (identical? @#'engine/released-slot (aget cell 3)) (not (realized? paused)))
                        (deliver paused true)
                        (deref resume 2000 nil)))]
    (with-redefs-fn {#'engine/anchor-world (fn [h] (pause h) (anchor-world h))
                     #'engine/intern-handle! (fn [fam x] (pause x) (intern-handle! fam x))}
      (fn []
        (hs/lock! lk)
        (let [write (try (let [f (future (core/write! s 1))] (assert (wait-until #(= 1 (queued w)))) f)
                         (finally (hs/unlock! lk)))
              release (future (reset! releaser (Thread/currentThread)) (core/release! s))]
          (is (true? (deref paused 2000 false)) "release! flipped the slot and paused")
          (#'engine/process! w)
          (is (nil? (deref write 2000 ::timeout)))
          (core/release-world! w)
          (is (wait-until #(nil? (anchor-world s))) "completion let go of the anchor")
          (deliver resume true)
          (deref release 2000 ::timeout)
          (let [[_ _ reason hid st] (:item (first (filter #(= :refused-local (first (:item %))) (verify/log w))))]
            (is (= :released-handle reason))
            (is (some #(and (= [:h-release hid] (take 2 %)) (< (nth % 2) st)) (verify/handle-events w))
                "the flip is recorded, stamped before the refusal's probe")))))))
