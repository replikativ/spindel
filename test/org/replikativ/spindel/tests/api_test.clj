(ns org.replikativ.spindel.tests.api-test
  "M6 phase A: host calls, world state, refs, atoms (.internal/m6-phase-a-design.md)."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.core :as core :refer [spin task track await]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- outcome [h]
  (try [:ok (core/value h 1000 ::timeout)] (catch Exception e [:err (ex-data e)])))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 500) false :else (do (Thread/sleep 5) (recur (inc n))))))

;; --- R5 host-call! / send-world!, R7 value guard

(deftest host-call-returns-and-guards
  (checked
   (let [w (vworld) other (vworld)]
     (core/with-world w
       (is (= 42 (core/host-call! w (fn [] 42))) "a host item's value")
       (is (= [:ok :inside] (outcome (task (core/host-call! (core/current-world) (fn [] :inside)))))
           "inside its own world it runs at once")
       (is (= :host-call
              (:reason (second (outcome (task (core/host-call! other (fn [] 1)))))))
           "waiting on another world from a body is refused (B7)")
       (let [x (core/signal other 0)]
         (is (= [:ok nil] (outcome (task (core/send-world! other #(core/write! x 7))))))
         (is (wait-until #(= 7 (core/value x))) "send-world! enqueues and the item runs later"))))))

(deftest value-in-a-callback-is-refused
  (checked
   (let [w (vworld) seen (promise)]
     (core/with-world w
       (let [x (core/signal 1)
             c (spin (* 2 (iv/get-new (track x))))]
         (core/observe! c (fn [_ _] (deliver seen (try (core/value x) :read (catch Exception e (ex-message e))))))
         (is (re-find #"processing a world" (str (deref seen 1000 nil)))))))))

;; --- R1 world state and refs

(deftest world-state-forks-by-value
  (checked
   (let [w (vworld)]
     (core/assoc-in-world! w [:room :name] "a")
     (is (= {:room {:name "a"}} (core/world-state w)))
     (let [c (core/fork! w)]
       (core/assoc-in-world! c [:room :name] "b")
       (is (= "a" (core/get-in-world w [:room :name])) "the parent is unchanged")
       (is (= "b" (core/get-in-world c [:room :name])) "the child has its own")
       (core/update-in-world! w [:n] (fnil inc 0))
       (is (nil? (core/get-in-world c [:n])) "no write propagates after the fork")))))

(deftest world-state-refuses-handles-and-resolves-refs
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [x (core/signal 1)]
         (is (= :world-state (:reason (try (core/assoc-in-world! w [:x] x) nil
                                           (catch Exception e (ex-data e))))))
         (core/assoc-in-world! w [:x] (core/world-ref x))
         (let [c (core/fork! w)
               cx (core/resolve-ref c (core/get-in-world c [:x]))]
           (core/write! cx 2)
           (is (= 2 (core/value cx)) "the ref resolves to the child's copy")
           (is (= 1 (core/value (core/resolve-ref w (core/get-in-world w [:x])))) "the parent's is unchanged")))))))

(deftest world-state-in-a-body-acts-on-the-slice-world
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [t (task (core/swap-world! (core/current-world) assoc :from :task) :done)]
         (is (= [:ok :done] (outcome t)))
         (is (= :task (core/get-in-world w [:from]))))))))

;; --- R6 atoms

(deftest atoms-have-atom-semantics
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [a (core/atom 0)]
         (is (= 1 (swap! a inc)))
         (is (= 11 (swap! a + 10)))
         (is (= 0 (reset! a 0)))
         (is (true? (compare-and-set! a 0 5)))
         (is (false? (compare-and-set! a 0 6)))
         (is (= [5 6] (swap-vals! a inc)))
         (is (= 6 @a)))))))

(deftest atoms-are-fork-safe
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [a (core/atom :parent)
             c (core/fork! w)]
         (core/with-world c
           (reset! a :child)
           (is (= :child @a)))
         (is (= :parent @a) "the parent keeps its value")
         (let [b (core/atom 1)]
           (core/with-world c
             (is (= :missing-state (try @b nil (catch Exception e (:reason (ex-data e)))))
                 "an atom made after the fork has no state in the child"))))))))

(deftest atoms-in-a-forked-body
  ;; the body copied into a fork acts on the fork's atom value
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [a (core/atom 0)
             out (promise)
             gate (core/deferred)
             t (task (let [[side child] (core/fork)]
                       (swap! a + (if (= side :child) 100 1))
                       (when (= side :parent) (deliver out child) (await gate))
                       @a))
             child (deref out 1000 nil)]
         (is (= [:ok 100] (outcome (core/in-world child t))) "the child's copy")
         (core/deliver! gate :go)
         (is (= [:ok 1] (outcome t)) "the parent's own"))))))

;; --- R8 signal reset!/swap!, invokable deferreds and mailboxes, semaphore parity

(deftest signals-reset-and-swap
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [x (core/signal 1)
             c (spin (* 10 (iv/get-new (track x))))
             seen (atom [])]
         (core/observe! c (fn [v _] (swap! seen conj v)))
         (is (= 5 (reset! x 5)))
         (is (= 6 (swap! x inc)))
         (is (= 8 (swap! x + 2)))
         (is (true? (compare-and-set! x 8 9)))
         (is (false? (compare-and-set! x 8 10)))
         (is (= 9 @x))
         (is (= [10 50 60 80 90] @seen) "every write is a T2 with its delivery")
         (is (= :swap (:reason (try (swap! (core/deferred) inc) nil (catch Exception e (ex-data e)))))
             "swap! is for signals and cells"))))))

(deftest invokable-deferreds-and-mailboxes
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred) mb (core/mailbox)
             t (task [(await d) (core/take! mb)])]
         (is (true? (d :first)) "the first delivery wins")
         (is (false? (d :second)) "later ones do not")
         (is (true? (mb :msg)) "a post's status")
         (is (= [:ok [:first :msg]] (outcome t))))))))

(deftest semaphores-have-a-maximum
  ;; Z#62: (semaphore n) starts with n permits and never exceeds n
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/semaphore 1)]
         (is (= [:ok :acquired] (outcome (task (core/acquire! s)))))
         (core/release-permit! s)
         (is (false? (core/release-permit! s)) "a release at the maximum is refused (Q9)")
         (is (= [:release :over-release] ((juxt (comp first :item) :reason) (last (verify/log w)))))
         (is (= 1 (core/permits s)))
         (is (= [:ok :acquired] (outcome (task (core/acquire! s)))))
         (is (= :pending (core/value (task (core/acquire! s)) 100 :pending))
             "only one permit existed, so a third acquire waits"))))))

;; --- R2 external waits

(defn- census [w]
  (core/host-call! w #(frequencies (map (fn [r] (aget ^objects r org.replikativ.spindel.impl.rows/TYPE))
                                        (vals (aget ^objects w org.replikativ.spindel.impl.rows/W-REG))))))

(defn- runs-and-res [w]
  (let [c (census w)]
    [(get c org.replikativ.spindel.impl.rows/T-RUN 0) (get c org.replikativ.spindel.impl.rows/T-RES 0)]))

(deftest external-completes-from-any-thread
  (checked
   (let [w (vworld) cb (promise)]
     (core/with-world w
       (let [t (task (inc (core/external (fn [complete!] (deliver cb complete!) nil))))
             complete! (deref cb 1000 nil)]
         @(future (complete! 41))
         (complete! 99)                                      ; a second completion does nothing
         (is (= [:ok 42] (outcome t)))
         (is (wait-until #(= [0 0] (runs-and-res w))) "joined and retired"))))))

(deftest external-errors-and-throws
  (checked
   (let [w (vworld) cb (promise)]
     (core/with-world w
       (let [t (task (core/external (fn [complete!] (deliver cb complete!) nil)))]
         ((deref cb 1000 nil) (ex-info "io failed" {:io true}) true)
         (is (= [:err {:io true}] (outcome t))))
       (is (= [:err {:reg true}]
              (outcome (task (core/external (fn [_] (throw (ex-info "no" {:reg true})))))))
           "a throwing registration fails the effect")))))

(deftest external-cancel-protocol
  (checked
   (let [w (vworld) cancels (atom []) cbs (atom [])]
     (core/with-world w
       (testing ":joined from the cancel fn joins at once"
         (let [t (task (core/external (fn [c] (swap! cbs conj c) (fn [] (swap! cancels conj :a) :joined))))]
           (is (wait-until #(= 1 (count @cbs))))
           (core/cancel-task! t)
           (is (= [:a] @cancels))
           (is (wait-until #(= [0 0] (runs-and-res w))) "joined without a completion")
           ((first @cbs) :late)                              ; a completion after joining does nothing
           (is (= ::core/cancelled (:type (second (outcome t)))))))
       (testing "otherwise the physical completion joins"
         (let [t (task (core/external (fn [c] (swap! cbs conj c) (fn [] (swap! cancels conj :b) :in-flight))))]
           (is (wait-until #(= 2 (count @cbs))))
           (core/cancel-task! t)
           (Thread/sleep 20)
           (is (= [1 1] (runs-and-res w)) "the run waits in cleanup for the in-flight operation")
           ((second @cbs) :done)
           (is (wait-until #(= [0 0] (runs-and-res w))) "the completion joined it")))))))

(deftest external-in-a-fork-is-dormant
  ;; §8.1: an inherited external wait fails with ::forked in the child; the
  ;; child's copy holds no controller of the parent (F1)
  (checked
   (let [w (vworld) cb (promise)]
     (core/with-world w
       (let [t (task (try (core/external (fn [c] (deliver cb c) nil))
                          (catch Exception e (if (= ::core/forked (:type (ex-data e))) :forked (throw e)))))
             complete! (deref cb 1000 nil)
             c (core/fork! w)]
         (is (= [:ok :forked] (outcome (core/in-world c t))))
         (complete! :parent-value)
         (is (= [:ok :parent-value] (outcome t)) "the parent's completion is its own"))))))

;; --- R3 custom effects

(core/defeffect choose [[options] ctx]
  [:value (first options)])

(core/defeffect fail-with [[msg] _]
  [:error (ex-info msg {:custom true})])

(core/defeffect later [[v] _]
  [:external (fn [complete!] (future (complete! v)) nil)])

(core/defeffect ask [[q] _]
  [:savepoint :ask q])

(core/defeffect where [_ ctx]
  [:value (select-keys ctx [:effect :site])])

(deftest custom-effects-return-ops
  (checked
   (let [w (vworld) pubs (atom [])]
     (core/install-handlers! w {:ask (fn [p] (swap! pubs conj p))})
     (core/with-world w
       (is (= [:ok :a] (outcome (task (choose [:a :b])))) "[:value v]")
       (is (= [:err {:custom true}] (outcome (task (fail-with "boom")))) "[:error e]")
       (is (= [:ok 7] (outcome (task (later 7)))) "[:external f]")
       (let [t (task (inc (ask 41)))]
         (is (wait-until #(seq @pubs)))
         (is (= 41 (:payload (first @pubs))) "[:savepoint site payload]")
         (core/resume! (first @pubs) 41)
         (is (= [:ok 42] (outcome t))))
       (testing "ctx carries the effect and a site stable per call site"
         (let [f (fn [] (task [(where) (where)]))
               [[a b]] [(second (outcome (f)))]
               [[c _]] [(second (outcome (f)))]]
           (is (= `where (:effect a)))
           (is (not= (:site a) (:site b)) "two call sites")
           (is (= (:site a) (:site c)) "the same call site in another run")))))))

(deftest atom-watches-in-host-items-without-an-ambient-binding
  (checked
   (let [w (vworld)
         a (core/with-world w (core/atom 0))
         seen (atom [])
         watch (fn [k ref old new] (swap! seen conj [k (identical? a ref) old new]))]
     (core/host-call! w
                      (fn []
                        (core/with-world nil
                          (is (identical? w (core/current-world)))
                          (is (identical? a (add-watch a :k watch)))
                          (is (= {:k watch} (.getWatches ^clojure.lang.IRef a))))))
     (core/with-world w (swap! a inc))
     (is (= [[:k true 0 1]] @seen))
     (core/host-call! w
                      (fn []
                        (core/with-world nil
                          (is (identical? a (remove-watch a :k)))
                          (is (empty? (.getWatches ^clojure.lang.IRef a))))))
     (core/with-world w (swap! a inc))
     (is (= 1 (count @seen))))))

(deftest world-neutral-refs-reject-unrelated-families
  (checked
   (let [w (vworld) other (vworld) x (core/signal w :root)
         r (core/world-ref x)]
     (is (= :lineage (:reason                       (try (core/resolve-ref other r) nil (catch Exception e (ex-data e))))))
     (let [child (core/fork! w) cx (core/resolve-ref child r)]
       (core/write! cx :child)
       (is (= :child (core/value cx)))
       (is (= :root (core/value x)))
       (testing "family first, then liveness: a completed world makes no alias (§3)"
         (core/release-world! child)
         (is (true? (core/await-complete child 5000 ::timeout)))
         (is (= ::core/released (:type (try (core/resolve-ref child r) nil (catch Exception e (ex-data e))))))
         (is (= :lineage (:reason (try (core/resolve-ref child (core/world-ref (core/signal other 1))) nil
                                       (catch Exception e (ex-data e)))))))
       (testing "commit-point admission: a check passed before T21's teardown is decided again where the operation commits"
         (let [queued (fn [opts]
                        (let [q (atom clojure.lang.PersistentQueue/EMPTY)
                              ex (reify java.util.concurrent.Executor (execute [_ f] (swap! q conj f)))]
                          [(core/world (merge {:inline? false :executor ex} opts))
                           #(loop [] (when-let [^Runnable f (peek @q)] (swap! q pop) (.run f) (recur)))
                           q]))
               outcome (fn [op] (try (op) :admitted (catch Exception e (or (:reason (ex-data e)) (:type (ex-data e))))))
               ;; f's item is queued behind the release before the turn runs
               queued-behind! (fn [q n pump!]
                                (loop [i 0] (when (and (< i 500) (= n (count @q))) (Thread/sleep 5) (recur (inc i))))
                                (pump!))
               closed! (fn [c] (loop [n 0]
                                 (when (and (< n 500) (not (aget ^objects c rw/W-META-CLOSED)))
                                   (Thread/sleep 5) (recur (inc n)))))
               ;; op runs on another thread and pauses in var v (before or
               ;; after its original); teardown! runs; the op resumes
               paused (fn [v after? op teardown!]
                        (let [p (promise) go (promise) orig @v
                              pause #(do (deliver p true) (deref go 5000 nil))]
                          (with-redefs-fn {v (fn [& args]
                                               (if after?
                                                 (let [x (apply orig args)] (pause) x)
                                                 (do (pause) (apply orig args))))}
                            #(let [f (future (outcome op))]
                               (deref p 5000 nil)
                               (teardown!)
                               (deliver go true)
                               (deref f 5000 ::timeout)))))
               rows [["a bound resolve-ref, paused after its liveness check"
                      (fn []
                        (let [late (core/fork! w)]
                          [late (paused #'engine/alias! false #(core/resolve-ref late r)
                                        #(do (core/release-world! late)
                                             (core/await-complete late 5000 ::timeout)
                                             (closed! late)))]))]
                     ["a pending resolve-ref whose creation publishes during the pause"
                      (fn []
                        (let [[c pump!] (queued {})
                              s (core/with-world c (core/signal 0))
                              pr (core/world-ref s)]
                          [c (paused #'engine/pending-alias false #(core/resolve-ref c pr)
                                     #(do (pump!) (core/release! s) (core/release-world! c) (pump!)))]))]
                     ["an in-world paused after its registry check, while its creation is refused"
                      (fn []
                        (let [[c pump!] (queued {})
                              _ (core/release-world! c)
                              h (core/with-world c (core/signal 0))]
                          [c (paused #'engine/require-unrefused! true #(core/in-world c h) pump!)]))]
                     ["an add-watch queued through a surviving alias before T21, run after the teardown"
                      (fn []
                        (let [[c pump! q] (queued {:budget 1})
                              s (core/with-world c (core/signal 0))
                              _ (pump!)
                              a (core/resolve-ref c (core/world-ref s))
                              _ (core/release! s)
                              _ (core/release-world! c)
                              n (count @q)
                              f (future (outcome #(add-watch a :k (fn [& _]))))]
                          (queued-behind! q n pump!)
                          [c (deref f 5000 ::timeout)]))]
                     ["a position queued behind a release"
                      (fn []
                        (let [[c pump! q] (queued {})
                              st (core/with-world c (core/stream))
                              _ (pump!)
                              _ (core/release-world! c)
                              n (count @q)
                              f (future (outcome #(core/position st)))]
                          (queued-behind! q n pump!)
                          [c (deref f 5000 ::timeout)]))]
                     ["a diff queued behind a release of a fork that changed an inherited signal"
                      (fn []
                        (let [[c pump! q] (queued {})
                              s (core/with-world c (core/signal 1))
                              _ (pump!)
                              fk (future (core/fork! c {:mergeable? true}))
                              _ (loop [i 0] (when (and (< i 500) (not (realized? fk))) (pump!) (Thread/sleep 5) (recur (inc i))))
                              child @fk
                              _ (core/write! (core/in-world child s) 2)
                              _ (pump!)
                              _ (core/release-world! child)
                              n (count @q)
                              f (future (outcome #(core/diff child)))]
                          (queued-behind! q n pump!)
                          [child (deref f 5000 ::timeout)]))]
                     ;; gate-held, capsule-free construction skips the
                     ;; lifetime monitor (§3.1): a link delivered in an item
                     ;; of the released world still carries the release
                     ["a link delivery in an item holding the released world's gate"
                      (fn []
                        (let [c (core/world)
                              st (core/with-world c (core/stream))
                              p (core/position st)
                              _ (core/append! st :x)
                              v (core/host-call! c #(rw/g (engine/row-of p) rw/X-VALUE))
                              _ (core/release-world! c)
                              out (promise)]
                          (#'engine/internal! c #(deliver out [(hs/held? (rw/g c rw/W-LOCK)) (#'engine/public-link-result v)]))
                          (let [[held [x err?]] (deref out 5000 nil)]
                            [c (if (and held err? (= ::core/released (:type (ex-data x)))) ::core/released [held x err?])])))]
                     ;; the pending ref's creation publishes inside the
                     ;; registration; T21 runs on another thread while the
                     ;; alias's commit is paused: refused, or made with its
                     ;; capsule (T21 waits for the decision), never without
                     ["a pending resolve-ref whose creation publishes at its registration, T21 racing its commit"
                      (fn []
                        (let [[c pump! _] (queued {})
                              s (core/with-world c (core/signal 0))
                              pr (core/world-ref s)
                              paused (promise) go (promise)
                              reg @#'engine/register-pending!]
                          (with-redefs-fn {#'engine/register-pending!
                                           (fn [rg i e]
                                             (if (= i 3)
                                               (do (pump!) (let [v (reg rg i e)] (deliver paused true) (deref go 5000 nil) v))
                                               (reg rg i e)))}
                            #(let [f (future (try (let [h (core/resolve-ref c pr)]
                                                    (if (some? (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 1))
                                                      :with-capsule :without-capsule))
                                                  (catch Exception e (:type (ex-data e)))))]
                               (deref paused 5000 nil)
                               (core/release-world! c)
                               (let [t21 (future (pump!))]
                                 (loop [i 0] (when (and (< i 60) (not (aget ^objects c rw/W-RELEASED))) (Thread/sleep 5) (recur (inc i))))
                                 (deliver go true)
                                 (let [r (deref f 5000 ::timeout)]
                                   (deref t21 5000 nil)
                                   [c (if (#{::core/released :with-capsule} r) :consistent r)]))))))
                      :consistent]]]
           (doseq [[what run expected] rows]
             (let [[c result] (run)]
               (testing what
                 (is (true? (aget ^objects c rw/W-META-CLOSED)) "torn down")
                 (is (= (or expected ::core/released) result))
                 (is (= 0 (hs/msize (aget ^objects c rw/W-WATCHES))) "no capsule in the torn-down index"))))))))))

(deftest world-neutral-refs-resolve-only-within-the-lineage
  (checked
   (let [w (vworld)
         _ (core/signal w :root)
         a (core/fork! w)
         b (core/fork! w)
         in-a (core/world-ref (core/signal a :a))
         lineage-err #(try (core/resolve-ref % in-a) nil (catch Exception e (:reason (ex-data e))))]
     (is (= :lineage (lineage-err w)) "a child's row does not resolve in its parent")
     (is (= :lineage (lineage-err b)) "nor in a sibling")
     (is (= :a (core/value (core/resolve-ref a in-a))) "it resolves where it was created")
     (let [aa (core/fork! a)]
       (is (= :a (core/value (core/resolve-ref aa in-a))) "and in that world's forks"))
     (let [late (core/world-ref (core/signal w :late))]
       (is (= :lineage (try (core/resolve-ref a late) nil (catch Exception e (:reason (ex-data e)))))
           "a parent row created after the fork does not resolve in the child")))))

(deftest every-handle-derived-from-a-pending-creation-is-bound
  ;; refs and aliases taken while a creation is queued (S5) register with
  ;; the creation itself, at any depth: its commit binds each into its
  ;; generation, whatever became of the handles they were derived from.
  ;; The generation is installed before the row is published: whoever
  ;; finds the row joins it.
  (let [cell #(.-cell ^org.replikativ.spindel.impl.engine.Handle %)
        ref-row #(aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Ref %) 0)
        gen #(let [slot (aget ^objects (cell %) 3)]
               (when-not (or (identical? slot @#'engine/unbound-slot) (identical? slot @#'engine/released-slot))
                 (#'engine/carrier-gen slot)))
        publish @#'engine/publish-pending!
        ;; (world-ref a) from another thread, while the drainer publishes
        ref-during (fn [order c pump!]
                     (let [d (core/with-world c (core/deferred))
                           a (core/resolve-ref c (core/world-ref d))
                           r (atom nil)
                           take! #(reset! r (deref (future (core/world-ref a)) 2000 ::timeout))]
                       (with-redefs-fn {#'engine/publish-pending!
                                        (fn [reg cell' row fam]
                                          (when (= order :before) (take!))
                                          (let [as (publish reg cell' row fam)]
                                            (when (= order :after)
                                              (assert (nil? (aget ^objects (cell a) 0)) "a is not bound yet")
                                              (take!))
                                            as))}
                         pump!)
                       [d [a (core/resolve-ref c @r)] [@r]]))
        rows [["refs and aliases of the creation and of its aliases"
               (fn [c pump!]
                 (let [s (core/with-world c (core/signal 0))
                       a (core/resolve-ref c (core/world-ref s))
                       hs [a (core/in-world c s) (core/in-world c a) (core/resolve-ref c (core/world-ref a))
                           (core/in-world c (core/in-world c a))]
                       r (core/world-ref a)]
                   (pump!)
                   [s (conj hs (core/resolve-ref c r)) [r]]))]
              ["a leaf whose intermediate alias was collected before the commit"
               (fn [c pump!]
                 (let [s (core/with-world c (core/signal 0))
                       [leaf ^java.lang.ref.WeakReference mid]
                       (let [mid (core/in-world c s)] [(core/in-world c mid) (java.lang.ref.WeakReference. mid)])]
                   (is (loop [n 0] (cond (nil? (.get mid)) true (> n 50) false
                                         :else (do (System/gc) (Thread/sleep 10) (recur (inc n))))))
                   (pump!)
                   [s [leaf] []]))]
              ["a chain of 100000 in-world aliases"
               (fn [c pump!]
                 (let [s (core/with-world c (core/signal 0))
                       hs (loop [i 0 acc (transient []) h s]
                            (if (= i 100000) (persistent! acc) (let [h (core/in-world c h)] (recur (inc i) (conj! acc h) h))))]
                   (pump!)
                   [s hs []]))]
              ["a ref of a pending alias taken just before the publication" (partial ref-during :before)]
              ["a ref of a pending alias taken after the publication, before the alias is bound"
               (partial ref-during :after)]
              ;; the resolver read the ref's empty row and pauses; the drainer
              ;; pauses before the generation, and the creation's handle was
              ;; released: the alias must still be counted, or T19 removes
              ;; the signal under it
              ["an alias resolved while the item binds a released creation"
               (fn [c pump!]
                 (let [s (core/with-world c (core/signal 0))
                       r (core/world-ref s)
                       _ (core/release! s)
                       read (promise) go (promise) resolver (promise) alias (promise)
                       pending-alias @#'engine/pending-alias
                       new-gen @#'engine/new-gen!]
                   (with-redefs-fn {#'engine/pending-alias (fn [& args] (deliver read true) (deref go 2000 nil)
                                                             (apply pending-alias args))
                                    #'engine/new-gen! (fn [& args]
                                                        (when-not (realized? go)
                                                          (deliver go true)
                                                          (deliver alias (deref @resolver 2000 ::timeout)))
                                                        (apply new-gen args))}
                     #(do (deliver resolver (future (core/resolve-ref c r)))
                          (deref read 2000 nil)
                          (pump!)))
                   [s [@alias] []]))]]]
    (doseq [[what setup] rows]
      (let [q (atom clojure.lang.PersistentQueue/EMPTY)
            ex (reify java.util.concurrent.Executor (execute [_ f] (swap! q conj f)))
            pump! #(loop [] (when-let [^Runnable f (peek @q)] (swap! q pop) (.run f) (recur)))
            c (core/world {:inline? false :executor ex})
            [creation hs refs] (setup c pump!)
            ;; a released creation's handle no longer names its generation
            lead (if (#'engine/released-handle? creation) (first hs) creation)
            kind (engine/handle-kind lead)]
        (testing what
          (is (some? (gen lead)))
          (is (every? #(and (= kind (engine/handle-kind %)) (identical? (gen lead) (gen %))) hs)
              "bound, in the creation's generation")
          (is (every? some? (map ref-row refs)) "refs receive the row")
          (when (and (= :signal kind) (< (count hs) 10))
            (doseq [h hs :let [seen (atom nil)]]
              (core/observe! h (fn [v _] (reset! seen v)))
              (pump!)
              (is (= 0 @seen) "delivers"))))
        (core/release-world! c)
        (pump!)))))

(deftest a-refused-creation-refuses-every-later-derivative
  ;; T21 refuses a creation admitted before it in its item: the creation's
  ;; registry is refused for good and drops what was registered. Refs and
  ;; aliases taken later fail as the creation did (::released), and none is
  ;; registered, however often a kept ref is resolved again.
  (let [released #(try (%) :returned (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))
        registry #(aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Ref %) 1)
        entries (fn [^objects reg] (reduce + (map #(if (vector? %) (count %) 0) reg)))]
    (doseq [[what create] [["a signal" #(core/signal 0)]
                           ["a computation" #(spin 1)]
                           ["a task" #(task 1)]
                           ["a pull sequence's head link" #(org.replikativ.spindel.seq/from-coll [1 2])]
                           ["an ended sequence's link" #(org.replikativ.spindel.seq/from-coll nil)]]]
      (let [q (atom clojure.lang.PersistentQueue/EMPTY)
            ex (reify java.util.concurrent.Executor (execute [_ f] (swap! q conj f)))
            pump! #(loop [] (when-let [^Runnable f (peek @q)] (swap! q pop) (.run f) (recur)))
            c (core/world {:inline? false :executor ex})
            _ (core/release-world! c)
            h (core/with-world c (create))
            r (core/world-ref h)
            a (core/resolve-ref c r)
            reg (registry r)]
        (pump!)
        (testing what
          (is (= [:refused 0] [(aget ^objects reg 0) (entries reg)]) "refused, its entries dropped")
          (is (every? #{:org.replikativ.spindel.core/released}
                      (repeatedly 50 #(released (fn [] (core/world-ref (core/resolve-ref c r)))))))
          (is (= 0 (entries reg)) "nothing registered")
          (is (= [:org.replikativ.spindel.core/released :org.replikativ.spindel.core/released]
                 (map released [#(core/world-ref h) #(core/world-ref a)])))
          (is (= [:org.replikativ.spindel.core/released :org.replikativ.spindel.core/released]
                 (map released [#(core/in-world c h) #(core/in-world c a)])))
          (is (= 0 (entries reg))))))))

(deftest atoms-reject-colliding-ids-in-unrelated-families
  (checked
   (let [w (vworld) other (vworld)
         a (core/with-world w (core/atom :root))
         b (core/with-world other (core/atom :other))]
     (core/with-world other
       (doseq [op [#(deref a) #(reset! a :wrong) #(swap! a identity)
                   #(compare-and-set! a :other :wrong)
                   #(add-watch a :k (fn [& _])) #(remove-watch a :k)
                   #(.getWatches ^clojure.lang.IRef a)]]
         (is (= :missing-state (:reason (try (op) {} (catch Exception e (ex-data e)))))))
       (is (= :other @b)))
     (core/with-world w (is (= :root @a))))))

(deftest atom-update-preserves-other-atom-writes
  (checked
   (core/with-world (vworld)
     (let [a (core/atom 0) b (core/atom 0) created (atom nil)]
       (swap! a (fn [v]
                  (swap! b inc)
                  (reset! created (core/atom :created))
                  (inc v)))
       (is (= 1 @a))
       (is (= 1 @b))
       (is (= :created @@created))))))

(deftest a-watch-demand-waits-for-the-writing-slice
  ;; D0/I10: a synchronous watch of a write in a slice runs while that slice
  ;; still occupies the world. Demand the callback issues (observe!) is
  ;; queued until the slice yields; it never starts a second slice.
  (checked
   (doseq [[label mk write!] [[:signal #(core/signal 0) #(core/write! % 1)]
                              [:atom #(core/atom 0) #(swap! % inc)]]]
     (testing (name label)
       (let [w (vworld) log (atom [])]
         (core/with-world w
           (let [ref (mk)
                 c (spin (swap! log conj :c-runs) 1)]
             (add-watch ref :w (fn [_ _ _ _]
                                 (swap! log conj :watch)
                                 (core/observe! c (fn [v _] (swap! log conj [:observed v])))))
             (is (= [:ok :done] (outcome (task (write! ref) (swap! log conj :writer-continues) :done))))
             (is (= [:watch :writer-continues :c-runs [:observed 1]] @log)))))))))

(deftest release-replaces-a-pending-observe-delivery
  ;; H3/T21: an observe registration keeps only its newest pending delivery.
  ;; A write and the release in one host item leave the written value
  ;; pending; ::released replaces it in the same slot (one call, not two).
  (checked
   (let [w (vworld) seen (atom [])]
     (core/with-world w
       (let [s (core/signal 0)
             quiet (core/signal 0)]
         (core/observe! s (fn [v err?] (swap! seen conj [:s (if err? (ex-data v) v)])))
         (core/observe! quiet (fn [v err?] (swap! seen conj [:quiet (if err? (ex-data v) v)])))
         (engine/host! w (fn [] (core/write! s 1) (core/release-world! w)))
         (is (= [[:s 0] [:quiet 0] [:s {:type ::core/released}] [:quiet {:type ::core/released}]]
                @seen)))))))
