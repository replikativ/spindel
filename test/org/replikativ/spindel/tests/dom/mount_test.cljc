(ns org.replikativ.spindel.tests.dom.mount-test
  "The opaque mount (0.2 API cut §2.3, §3): `render!` observes the root's
   alias in the render world, the mount holds that alias until its
   observation is withdrawn, and `on-revision` registrations end once or
   are withdrawn."
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing async]])
            [org.replikativ.spindel.core :as core :refer [spin track #?(:clj offload)]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.impl.engine :as engine]
            #?(:clj [org.replikativ.spindel.impl.host :as hs])
            #?(:clj [org.replikativ.spindel.impl.rows :as rw])
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]
            #?(:clj [taoensso.trove :as trove])))

(defn- dom [env] (mock/dom (:discharge (:mock env)) :container))

(deftest render-into-a-fork-observes-the-forks-alias
  (doseq [caller [:host :parent-run]]
    (testing caller
      (fx/with-world
        {:verify-rows? true}
        (fn [env]
          (let [p (:w env)
                s (core/signal 1)
                root (spin (el/div (str (iv/get-new (track s)))))
                c (core/fork! p)
                mount! #(render/render! :container root (:discharge (:mock env)) {:world c})
                m (case caller
                    :host (mount!)
                    ;; a host operation inside p's run acts on p
                    :parent-run (fx/read! env (core/task (mount!))))]
            (fx/settle! env)
            (core/write! (core/in-world c s) 2)
            (fx/settle! env)
            (is (= [[:div {} "2"]] (dom env)) "the mount commits the fork's value")
            (is (= [1 nil] ((juxt :computation :edge) (:rows-by-kind (diag/census p))))
                "the parent's computation gains no demand")
            (is (pos? (:edge (:rows-by-kind (diag/census c)) 0)) "the fork's alias is observed")
            ;; the parent's computation is counted only while it is reachable
            #?(:clj (java.lang.ref.Reference/reachabilityFence root))
            (fx/unmount! env m)
            (core/release-world! c)))))))

(deftest render-of-another-family-is-refused
  (fx/each-world
   (fn [env]
     (let [other (core/world)
           root (core/with-world other (spin (el/div "x")))
           thrown (try (render/render! :container root (:discharge (:mock env)) {:world (:w env)}) nil
                       (catch #?(:clj Exception :cljs :default) e (ex-data e)))]
       (is (= [::core/invalid :lineage] [(:type thrown) (:reason thrown)]))
       (is (empty? (dom env)) "nothing is mounted")
       (core/release-world! other)))))

(deftest a-stream-root-is-refused
  (fx/each-world
   (fn [env]
     (let [thrown (try (render/render! :container (core/stream) (:discharge (:mock env))) nil
                       (catch #?(:clj Exception :cljs :default) e (ex-data e)))]
       (is (= [::core/invalid :stream] [(:type thrown) (:kind thrown)]))
       (is (empty? (dom env)) "nothing is mounted")))))

(defn- refused-registration
  "A render of `(root!)` from p's run into fork c, its registration queued
   behind `(refuse! c)`: the refusal stops the mount and drops the alias
   and the withdrawal."
  [refuse! root!]
  (fx/async-world
   {}
   (fn [env done]
     (let [p (:w env)
           root (root!)
           c (core/fork! p)
           m (fx/read! env (core/task
                            (core/send-world! c #(refuse! c))
                            (render/render! :container root (:discharge (mock/make-mock)) {:world c})))
           check (fn []
                   (is (= [:stopped nil nil] ((juxt render/phase (comp :root deref #(.-state %)) (comp :unobserve deref #(.-state %))) m))
                       "stopped, and the alias and the withdrawal are dropped")
                   (when (core/sealed? c) (core/unseal! c))
                   (render/unmount! m)
                   (core/release-world! c)
                   (done))]
       #?(:clj (do (fx/settle! env) (check))
          ;; c processes the queued items in a later macrotask
          :cljs ((fn step [n]
                   (if (or (= :stopped (render/phase m)) (= n 100))
                     (check)
                     (js/setTimeout #(step (inc n)) 0)))
                 0))))))

(def ^:private a-div #(spin (el/div "x")))
(deftest a-registration-behind-a-seal-stops-the-mount (refused-registration core/seal! a-div))
(deftest a-registration-behind-a-release-stops-the-mount (refused-registration core/release-world! a-div))
;; another world's run cannot read the root's kind for c: the registration does
(deftest a-stream-root-registered-from-another-world-stops-the-mount (refused-registration (fn [_]) core/stream))

(deftest a-failing-teardown-settles-the-waiters
  (fx/each-world
   (fn [env]
     (let [m (fx/render! env (spin (el/div "x")))
           seen (atom [])]
       (render/on-revision m 9 #(swap! seen conj [:pending %]))
       (mock/fail-when! (:discharge (:mock env)) #(= :clear-container (:op %)))
       (is (some? (try (fx/unmount! env m) nil
                       (catch #?(:clj Exception :cljs :default) e e)))
           "the discharge's throw reaches the caller")
       (mock/fail-when! (:discharge (:mock env)) nil)
       (render/on-revision m 9 #(swap! seen conj [:later %]))
       (is (= [:unmounted [[:pending ::render/unmounted] [:later ::render/unmounted]]]
              [(render/phase m) @seen]))
       (fx/violations)))))

(deftest a-failed-commit-whose-recovery-throws-takes-the-parked-unmount
  ;; the walk throws, a cleanup of the failure pass parks an unmount, then
  ;; the recovery's clear-container! throws: the epilogue still takes it
  (fx/each-world
   (fn [env]
     (let [s (core/signal 1)
           mount (atom nil)
           m (fx/render! env (spin (if (= 1 (iv/get-new (track s)))
                                     (el/div {:ref (fn [el] (when el #(render/unmount! @mount)))} "a")
                                     (el/p "b"))))
           d (:discharge (:mock env))]
       (reset! mount m)
       (mock/fail-when! d (constantly true))
       (try (fx/write! env s 2) (catch #?(:clj Exception :cljs :default) _))
       (mock/fail-when! d nil)
       (is (= [:unmounted nil false] ((juxt render/phase (comp :root deref #(.-state %)) (comp :busy deref #(.-state %))) m)))
       (fx/violations)))))

(deftest on-revision-ends-once-or-is-withdrawn
  (fx/each-world
   (fn [env]
     (let [s (core/signal 1)
           m (fx/render! env (spin (el/div (str (iv/get-new (track s))))))
           seen (atom [])
           note (fn [k] #(swap! seen conj [k %]))
           _ (render/on-revision m 2 (note :committed))
           withdraw-committed (render/on-revision m 2 (note :withdrawn-before-commit))
           _ (render/on-revision m 9 (note :pending))
           withdraw-pending (render/on-revision m 9 (note :withdrawn-before-teardown))]
       (is (nil? (withdraw-committed)))
       (is (nil? (withdraw-committed)) "withdrawing again does nothing")
       (fx/write! env s 2)
       (withdraw-pending)
       (is (= "#mount[mounted]" (pr-str m)) "prints its phase only")
       (fx/unmount! env m)
       (fx/unmount! env m)
       (render/on-revision m 1 (note :after-teardown))
       (is (= [[:committed :ok] [:pending ::render/unmounted] [:after-teardown ::render/unmounted]] @seen))))))

#?(:clj
   (defn- weak
     "A weak reference to the mount's alias or world, with no strong
      reference left in the caller's frame."
     [m target]
     (let [st @(.-state ^org.replikativ.spindel.dom.render.Mount m)]
       (java.lang.ref.WeakReference. (case target
                                       :alias (:root st)
                                       :world (aget ^objects (:anchor st) 0))))))

#?(:clj
   (defn- collected? [^java.lang.ref.WeakReference r]
     (loop [n 0]
       (cond (nil? (.get r)) true
             (= n 200) false
             :else (do (System/gc) (Thread/sleep 25) (recur (inc n)))))))

#?(:clj
   (defn- complete! [c]
     (let [done (promise)]
       (core/on-complete c #(deliver done true))
       (core/release-world! c)
       (deref done fx/wait-ms false))))

#?(:clj
   (defn- held-mount
     "A mount of a fork `c` of a fresh `p`, with `end!` applied:
      [m r p c held?], `r` a weak reference to `target` and `held?` whether
      it was set before `end!`. A row whose world completes keeps no
      reference to `c` in this frame or the result."
     [target end!]
     (let [p (core/world)
           root (core/with-world p (spin (el/div "x")))
           c (core/fork! p)
           m (render/render! :container root (:discharge (mock/make-mock)) {:world c})
           r (weak m target)
           held? (some? (.get ^java.lang.ref.WeakReference r))]
       (end! m c)
       [m r p (when (= target :alias) c) held?])))

#?(:clj
   (deftest a-held-mount-keeps-neither-its-alias-nor-a-completed-world
     (doseq [[label target end!] [[:stop :alias (fn [m _] (render/stop! m))]
                                  [:unmount :alias (fn [m _] (render/unmount! m))]
                                  [:completed :world (fn [_ c] (complete! c))]
                                  [:completed-then-unmounted :world (fn [m c] (complete! c) (render/unmount! m))]]]
       (testing label
         (let [[m r p c held?] (held-mount target end!)]
           (try
             (is held? "held while the mount observes")
             (is (collected? r) "collectable while the mount is still held")
             (java.lang.ref.Reference/reachabilityFence m)
             (finally
               (render/unmount! m)
               (some-> c core/release-world!)
               (core/release-world! p))))))))

#?(:clj
   (deftest teardown-is-claimed-once-after-release
     ;; concurrent unmounts of a released world's mount run on their callers'
     ;; threads: one teardown, one container clear
     (is (= #{1}
            (set (for [_ (range 50)]
                   (let [c (core/world)
                         {:keys [discharge log]} (mock/make-mock)
                         m (render/render! :container (core/with-world c (spin (el/div "x"))) discharge {:world c})
                         start (java.util.concurrent.CountDownLatch. 1)]
                     (render/await-revision m 1 fx/wait-ms)
                     (core/release-world! c)
                     (reset! log [])
                     (let [fs (doall (for [_ (range 4)] (future (.await start) (render/unmount! m))))]
                       (.countDown start)
                       (run! #(deref % fx/wait-ms nil) fs))
                     (count (filter #(= :clear-container (:op %)) @log)))))))))

#?(:clj
   (deftest a-refused-registration-of-a-resolved-ref-keeps-nothing
     ;; a world-ref resolved to an alias whose kind render! cannot know,
     ;; registered by a queued host item of a non-inline world: the refusal
     ;; stops the mount, which keeps neither the alias nor the world
     (doseq [[label root!] [[:row-retired-before-resolve
                             (fn [c q] (let [s (core/with-world c (core/signal (el/div "x")))]
                                         (fx/pump! q)
                                         (let [ref (core/world-ref s)]
                                           (core/release! s)
                                           (fx/pump! q)
                                           (core/resolve-ref c ref))))]
                            [:stream-of-a-pending-ref
                             (fn [c _] (let [s (core/with-world c (core/stream))]
                                         (core/resolve-ref c (core/world-ref s))))]]]
       (testing label
         (let [[ex q] (fx/manual-executor)
               c (core/world {:inline? false :executor ex})
               m (render/render! :container (root! c q) (:discharge (mock/make-mock)) {:world c})
               r (weak m :world)]
           (fx/pump! q)
           (is (= [:stopped nil nil] [(render/phase m) (:root @(.-state m)) (:unobserve @(.-state m))]))
           (core/release-world! c)
           (fx/pump! q)
           (is (core/complete? c))
           (is (collected? r) "the completed world is collectable while the mount is held")
           (java.lang.ref.Reference/reachabilityFence m))))))

(defn- finalizer-request
  "Calls `(request! m)` in a finalizer of a task of world `w`: :returned,
   or the reason of its refusal."
  [env w request! m]
  (let [seen (atom ::none)]
    (fx/read! env (core/with-world w
                    (core/task (try 1
                                    (finally
                                      (reset! seen (try (request! m) :returned
                                                        (catch #?(:clj Exception :cljs :default) e
                                                          (:reason (ex-data e))))))))))
    @seen))

(defn- other-world [] (core/world #?(:clj {} :cljs {:slice-ms 0})))

(deftest a-request-is-routed-by-its-caller
  ;; R4: inside the mount's world it is claimed there and runs after the
  ;; gate; a finalizer of another world is refused before any claim; a
  ;; free caller, also one with only with-world bound, waits; a caller in
  ;; engine dispatch never waits (a direct :pool runs the offload fn
  ;; inline, in dispatch: waiting there would stop the world's executor)
  (fx/each-world
   (fn [env]
     (doseq [[label run! expected]
             (cond-> [[:free-with-world-bound
                       (fn [m] (fx/call! env #(core/with-world (:w env) (render/unmount! m) (render/phase m))))
                       [:unmounted :unmounted]]
                      [:own-finalizer
                       (fn [m] (finalizer-request env (:w env) render/unmount! m))
                       [:returned :unmounted]]
                      [:another-worlds-finalizer
                       (fn [m] (let [o (other-world)]
                                 (try (finalizer-request env o render/unmount! m)
                                      (finally (core/release-world! o)))))
                       [:finalizer :mounted]]]
               #?@(:clj [true (conj [:direct-pool-offload
                                     (fn [m] (let [inline (reify java.util.concurrent.Executor (execute [_ r] (.run ^Runnable r)))]
                                               (fx/read! env (core/task (offload (fn [] (render/unmount! m) :returned) {:pool inline})))))
                                     [:returned :unmounted]]
                                    [:another-worlds-finalizer-after-completion
                                     (fn [m] (complete! (aget ^objects (:anchor @(.-state m)) 0))
                                       (let [o (other-world)]
                                         (try (finalizer-request env o render/unmount! m)
                                              (finally (core/release-world! o)))))
                                     [:finalizer :stopped]])]))]
       (testing label
         (let [w (if (= label :another-worlds-finalizer-after-completion) (core/world) (:w env))
               m (core/with-world w (fx/render! env (spin (el/div "x"))))
               r (run! m)]
           (fx/settle! env)
           (is (= expected [r (render/phase m)]))
           (fx/unmount! env m)
           (when-not (or (identical? w (:w env)) (core/complete? w)) (core/release-world! w))))))))

#?(:cljs
   (deftest an-unmount-after-release-claims-on-the-caller
     ;; R4.4 on CLJS: released, not yet complete (a cancellation finalizer
     ;; waits on a timer), a world that is not inline admits no item: an
     ;; unmount! from a fresh macrotask claims on the caller, as on the JVM,
     ;; instead of refusing with :not-synchronous
     (async done*
            (let [done (fx/guard-done done*)
                  w (core/world {:inline? false})
                  mk (mock/make-mock)
                  m (render/render! :container (core/with-world w (spin (el/div "x"))) (:discharge mk) {:world w})]
              ;; the fork and the task are made in w's item (a world that is
              ;; not inline answers no host call at once)
              (core/send-world! w (fn []
                                    (let [c (core/fork! w)
                                          op (engine/cleanup-operation w c (fn [ok _] (js/setTimeout #(ok :ok) 200) nil))]
                                      (core/with-world w
                                        (core/task (try (core/sleep 100000) (finally (core/await-finalization op))))))))
              ((fn step [n]
                 (if (or (= :mounted (render/phase m)) (= n 100))
                   (do (core/release-world! w)
                       ((fn wait [k]
                          (if (or (core/released? w) (= k 100))
                            (do (is (and (core/released? w) (not (core/complete? w))) "between released? and complete?")
                                (render/unmount! m)
                                (is (= :unmounted (render/phase m)))
                                (is (empty? (mock/dom (:discharge mk) :container)) "the DOM is detached")
                                (done))
                            (js/setTimeout #(wait (inc k)) 0)))
                        0))
                   (js/setTimeout #(step (inc n)) 0)))
               0)))))

#?(:cljs
   (deftest a-falsy-discharge-throw-reaches-the-caller
     ;; R5: T's outcome is tagged, so a thrown false or nil still reaches the
     ;; waiting caller; it is published before the waiters are settled and
     ;; before the phase reads :unmounted
     (fx/each-world
      (fn [env]
        (doseq [thrown [false nil]]
          (testing (pr-str thrown)
            (let [m (fx/render! env (spin (el/div "x")))
                  d (:discharge (:mock env))
                  publish render/publish!
                  seen (atom [])]
              (render/on-revision m 9 (fn [_] (swap! seen conj [:waiter (render/phase m)])))
              (mock/fail-when! d #(when (= :clear-container (:op %)) (throw thrown)))
              (with-redefs [render/publish! (fn [mm o] (swap! seen conj [:publish (render/phase m)]) (publish mm o))]
                (is (= [:thrown thrown] (try (render/unmount! m) [:returned]
                                             (catch :default e [:thrown e])))))
              (mock/fail-when! d nil)
              (is (= [[:publish :tearing-down] [:waiter :tearing-down]] @seen))
              (is (seq (mock/children d :container)) "the DOM stays attached")
              (is (= :unmounted (render/phase m))))))))))

#?(:clj
   (deftest a-handoff-throw-stays-the-senders-own
     ;; R5: the executor runs the unmount's submission inline once, so the
     ;; engine drains on a fresh thread and the sender gets :executor. That
     ;; drainer claims T, whose discharge throws, and hands the throw to the
     ;; ticket before the sender handles :executor: the sender still gets
     ;; :executor, and the discharge's throw is reported once and consumed.
     ;; A logging backend that throws changes neither, and T completes.
     ;;
     ;; The sender's handoff throws only when its submission is the one
     ;; the executor runs: H2 throws :executor to that submission, which
     ;; need not be the sender's while the render's own drainers are still
     ;; in flight. So until the sender's handoff has run, every other
     ;; handoff of w waits, the slot is empty (a drainer in flight has
     ;; started; only a handoff installs one), and the executor runs only
     ;; the sender's submission inline.
     (doseq [[label backend-throws?] [[:logging-backend false] [:throwing-logging-backend true]]]
       (testing label
         (let [inline-next (atom false)
               sender (atom nil)
               ex (reify java.util.concurrent.Executor
                    (execute [_ r] (if (and (identical? (Thread/currentThread) @sender)
                                            (compare-and-set! inline-next true false))
                                     (.run ^Runnable r)
                                     (future (.run ^Runnable r)))))
               w (core/world {:inline? false :executor ex})
               {:keys [discharge]} (mock/make-mock)
               m (render/render! :container (core/with-world w (spin (el/div "x"))) discharge {:world w})
               reports (atom [])
               retire @#'render/retire!
               handoff @#'engine/handoff!
               sender-handed-off (promise)
               ticket (atom nil)
               log-fn trove/*log-fn*]
           (is (= :ok (render/await-revision m 1 fx/wait-ms)))
           (mock/fail-when! discharge #(= :clear-container (:op %)))
           (trove/set-log-fn! (fn [_ _ _ id _]
                                (when (= :render/teardown-failed id) (swap! reports conj id))
                                (when backend-throws? (throw (ex-info "logging backend" {})))))
           (try
             (with-redefs-fn {#'render/retire! (fn [tk t]
                                                 (reset! ticket tk)
                                                 ;; the drainer's T is done first
                                                 (deref (:t-done @(.-state m)) fx/wait-ms nil)
                                                 (retire tk t))
                              #'engine/handoff! (fn [w']
                                                  (if (and (identical? w' w) (identical? (Thread/currentThread) @sender))
                                                    (try (handoff w') (finally (deliver sender-handed-off true)))
                                                    (do (when (identical? w' w) (deref sender-handed-off fx/wait-ms nil))
                                                        (handoff w'))))}
               (fn []
                 (is (loop [n 0]
                       (cond (nil? (hs/aref-get (aget ^objects w rw/W-SCHEDULED))) true
                             (>= n 1000) false
                             :else (do (Thread/sleep 10) (recur (inc n)))))
                     "no drainer of w is pending")
                 (reset! inline-next true)
                 (reset! sender (Thread/currentThread))
                 (is (= :executor (try (render/unmount! m) nil
                                       (catch Exception e (:reason (ex-data e))))))
                 (is (= [:render/teardown-failed] @reports) "reported once")
                 (is (= :gone (some-> @ticket deref)) "consumed, not left on the mount")))
             (finally (trove/set-log-fn! log-fn)))
           (is (= [:unmounted true] [(render/phase m) (realized? (:t-done @(.-state m)))]) "T completed")
           (core/release-world! w))))))

#?(:clj
   (deftest an-interrupted-caller-leaves-the-teardown-to-its-item
     ;; R4.4: the waiting caller's ticket is retired, so the discharge's
     ;; later throw is reported, never handed to a caller that left
     (fx/with-world
       {:inline? false :budget 8}
       (fn [env]
         (let [m (fx/render! env (spin (el/div "x")))
               d (:discharge (:mock env))
               ^java.util.concurrent.BlockingQueue q (:q env)
               caught (promise)
               t (Thread. #(deliver caught (try (render/unmount! m) :returned
                                                (catch Throwable e (class e)))))]
           (mock/fail-when! d #(= :clear-container (:op %)))
           (.start t)
           ;; the request's item is queued; nothing runs it before the pump
           (loop [n 0] (when (and (.isEmpty q) (< n 2000)) (Thread/sleep 1) (recur (inc n))))
           (.interrupt t)
           (is (= InterruptedException (deref caught fx/wait-ms :stuck)))
           (fx/settle! env)
           (mock/fail-when! d nil)
           (is (= :unmounted (render/phase m)) "the item claimed, and the teardown ran"))))))

#?(:clj
   (deftest teardown-runs-user-code-holding-no-lock
     ;; a teardown on the caller's thread after release runs its cleanups
     ;; holding nothing another party of the mount waits on
     (doseq [[label cleanup run!]
             [[:census-in-cleanup-during-revocation
               ;; another observer's revocation holds c's gate while the
               ;; mount's revocation waits behind it
               (fn [c _] (diag/census c))
               (fn [c m]
                 (let [window (promise)
                       other (core/with-world c (spin 1))]
                   (core/with-world c (core/observe! other (fn [_ err?] (when err? (deliver window true) (Thread/sleep 200)))))
                   (let [released (future (core/release-world! c) :done)]
                     @window
                     (render/unmount! m)
                     (deref released fx/wait-ms :stuck))))]
              [:cleanup-joins-a-stopping-worker
               (fn [_ m] (deref (future (render/stop! m) :done) fx/wait-ms :stuck))
               (fn [c m] (complete! c) (render/unmount! m) :done)]]]
       (testing label
         (let [c (core/world)
               mp (promise)
               ran (promise)
               root (core/with-world c (spin (el/div {:ref (fn [el] (when el (fn [] (deliver ran (cleanup c @mp)))))} "x")))
               m (render/render! :container root (:discharge (mock/make-mock)) {:world c})]
           (deliver mp m)
           (render/await-revision m 1 fx/wait-ms)
           (is (= :done (deref (future (run! c m)) fx/wait-ms :stuck)))
           (is (some? (deref ran fx/wait-ms nil)) "the cleanup ran to its end")
           (is (= :unmounted (render/phase m))))))))

#?(:cljs
   (deftest a-request-refused-with-not-synchronous-leaves-the-mount-unchanged
     ;; a world that is not inline cannot run the request at once: host-call!
     ;; refuses before submission, so nothing runs later either
     (async done*
            (let [done (fx/guard-done done*)
                  w (core/world {:inline? false})
                  mk (mock/make-mock)
                  m (render/render! :container (core/with-world w (spin (el/div "x"))) (:discharge mk) {:world w})
                  shown #(mock/dom (:discharge mk) :container)]
              ((fn step [n]
                 (if (or (= :mounted (render/phase m)) (= n 100))
                   (do
                     (doseq [request! [render/unmount! render/stop!]]
                       (is (= :not-synchronous (try (request! m) nil (catch :default e (:reason (ex-data e)))))))
                     (js/setTimeout
                      (fn []
                        (is (= [:mounted [[:div {} "x"]]] [(render/phase m) (shown)]) "the mount is unchanged")
                        ;; once the world completed, unmount! claims on the
                        ;; caller; a callback is in engine dispatch, so the
                        ;; teardown runs after it, never waited for
                        (core/on-complete w (fn []
                                              (render/unmount! m)
                                              (js/setTimeout (fn []
                                                               (is (= :unmounted (render/phase m)))
                                                               (done))
                                                             0)))
                        (core/release-world! w))
                      0))
                   (js/setTimeout #(step (inc n)) 0)))
               0)))))

#?(:clj
   (deftest a-request-after-release-runs-its-cleanups-outside-the-gate
     ;; the cleanup joins a worker taking a census of the world: it must not
     ;; run under the world's gate
     (doseq [[label first-cleanup? end!]
             [[:inline-release-then-host-unmount false
               ;; a ref of the next commit releases c inline and a host
               ;; unmount! parks behind the commit
               (fn [c m s]
                 (core/with-world c (core/write! s 2)))]
              [:host-call-queued-before-release true
               ;; the unmount!'s item is queued behind the release's
               (fn [c m _]
                 (let [gate (promise) entered (promise)
                       busy (future (core/host-call! c (fn [] (deliver entered true) @gate)))]
                   @entered
                   (let [released (future (core/release-world! c))]
                     (Thread/sleep 50)
                     (let [unmounted (future (render/unmount! m))]
                       (Thread/sleep 50)
                       (deliver gate true)
                       (run! #(deref % fx/wait-ms nil) [busy released unmounted])))))]]]
       (testing label
         (let [c (core/world {:inline? false})
               mp (promise)
               seen (promise)
               cleanup (fn [] (deliver seen [(some? (core/processing-world))
                                             (deref (future (diag/census c) :census) 2000 :stuck)]))
               s (core/with-world c (core/signal 1))
               root (core/with-world c
                      (spin (if (= 1 (iv/get-new (track s)))
                              ;; the first commit's ref cleanup would run under the gate
                              ;; when the second commit removes it: only one row tears it down
                              (el/div {:ref (fn [el] (when (and el first-cleanup?) cleanup))} "a")
                              (el/p {:ref (fn [el]
                                            (when el
                                              (core/release-world! c)
                                              ;; parked behind this commit: it returns after the teardown
                                              (future (render/unmount! @mp))
                                              (loop [n 0]
                                                (when (and (not= :unmount (:request @(.-state ^org.replikativ.spindel.dom.render.Mount @mp))) (< n 1000))
                                                  (Thread/sleep 5)
                                                  (recur (inc n))))
                                              cleanup))}
                                    "b"))))
               m (render/render! :container root (:discharge (mock/make-mock)) {:world c})]
           (deliver mp m)
           (render/await-revision m 1 fx/wait-ms)
           (is (not= :stuck (deref (future (end! c m s) :done) fx/wait-ms :stuck)))
           (is (= [false :census] (deref seen fx/wait-ms nil)) "the cleanup ran outside the gate")
           (is (= ::render/unmounted (render/await-revision m 99 fx/wait-ms)) "torn down"))))))

#?(:clj
   (deftest a-duplicate-request-returns-once-its-request-has-run
     ;; while one unmount! runs a slow teardown cleanup on a live world, a
     ;; second host caller: unmount! waits until the DOM is detached; stop!
     ;; returns once the withdrawal ran, which precedes the cleanups
     (doseq [[kind request! waits?] [[:unmount render/unmount! true]
                                     [:stop render/stop! false]]]
       (testing kind
         (let [c (core/world)
               in-cleanup (promise)
               go (promise)
               {:keys [discharge]} (mock/make-mock)
               root (core/with-world c (spin (el/div {:ref (fn [el] (when el (fn [] (deliver in-cleanup true) (deref go fx/wait-ms nil))))} "x")))
               m (render/render! :container root discharge {:world c})
               _ (render/await-revision m 1 fx/wait-ms)
               first-call (future (render/unmount! m))
               _ (deref in-cleanup fx/wait-ms nil)
               second-call (future (request! m)
                                   [(mock/dom discharge :container) (:root @(.-state m))])]
           (if waits?
             (is (= :waiting (deref second-call 300 :waiting)) "not while the cleanup runs")
             (is (= [[[:div {} "x"]] nil] (deref second-call fx/wait-ms :stuck)) "withdrawn, the DOM still there"))
           (deliver go true)
           (when waits?
             (is (= [[] nil] (deref second-call fx/wait-ms :stuck)) "after the DOM is detached"))
           (is (nil? (deref first-call fx/wait-ms :stuck)))
           (core/release-world! c))))))

#?(:clj
   (deftest a-release-and-an-unmount-in-one-item-run-the-teardown-after-the-gate
     ;; one host item releases its own world, then unmounts: the cleanup's
     ;; synchronous call to another world is answered, not refused (B7)
     (let [c (core/world)
           other (core/world)
           seen (promise)
           root (core/with-world c
                  (spin (el/div {:ref (fn [el]
                                        (when el
                                          (fn [] (deliver seen (try (core/host-call! other (fn [] :answered))
                                                                    (catch Exception e (:reason (ex-data e))))))))}
                                "x")))
           m (render/render! :container root (:discharge (mock/make-mock)) {:world c})]
       (render/await-revision m 1 fx/wait-ms)
       (core/host-call! c (fn [] (core/release-world! c) (render/unmount! m)))
       (is (= :answered (deref seen fx/wait-ms nil)))
       (is (= :unmounted (render/phase m)))
       (core/release-world! other))))
