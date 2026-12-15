(ns org.replikativ.spindel.tests.lexical-cleanup-test
  #?(:cljs (:require-macros [org.replikativ.spindel.tests.cleanup-macros :refer [closing recovering]]))
  (:require #?(:clj [org.replikativ.spindel.tests.cleanup-macros :refer [closing recovering]])
            #?(:clj [clojure.test :refer [deftest is use-fixtures]]
               :cljs [cljs.test :refer-macros [deftest is]])
            #?(:clj [org.replikativ.spindel.testing.modes :as modes])
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.impl.rows :as rows]
            [org.replikativ.spindel.savepoint :as sp]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task spin track]]
            [org.replikativ.spindel.impl.host :as host]
            [org.replikativ.spindel.testing.verify :as verify]))

#?(:clj (use-fixtures :each modes/both-modes))

(defn- verify?
  "False in the production pass (JVM: testing.modes); registry, log and hook
   assertions only hold in verify mode."
  []
  #?(:clj (modes/verify?) :cljs true))

(defn- remaining-rows [w]
  (mapv (fn [row] [(rows/g row rows/TYPE) (rows/g row rows/ID)])
        (host/mvals (rows/g w rows/W-REG))))

(deftest body-error-survives-throwing-finalizers
  (let [w (core/world {:slice-ms 0})
        body (ex-info "body" {:type ::core/cleanup-failed :failures [:application-data]})
        inner (ex-info "inner" {})
        outer (ex-info "outer" {})
        seen (atom [])]
    (core/with-world w
      (let [t (task
               (try
                 (try (throw body)
                      (finally (swap! seen conj :inner) (throw inner)))
                 (finally (swap! seen conj :outer) (throw outer))))
            reply (atom nil)
            _ (core/value-async t (fn [v err?] (reset! reply [v err?])))
            [failure failed?] @reply]
        (is failed?)
        (is (= [:inner :outer] @seen))
        (is (identical? body (ex-cause failure)))
        (is (= [inner outer] (:failures (ex-data failure))))))
    (core/release-world! w)))

(defn- with-turn-queue [f]
  (let [turns #?(:clj (java.util.concurrent.LinkedBlockingQueue.) :cljs (array))
        enqueue (fn [turn] #?(:clj (.add turns turn) :cljs (.push turns turn)))
        poll! (fn [] #?(:clj (.poll turns) :cljs (.shift turns)))
        drain! (fn []
                 (loop [n 0]
                   (when-let [turn (poll!)]
                     (when (>= n 1000) (throw (ex-info "turn budget exhausted" {})))
                     (turn)
                     (recur (inc n)))))
        wait! (fn [subscribe]
                (let [done (atom false)]
                  (subscribe #(do (reset! done true) (enqueue (fn []))))
                  #?(:clj (let [deadline (+ (System/nanoTime) 3000000000)]
                            (loop []
                              (when-not @done
                                (if-let [turn (let [remaining (- deadline (System/nanoTime))]
                                                (when (pos? remaining)
                                                  (.poll turns remaining java.util.concurrent.TimeUnit/NANOSECONDS)))]
                                  (do (turn) (recur))
                                  (throw (ex-info "terminal observation timed out" {}))))))
                     :cljs (drain!))
                  (is @done)
                  (drain!)))
        flush! (fn
                 ([] (drain!))
                 ([w] (wait! #(core/on-complete w %)))
                 ([result ready?]
                  (try
                    (wait! (fn [wake]
                             (add-watch result ::reply (fn [_ _ _ value] (when (ready? value) (wake))))
                             (when (ready? @result) (wake))))
                    (finally (remove-watch result ::reply)))))]
    (f enqueue flush!)))

(defn with-turns
  ([f] (with-turns false f))
  ([host-callbacks? f]
   (with-turn-queue
     (fn [enqueue flush!]
       (with-redefs [host/execute-surely! (fn [_ turn] (enqueue turn))]
         (if host-callbacks?
           (with-redefs [host/execute! (fn [_ turn] (enqueue turn))]
             (f flush!))
           (f flush!)))))))

(defn with-world-turns [f]
  ;; Give only these worlds the test queue. Intercepting every JVM
  ;; submission would also count unrelated Cleaner callbacks as turns.
  #?(:clj (with-turn-queue
            (fn [enqueue flush!]
              (f flush! {:executor (reify java.util.concurrent.Executor
                                     (execute [_ r] (enqueue #(.run ^Runnable r))))})))
     :cljs (with-turns #(f % {}))))

(deftest cancellation-joins-asynchronous-resource-finalization
  (with-turns
    (fn [flush!]
      (doseq [queued? [false true]]
        (let [w (core/world {:slice-ms 0 :verify? true})
              target (core/fork! w)
              ack (atom nil)
              detached (atom 0)
              events (atom [])
              op (engine/cleanup-operation w target
                                           (fn [ok _]
                                             (reset! ack ok)
                                             #(swap! detached inc)))]
          (core/with-world w
            (let [t (task (try (try :value
                                    (finally
                                      (swap! events conj :enter)
                                      (core/await-finalization op)
                                      (swap! events conj :released)))
                               (swap! events conj :ordinary-suffix)
                               (finally (swap! events conj :outer))))
                  result (atom nil)
                  retired (atom false)]
              (core/value-async t (fn [v err?] (reset! result [v err?])))
              (core/on-joined t #(reset! retired true))
              (is (= [:enter] @events))
              (is (nil? @result))
          ;; Both calls are in the same host item. A queued success cannot
          ;; take its slice before cancellation publishes the task result.
              (engine/host! w (fn []
                                (when queued? (@ack :ready))
                                (core/cancel-task! t)
                                (is (false? @retired))))
              (is (core/cancelled? (first @result)))
              (when-not queued?
                (is (= [:enter] @events))
                (is (false? @retired))
                (@ack :ready))
              (@ack :duplicate)
              (flush! retired true?)
              (is (= [:enter :released :outer] @events))
              (is (= 1 @detached))
              (is @retired)))
          (core/release-world! target)
          (let [_ (core/release-world! w) census #(verify/rows-left w)]
            (flush! w)
            (when (verify?) (is (zero? (census)) (pr-str (remaining-rows w))))))))))

(deftest inherited-cleanup-resumes-only-the-sealed-error-continuation
  (with-turns
    (fn [flush!]
      (doseq [queued? [false true]]
        (let [w (core/world {:slice-ms 0})
              target (core/fork! w)
              ack (atom nil)
              calls (atom 0)
              op (engine/cleanup-operation w target
                                           (fn [ok _]
                                             (swap! calls inc)
                                             (reset! ack ok)
                                             nil))
              events (atom [])]
          (core/with-world w
            (let [t (task (try :body
                               (finally
                                 (let [result (try (core/await-finalization op)
                                                   (catch #?(:clj Throwable :cljs :default) e
                                                     (if (= ::core/forked (:type (ex-data e))) :forked :unexpected)))]
                                   (swap! events conj [(core/world-id (core/current-world)) result])))))
                  child (core/host-call! w (fn []
                                             (when queued? (@ack :ok))
                                             (core/fork! w)))]
              (flush!)
              (when-not queued? (@ack :ok))
              (flush! events #(= 2 (count %)))
              (is (= 1 @calls))
              (is (= (frequencies [[(core/world-id child) :forked] [(core/world-id w) :ok]])
                     (frequencies @events)))
              (core/release-world! child)
              (is (some? t))))
          (core/release-world! target)
          (core/release-world! w)
          (flush! w))))))

(deftest copied-operation-fails-before-adapter-registration
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0})
            child (core/fork! w)
            starts (atom 0)
            detaches (atom 0)
            events (atom [])
            op (engine/cleanup-operation w child (fn [ok _]
                                                   (swap! starts inc)
                                                   (ok :ready)
                                                   #(swap! detaches inc)))]
        (doseq [world [child w w]]
          (core/with-world world
            (task (try :value
                       (finally
                         (let [x (try (core/await-finalization op)
                                      (catch #?(:clj Throwable :cljs :default) e
                                        (if (= ::core/forked (:type (ex-data e))) :forked :other)))]
                           (swap! events conj x))))))
          (flush!))
        (is (= [:forked :ready :ready] @events))
        (is (= [1 1] [@starts @detaches]))
        (core/release-world! child)
        (core/release-world! w)
        (flush! w)))))

(deftest cancellation-enters-a-suspending-finalizer
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0 :verify? true})
            target (core/fork! w)
            ready (atom nil)
            events (atom [])
            joined (atom false)
            op (engine/cleanup-operation w target (fn [ok _] (reset! ready ok) nil))]
        (core/with-world w
          (let [d (core/deferred)
                t (task (try (core/await d)
                             (finally
                               (swap! events conj :closing)
                               (core/await-finalization op)
                               (swap! events conj :closed))))
                reply (atom nil)]
            (core/value-async t (fn [x e] (reset! reply [x e])))
            (core/on-joined t #(reset! joined true))
            (core/cancel-task! t)
            (flush!)
            (is (core/cancelled? (first @reply)))
            (is (= [:closing] @events))
            (is (false? @joined))
            (@ready :ack)
            (flush! joined true?)
            (is @joined)
            (is (= [:closing :closed] @events))))
        (core/release-world! target)
        (let [_ (core/release-world! w) census #(verify/rows-left w)]
          (flush! w)
          (when (verify?) (is (zero? (census)) (pr-str (remaining-rows w)))))))))

(deftest invalidation-while-cleanup-is-queued
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0 :verify? true})
            target (core/fork! w)
            ready (atom nil)
            releases (atom [])
            published (atom [])
            op (engine/cleanup-operation w target (fn [ok _] (reset! ready ok) nil))]
        (core/with-world w
          (let [source (core/signal 0)
                c (spin (let [epoch (iv/get-new (track source))]
                          (try epoch (finally (core/await-finalization op) (swap! releases conj epoch)))))
                stop (core/observe! c (fn [v err?] (when-not err? (swap! published conj v))))]
            (engine/host! w (fn [] (@ready :done) (core/write! source 1)))
            (flush! published seq)
            (is (= [1] @published))
            (is (= {0 1, 1 1} (frequencies @releases)))
            (stop)))
        (core/release-world! target)
        (let [_ (core/release-world! w) census #(verify/rows-left w)]
          (flush! w)
          (when (verify?) (is (zero? (census)) (pr-str (remaining-rows w)))))))))

(deftest closing-world-keeps-finalizer-failures-in-unwind-order
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0 :verify? true})
            inner (ex-info "inner" {})
            outer (ex-info "outer" {})]
        (core/with-world w
          (let [d (core/deferred)]
            (task (try (try (core/await d) (finally (throw inner)))
                       (finally (throw outer))))))
        (let [_ (core/release-world! w) census #(verify/rows-left w)]
          (flush! w)
          (is (= [inner outer]
                 (mapv :error (core/world-close-failures w))))
          (when (verify?) (is (zero? (census)) (pr-str (remaining-rows w)))))))))

(deftest registration-failure-and-first-terminal-claim
  (with-turns
    (fn [flush!]
      (doseq [settles-first? [true false]]
        (let [w (core/world {:slice-ms 0 :verify? true})
              child (core/fork! w)
              failure (ex-info "registration failed" {})
              starts (atom 0)
              seen (atom [])
              op (engine/cleanup-operation w child
                                           (fn [ok _]
                                             (swap! starts inc)
                                             (when settles-first? (ok :ready))
                                             (throw failure)))]
          (core/with-world w
            (dotimes [_ 2]
              (task (try :body
                         (finally
                           (swap! seen conj
                                  (try (core/await-finalization op)
                                       (catch #?(:clj Throwable :cljs :default) e e))))))))
          (flush! seen #(= 2 (count %)))
          (is (= 1 @starts))
          (is (= (repeat 2 (if settles-first? :ready failure)) @seen))
          (core/release-world! child)
          (let [_ (core/release-world! w) census #(verify/rows-left w)]
            (flush! w)
            (when (verify?) (is (zero? (census)) (pr-str (remaining-rows w))))))))))

(defn- reply [t]
  (let [r (atom nil)]
    (core/value-async t (fn [v e] (reset! r [v e])))
    r))

(deftest expanded-catch-cannot-restore-cancelled-body
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0}) target (core/fork! w)
            ok (atom nil) events (atom [])
            op (engine/cleanup-operation w target (fn [f _] (reset! ok f) nil))]
        (core/with-world w
          (let [t (task (recovering (closing op)) (swap! events conj :suffix))
                result (reply t)]
            (core/cancel-task! t)
            (core/cancel-task! t)
            (@ok :done)
            (flush!)
            (is (core/cancelled? (first @result)))
            (is (empty? @events))))
        (core/release-world! w)
        (flush! w)))))

(def ^:dynamic *cleanup-test-binding* :outside)

(deftest refused-entry-leaves-enclosing-finalizers-intact
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0}) events (atom [])]
        (core/with-world w
          (let [r (reply
                   (task
                    (try
                      (try :body
                           (finally
                             (try (core/with-path [:path] (swap! events conj :unexpected))
                                  (catch #?(:clj Throwable :cljs :default) _ (swap! events conj :refused)))
                             #?(:cljs
                                (try (binding [*cleanup-test-binding* :inside] (swap! events conj *cleanup-test-binding*))
                                     (catch :default _ (swap! events conj *cleanup-test-binding*))))))
                      (finally (swap! events conj :outer)))))]
            (flush! r some?)
            (is (= [:body false] @r))
            (is (= #?(:clj [:refused :outer] :cljs [:refused :inside :outer]) @events))))
        (core/release-world! w)
        (flush! w)))))

(deftest pure-inline-finally-in-a-cleanup-clause
  (let [w (core/world {:slice-ms 0}) events (atom [])]
    (core/with-world w
      (let [r (reply (task (try :body
                                (finally (try (swap! events conj :inner)
                                              (finally (swap! events conj :exit)))))))]
        (is (= [:body false] @r))
        (is (= [:inner :exit] @events))))
    (core/release-world! w)))

(deftest waiting-fork-keeps-its-version-token
  (with-turns
    (fn [flush!]
      (let [p (core/world {:slice-ms 0}) w (core/fork! p) target (core/fork! p {:owner w})
            token (nth (first (rows/g w rows/W-LINEAGE)) 3)
            ok (atom nil) op (engine/cleanup-operation w target (fn [f _] (reset! ok f) nil))]
        (core/with-world w
          (core/observe! (spin (try :body (finally (core/await-finalization op)))) (fn [_ _])))
        (flush!)
        (core/release-world! w)
        (flush!)
        (is (not (rows/token-dead? token)))
        (is (not (core/complete? w)))
        (@ok :done)
        (flush! w)
        (is (rows/token-dead? token))
        (core/release-world! p)
        (flush! p)))))

(deftest completed-child-operation-is-shared-and-repeatable
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0}) child (core/fork! w)
            seen (atom []) starts (atom 0)
            op (engine/cleanup-operation w child (fn [ok _] (swap! starts inc) (core/on-complete child #(ok :closed))))
            observe (fn [] (task (try :body (finally (swap! seen conj (core/await-finalization op))))))]
        (core/with-world w
          (let [a (reply (observe)) b (reply (observe))]
            (core/release-world! child)
            (flush! child)
            (let [c (reply (observe))]
              (doseq [result [a b c]] (flush! result some?))
              (is (= [:body false] @a @b @c))
              (is (= [:closed :closed :closed] @seen))
              (is (= 1 @starts)))))
        (core/release-world! w)
        (flush! w)))))

(deftest inherited-waiters-use-separate-turn-units
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0 :budget 1}) target (core/fork! w)
            ok (atom nil) visits (atom 0)
            op (engine/cleanup-operation w target (fn [f _] (reset! ok f) nil))
            tasks (core/with-world w
                    (mapv (fn [_] (task (try :body (finally (try (core/await-finalization op)
                                                                 (catch #?(:clj Throwable :cljs :default) _
                                                                   (swap! visits inc))))))) (range 5)))]
        (flush!)
        (let [child (core/fork! w)]
          (engine/host! child (fn []))
          (is (<= @visits 1))
          (flush! visits #(= (count tasks) %))
          (is (= (count tasks) @visits))
          (@ok :done)
          (core/release-world! w)
          (flush! w))))))

(deftest native-operation-can-declare-its-owned-resource
  (with-turns
    (fn [flush!]
      (let [parent (core/world {:slice-ms 0}) child (core/fork! parent)
            capability (atom nil) finish-resource (atom nil) ready (atom nil)
            refused? (fn [w] (try (engine/cleanup-operation w (fn [_ _])) false
                                  (catch #?(:clj Exception :cljs :default) e
                                    (= :cleanup-operation (:reason (ex-data e))))))
            start (fn [ok _]
                    (is (refused? child))
                    (reset! finish-resource ok)
                    (reset! capability (engine/cleanup-operation
                                        parent (fn [done _] (reset! ready done) nil))))]
        (is (refused? parent))
        (with-redefs [host/execute-or! (fn [_ _ f] (f))]
          (let [resource (core/with-world child (reply (task (core/await-op start))))]
            (flush!)
            (is (some? @capability))
            (when @capability
              (let [observed (core/with-world parent
                               (reply (task (try :protected (finally (core/await-finalization @capability))))))]
                (flush!)
                (is (nil? @observed))
                (@finish-resource :physical)
                (@ready :closed)
                (doseq [result [resource observed]] (flush! result some?))
                (is (= [:physical false] @resource))
                (is (= [:protected false] @observed))))))
        (core/release-world! parent)
        (flush! parent)))))

(deftest caller-operands-own-their-finalizers
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0}) child (core/fork! w) starts (atom 0)
            op (engine/cleanup-operation w child (fn [ok _] (swap! starts inc) (ok :ready) nil))]
        (core/with-world w
          (let [opts (reply (task (core/task-with (try {} (finally (core/await-finalization op))) :child) :outer))
                init (reply (task (core/aseq [s (try 0 (finally (core/await-finalization op)))] nil) :outer))]
            (doseq [result [opts init]] (flush! result some?))
            (is (= [:outer false] @opts @init))
            (is (= 1 @starts))))
        (core/release-world! child)
        (core/release-world! w)
        (flush! w)))))

(deftest finalizer-cannot-demand-through-host-wait
  (let [w (core/world {:slice-ms 0}) events (atom [])]
    (core/with-world w
      (let [cold (spin (swap! events conj :demand))
            r (reply (task (try :body (finally (core/value-async cold (fn [_ _] (swap! events conj :callback)))))))]
        (is (= :finalizer (:reason (ex-data (first @r)))))
        (is (empty? @events))))
    (core/release-world! w)))

(deftest terminal-target-admits-first-observation
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0}) child (core/fork! w) starts (atom 0)
            op (engine/cleanup-operation w child (fn [ok _] (swap! starts inc) (core/on-complete child #(ok :closed))))]
        (core/release-world! child)
        (flush! child)
        (let [r (core/with-world w (reply (task (try :body (finally (core/await-finalization op))))))]
          (flush! r some?)
          (is (= [:body false] @r))
          (is (= 1 @starts)))
        (core/release-world! w)
        (flush! w)))))

(deftest transfer-cannot-invert-an-outstanding-join
  (with-turns
    (fn [flush!]
      (let [root (core/world {:slice-ms 0}) w (core/fork! root) child (core/fork! w)
            registered (atom false)
            op (engine/cleanup-operation w child (fn [ok _]
                                                   (let [withdraw (core/on-complete child #(ok :closed))]
                                                     (reset! registered true)
                                                     withdraw)))
            r (core/with-world w (reply (task (try :body (finally (core/await-finalization op))))))]
        (flush! registered true?)
        (is (core/transfer! child root))
        (is (false? (core/transfer! w child)))
        (core/release-world! child)
        (flush! child)
        (flush! r some?)
        (is (= [:body false] @r))
        (core/release-world! root)
        (flush! root)))))

(defn check-host-admissions [body]
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0}) publication (atom nil)
            _ (core/install-handlers! w {:site #(reset! publication %)})
            t (core/with-world w (task (core/savepoint :site 0)))]
        (flush!)
        (let [p @publication instance (core/instantiate p)
              cold (core/with-world w (spin :cold))]
          (doseq [[label f] [[:observe #(core/observe! cold (fn [_ _]))]
                             [:pin #(core/pin! cold)]
                             [:join #(core/on-joined t (fn []))]
                             [:completion #(core/on-complete w (fn []))]
                             [:instantiate #(core/instantiate p)]
                             [:activate #(core/activate! instance :value)]
                             [:consume #(core/consume! p 0)]]]
            (let [r (reply (body w f))]
              (flush! r some?)
              (is (= :finalizer (:reason (ex-data (first @r)))) (name label))))
          (core/release-world! instance)
          (core/dispose! p)
          (core/release-world! w)
          (flush! w))))))

(deftest host-admission-entries-enforce-the-finalizer-domain
  (check-host-admissions (fn [w f] (core/with-world w (task (try :body (finally (f))))))))

(deftest terminal-target-with-unpublished-result-shares-registration
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0}) child (core/fork! w)
            callback (atom nil) starts (atom 0)
            op (engine/cleanup-operation w child (fn [ok _] (swap! starts inc) (reset! callback ok) nil))
            observe (fn [] (reply (task (try :body (finally (core/await-finalization op))))))]
        (core/with-world w
          (let [first-wait (observe)]
            (flush! callback some?)
            (core/release-world! child)
            (flush! child)
            (let [second-wait (observe)]
              (flush!)
              (is (nil? @first-wait))
              (is (nil? @second-wait))
              (@callback :closed)
              (doseq [result [first-wait second-wait]] (flush! result some?))
              (is (= [:body false] @first-wait @second-wait))
              (is (= 1 @starts)))))
        (core/release-world! w)
        (flush! w)))))

(defn check-deferred-ingress [clause]
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0}) other (core/fork! w)]
        (doseq [[submit target] [[core/send-world! w] [core/send-world! other] [engine/host! other] [core/host-call! other] [core/host-call! other]]]
          (let [ran (atom false)
                result (reply (clause w #(submit target (fn [] (reset! ran true)))))]
            (flush! result some?)
            (is (= :finalizer (:reason (ex-data (first @result)))))
            (is (false? @ran))))
        (core/release-world! w)
        (flush! w)))))

(defn check-owner-reservation [wait-task kind]
  (with-turns
    (fn [flush!]
      (let [root (core/world {:slice-ms 0}) w (core/fork! root) target (core/fork! w)
            pub (atom nil) accept (atom nil)
            registered (atom false)
            op (engine/cleanup-operation w target (fn [ok _]
                                                    (let [withdraw (core/on-complete target #(ok :done))]
                                                      (reset! registered true)
                                                      withdraw)))
            waiting (reply (wait-task w op))
            host! engine/host!]
        (core/install-handlers! root {:p #(reset! pub %)})
        (let [source (core/with-world root (task (core/savepoint :p 0)))]
          (flush! registered true?)
          (flush! pub some?)
          (let [candidate (case kind
                            :instance (core/instantiate @pub {:owner target})
                            :consume (first (core/consume! @pub 1 {:owner target}))
                            :fork (let [enqueue host/mpsc-add!]
                                    (with-redefs [host/mpsc-add! (fn [q f]
                                                                   (if (identical? q (rows/g target rows/W-INGRESS))
                                                                     (reset! accept f) (enqueue q f)))]
                                      (core/fork! root {:owner target}))))]
            (is (core/transfer! target root))
            (let [moved? (core/transfer! w candidate)]
              (is (false? moved?) (name kind))
              (if (= kind :fork) (host! target @accept) (core/activate! candidate :go))
              (flush!)
              (core/release-world! target)
              (when-not moved? (flush! target) (flush! waiting some?))
              (is (= [:body false] @waiting) (name kind))
              (core/release-world! w)
              (core/dispose! @pub)
              (core/release-world! root)
              (flush! root))))))))

(defn check-detached-terminal [wait-task]
  (doseq [last-event [:resolve :reject :hook-return :start-return]]
    (with-turns
      (fn [flush!]
        (let [root (core/world {:slice-ms 0}) w (core/fork! root) target (core/fork! w)
              cap (atom nil) settle (atom nil) starts (atom 0)
              physical (atom []) during-start (atom nil)
              run-next! (fn [] (let [f (first @physical)] (swap! physical subvec 1) (f)))
              observe (fn [] (let [result (reply (wait-task w @cap))] (flush! result some?) @result))
              start (fn [ok err]
                      (reset! settle (if (= last-event :reject) err ok))
                      (reset! cap (engine/cleanup-operation w (fn [notify _] (swap! starts inc) (notify :closed) nil)))
                      (when (= last-event :hook-return) (core/on-cancel! (fn [] nil)))
                      (when (= last-event :start-return) (@during-start)))]
          (with-redefs [host/execute-or! (fn [_ _ f] (swap! physical conj f))]
            (let [native (core/with-world target (task (core/await-op start {:detach? true})))
                  detach! (fn []
                            (is (core/transfer! target root))
                            (core/cancel-task! native)
                            (flush!))
                  refused! (fn []
                             (is (= :await-finalization (:reason (ex-data (first (observe))))) (name last-event))
                             (is (zero? @starts)))]
              (flush!)
              (reset! during-start (fn [] (detach!) (@settle :done) (refused!)))
              (run-next!)
              (when-not (= last-event :start-return)
                (detach!)
                (when (= last-event :hook-return) (@settle :done))
                (refused!)
                (if (= last-event :hook-return) (run-next!) (@settle :done)))
              (is (= [:body false] (observe)) (name last-event))
              (core/release-world! root)
              (flush! root))))))))

(defn check-reentrant-receipts [wait-task]
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0 :verify? true
                           :hook (fn [w [tag]] (when (#{:await-finalization :finalizer-exit} tag)
                                                 (core/assoc-in-world! w [:hook] tag)))})
            t (core/fork! w) op (engine/cleanup-operation w t (fn [ok _] (ok :done) nil))
            r (reply (wait-task w op))]
        (flush! r some?)
        (is (= [:body false] @r))
        (doseq [[field tag] [[:adapter-starts :await-finalization] [:handoff :finalizer-exit]]]
          (when (verify?) (is (= [tag] (keep #(when (get % field) (first (:item %))) (seq (rows/g w rows/W-LOG)))))))
        (core/release-world! t)
        (core/release-world! w)
        (flush! w)))))

(defn- native-wait [w op]
  (core/with-world w (task (try :body (finally (core/await-finalization op))))))

(deftest all-owner-installations-preserve-joins
  (doseq [kind [:instance :consume :fork]] (check-owner-reservation native-wait kind)))

(deftest finalizers-cannot-submit-deferred-host-ingress
  (check-deferred-ingress (fn [w f] (core/with-world w (task (try :body (finally (f))))))))

(deftest native-detachment-is-not-physical-completion (check-detached-terminal native-wait))
(deftest reentrant-receipts-identify-their-own-transition (check-reentrant-receipts native-wait))

(deftest refused-binding-leaves-the-outer-frame
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0}) t (core/fork! w) seen (atom []) starts (atom 0)
            op (engine/cleanup-operation w t (fn [_ _] (swap! starts inc)))
            r (core/with-world w
                (reply (task (try :body
                                  (finally
                                    (try (binding [*cleanup-test-binding* :inside] (core/await-finalization op))
                                         (catch #?(:clj Throwable :cljs :default) e
                                           (swap! seen conj [(:reason (ex-data e)) *cleanup-test-binding*])))
                                    (swap! seen conj *cleanup-test-binding*))))))]
        (flush!)
        (is (= [[:finalizer :outside] :outside] @seen))
        (is (= [:body false] @r))
        (is (zero? @starts))
        (core/release-world! w)
        (flush! w)))))

#?(:cljs
   (deftest queued-transfer-balanced-at-both-reply-boundaries
     (doseq [slow [:old :new]]
       (with-turns
         (fn [flush!]
           (let [root (core/world {:slice-ms 0}) old (core/fork! root) new (core/fork! root) child (core/fork! old)]
             (rows/s! (if (= slow :old) old new) rows/W-INLINE false)
             (is (thrown? js/Error (core/transfer! child new)))
             (flush!)
             (is (some? (try (engine/cleanup-operation old child (fn [_ _] nil))
                             (catch :default _ nil))) (name slow))
             (is (zero? (if-let [k (rows/g new rows/W-KIDS)] (host/kids-count k) 0)))
             (core/release-world! root)
             (flush! root)
             (is (every? core/complete? [child old new root]) (name slow))))))))

#?(:clj
   (defn check-terminal-snapshot [wait-task]
     (doseq [at [:declaration :admission]]
       (let [w (core/world {:verify? true :slice-ms 0}) child (core/fork! w)
             cell (rows/g child rows/W-KID-TOKEN) read-token host/kid-token
             entered (promise) go (promise) finished (promise)
             reads (atom 0) finish host/kid-finish! worker (Thread/currentThread)
             register (fn [ok _] (ok :ready) nil)
             cap (when (= at :admission) (engine/cleanup-operation w child register))
             await! (fn [p] (when (= ::timeout (deref p 4000 ::timeout)) (throw (ex-info "worker deadline" {}))))]
         (with-redefs [host/kid-finish! (fn [c why]
                                          (when (identical? cell c) (deliver entered true) (await! go))
                                          (let [old (finish c why)] (when (identical? cell c) (deliver finished true)) old))
                       host/kid-token (fn [c]
                                        (let [snapshot (read-token c)]
                                          (when (and (identical? c cell) (identical? (Thread/currentThread) worker)
                                                     (= (swap! reads inc) (if (= at :admission) 2 1)))
                                            (deliver go true) (await! finished))
                                          snapshot))]
           (let [closing (future (core/release-world! child))]
             (await! entered)
             (try
               (let [op (or cap (engine/cleanup-operation w child register))
                     result (let [h (wait-task w op)] (deliver go true) (core/value h 3000 ::timeout))
                     witness (some #(when (= :await-finalization (first (:item %))) (last (:item %))) (rows/g w rows/W-LOG))
                     path [(core/world-id child) (core/world-id w)]]
                 (is (= :body result))
                 (when (verify?)
                   (is (= path (last (:declared witness))))
                   (is (or (:terminal witness) (= path (:owners witness))))))
               (finally (deliver go true) (await! closing)))))
         (core/release-world! w)))))

#?(:clj (deftest terminal-evidence-uses-one-snapshot (check-terminal-snapshot native-wait)))

#?(:clj
   (deftest interrupted-transfer-balanced-at-both-reply-boundaries
     (doseq [phase [:old :new]]
       (with-turns
         (fn [flush!]
           (let [root (core/world {:slice-ms 0}) old (core/fork! root) new (core/fork! root) child (core/fork! old)
                 queued (promise) exec host/execute-surely!]
             (flush!)
             (rows/s! (if (= phase :old) old new) rows/W-INLINE false)
             (with-redefs [host/execute-surely! (fn [ex f] (exec ex f) (deliver queued (Thread/currentThread)))]
               (let [answer (future (try (core/transfer! child new) (catch InterruptedException _ :interrupted)))
                     thread (deref queued 3000 nil)]
                 (is (some? thread))
                 (when thread (.interrupt ^Thread thread))
                 (is (= :interrupted (deref answer 3000 ::timeout)))))
             (flush!)
             (is (some? (try (engine/cleanup-operation old child (fn [_ _] nil))
                             (catch Exception _ nil))) (name phase))
             (is (zero? (if-let [k (rows/g new rows/W-KIDS)] (host/kids-count k) 0)))
             (core/release-world! root)
             (flush! root)
             (is (every? core/complete? [child old new root]))))))))

#?(:clj
   (deftest interrupted-running-reservation-returns-its-late-token
     (let [root (core/world) child (core/fork! root) owner (core/fork! root)
           caller (promise) added (promise) resume (promise) balanced (promise)
           add! host/kids-add!]
       (with-redefs [host/kids-add! (fn [k n]
                                      (let [v (add! k n)]
                                        (when (identical? k (rows/g owner rows/W-KIDS))
                                          (if (pos? n)
                                            (do (deliver added true)
                                                (when (= ::timeout (deref resume 4000 ::timeout))
                                                  (throw (ex-info "reservation deadline" {}))))
                                            (deliver balanced true)))
                                        v))]
         (let [result (future (core/without-inline-turns
                               (fn [] (deliver caller (Thread/currentThread))
                                 (try (core/transfer! child owner) (catch InterruptedException _ :interrupted)))))]
           (try
             (is (true? (deref added 3000 false)))
             (.interrupt ^Thread (deref caller 3000 nil))
             (is (= :interrupted (deref result 2000 ::timeout)))
             (finally (deliver resume true)))
           (is (true? (deref balanced 3000 false)))))
       (core/release-world! root)
       (is (true? (core/await-complete root 2000 false))))))

#?(:clj
   (deftest expanded-binding-installation-is-guarded
     (with-turns
       (fn [flush!]
         (let [w (core/world) target (core/fork! w) op (engine/cleanup-operation w target (fn [_ _] nil))
               seen (atom nil)
               h (core/with-world w
                   (task (try :body
                              (finally
                                (try (let []
                                       (clojure.core/push-thread-bindings {#'*cleanup-test-binding* :inside})
                                       (try (core/await-finalization op)
                                            (finally (clojure.core/pop-thread-bindings))))
                                     (catch Throwable _ (reset! seen *cleanup-test-binding*)))))))]
           (flush!)
           (is (= :outside @seen))
           (core/release-world! target)
           (core/release-world! w)
           (flush! w))))))

(defn check-one-shot-admission [run-finally]
  (doseq [[op local?] (concat (map vector [:resume :abandon :dispose :release :instance :start :fork :copy])
                              [[:abandon true] [:dispose true] [:settled true]])]
    (with-turns
      (fn [flush!]
        (let [owner (core/world {:slice-ms 0 :verify? true}) caller (if local? owner (core/world {:slice-ms 0}))
              session (sp/open! owner {:seed 0})
              p (atom nil) _ (core/install-handlers! owner {:p #(reset! p %)})
              target (core/with-world owner (task (core/savepoint :p :payload)))
              answer (reply target)
              _ (flush! p some?)
              pub @p
              anchor {::sp/session session ::sp/pub pub :savepoint/world owner ::sp/seed 0}
              instance (when (= op :instance) (sp/fork! anchor))
              call (case op
                     :resume #(core/resume! pub :bad)
                     :settled #(core/abandon! pub)
                     :abandon #(core/abandon! pub)
                     :dispose #(core/dispose! pub)
                     :release #(core/release! target)
                     :instance #(sp/resume! instance :bad)
                     :start #(sp/start! session (fn [] (task :bad)))
                     :fork #(sp/fork! anchor)
                     :copy #(sp/copy! anchor 1))
              _ (when (= op :settled) (core/resume! pub :retry))
              indexes @(.-fork-indices session)
              result (reply (run-finally caller call))]
          (flush! result some?)
          (cond
            (= op :settled) (is (= [:body false] @result))
            (#{:abandon :dispose} op)
            (if local?
              (do (is (= [:body false] @result)) (is (= :abandoned (engine/publication-phase pub))))
              (do (is (= :lineage (some-> @result first ex-data :reason)))
                  (is (= :pending (engine/publication-phase pub)))))
            (= op :release)
            (let [handles (atom nil)]
              (is (= :lineage (some-> @result first ex-data :reason)))
              (engine/host! owner #(reset! handles (rows/gl (engine/row-of target) rows/HANDLES)))
              (flush! handles some?)
              (is (= 1 @handles)))
            :else
            (do (is (= :finalizer (some-> @result first ex-data :reason)) (name op))
                (is (= :pending (engine/publication-phase pub)) (name op))
                (is (= (vals indexes) (vals @(.-fork-indices session))) (name op))
                (is (nil? @(.-task session)))
                (when instance (is (true? (sp/pending? instance))) (when (sp/pending? instance) (sp/abandon! instance)))))
          (core/resume! pub :retry)
          (flush! answer some?)
          (if (and local? (#{:abandon :dispose} op))
            (is (true? (second @answer)))
            (is (= [:retry false] @answer) (name op)))
          (core/release-world! owner)
          (flush! owner)
          (core/release-world! caller)
          (flush! caller))))))

(defn check-watch-domain [run-finally]
  (doseq [kind [:signal :atom]]
    (with-turns
      (fn [flush!]
        (let [w (core/world {:slice-ms 0}) seen (atom [])
              ref (core/with-world w (if (= kind :signal) (core/signal w 0) (core/atom 0)))
              write (fn [n] (if (= kind :signal) (core/write! ref n) (reset! ref n)))]
          (core/with-world w
            (add-watch ref :test (fn [_ _ _ n] (core/send-world! w #(swap! seen conj n))))
            (let [a (reply (task (write 1))) b (reply (run-finally w #(write 2)))]
              (flush! seen #(= 2 (count %)))
              (is (= [1 2] @seen))
              (is (false? (second @a)))
              (is (= [:body false] @b)))
            (let [registered (reply (run-finally w #(add-watch ref :hidden (fn [& _] (swap! seen conj :hidden)))))
                  removed (reply (run-finally w #(remove-watch ref :test)))]
              (flush! registered some?)
              (flush! removed some?)
              (is (= :finalizer (some-> @registered first ex-data :reason)))
              (is (= [:body false] @removed))
              (write 3)
              (is (= [1 2] @seen))))
          (core/release-world! w)
          (flush! w))))))

(defn- finally-call [w f] (core/with-world w (task (try :body (finally (f))))))
(deftest one-shot-effects-admitted-before-claim (check-one-shot-admission finally-call))
(deftest watches-run-as-host-callbacks (check-watch-domain finally-call))

(deftest watch-key-methods-run-outside-the-lifetime-monitor
  ;; §3.1: a watch table is computed outside the lifetime monitor and
  ;; installed under it only if the table is still the one read
  ;; (identical?), its world still admitted. Nine watches first: the table
  ;; is a hash map, so adding a key calls its hash.
  (let [outcome #(try (%) :installed
                      (catch #?(:clj Exception :cljs :default) e (or (:reason (ex-data e)) (:type (ex-data e)))))
        key-with (fn [hash-fn]
                   #?(:clj (reify Object (hashCode [_] (hash-fn) 7) (equals [this o] (identical? this o)))
                      :cljs (reify IHash (-hash [_] (hash-fn) 7) IEquiv (-equiv [this o] (identical? this o)))))
        rows (cond-> [["a key whose hash releases the watched world"
                       (fn [w s _] #(core/release-world! w))
                       ::core/released]
                      ["a key whose hash removes and restores a watch: an equal table of another identity"
                       (fn [_ s f0] (let [once (atom false)]
                                      #(when (compare-and-set! once false true) (remove-watch s 0) (add-watch s 0 f0))))
                       :reentrant-watch]
                      ["a constant-hash key that installs a fresh watch under another key on every hash"
                       ;; bounded, so the livelock this refuses terminates without the fix
                       (fn [_ s _] (let [n (atom 0)] #(when (< (swap! n inc) 50) (add-watch s :other (fn [& _])))))
                       :reentrant-watch]]
               #?@(:clj [true (conj ["a key whose hash needs the lifetime monitor on another thread"
                                     (fn [_ _ _]
                                       (let [other (core/world)]
                                         #(when (= ::timeout (deref (future (core/with-world other (core/signal 1))) 2000 ::timeout))
                                            (throw (ex-info "waited for the lifetime monitor" {:reason :waited})))))
                                     :installed])]))]
    (doseq [[what hash-fn expected] rows]
      (let [w (core/world)
            s (core/with-world w (core/signal 0))
            f0 (fn [& _])
            _ (doseq [i (range 9)] (add-watch s i f0))
            calls (atom 0)
            h (hash-fn w s f0)
            k (key-with #(do (swap! calls inc) (h)))]
        (is (= expected (outcome #(add-watch s k (fn [& _])))) what)
        (is (= 1 @calls) (str what ": hashed once"))
        (core/release-world! w)))
    ;; the installations a thread computes are its own, never conveyed, and
    ;; only a commit that changes a table's identity marks them
    #?(:clj
       (doseq [[what nested]
               [["a future installing another handler, awaited by the key's hash: retried"
                 (fn [w h] @(future (engine/install-handlers! w {:other h})))]
                ["an empty nested install, then another thread's: retried"
                 (fn [w h] (engine/install-handlers! w {}) @(future (engine/install-handlers! w {:other h})))]]]
         (let [w (core/world) h (fn [_])
               _ (engine/install-handlers! w (zipmap (range 9) (repeat h)))
               once (atom false)
               k (key-with #(when (compare-and-set! once false true) (nested w h)))]
           (is (= :installed (outcome #(engine/install-handlers! w {k h}))) what)
           (is (every? #(contains? (rows/g w rows/W-SP-HANDLERS) %) [k :other]) what)
           (core/release-world! w))))))

(deftest refused-region-releases-acquisitions
  (let [w (core/world {:slice-ms 0}) seen (atom []) d (core/deferred w)
        r (core/with-world w
            (reply (task
                    (try :body
                         (finally
                           (try (do (swap! seen conj :acquired)
                                    (try (core/await d) (finally (swap! seen conj :released))))
                                (catch #?(:clj Throwable :cljs :default) _ nil))
                           #?@(:clj
                               [(let [n (count (get-thread-bindings))]
                                  (try (with-local-vars [x 1] (core/await d)) (catch Throwable _ nil))
                                  (swap! seen conj (= n (count (get-thread-bindings)))))
                                (try (with-open [r (reify java.io.Closeable (close [_] (swap! seen conj :closed)))]
                                       (core/await d)) (catch Throwable _ nil))
                                (try (do (do (push-thread-bindings {#'*cleanup-test-binding* :inside}) nil)
                                         (try (core/await d) (finally (pop-thread-bindings))))
                                     (catch Throwable _ (swap! seen conj *cleanup-test-binding*)))]))))))]
    (is (= [:body false] @r))
    (is (= [:acquired :released #?@(:clj [true :closed :outside])] @seen))
    (core/release-world! w)))

(deftest fresh-ownership-does-not-walk-ancestors
  (doseq [path [:default :other-owner :effect :instantiate :consume]]
    (with-turns
      (fn [flush!]
        (let [root (core/world {:slice-ms 0}) parent (core/fork! root)
              pub (atom nil) _ (core/install-handlers! root {:p #(reset! pub %)})
              h (core/with-world root (task (core/savepoint :p 0)))
              _ (flush! pub some?)
              cell (rows/g parent rows/W-KID-TOKEN)
              read-token host/kid-token accept host/kid-accept!
              gate (core/deferred parent) reads (atom 0) accepts (atom 0)]
          (with-redefs [host/kid-token (fn [c] (when (identical? c cell) (swap! reads inc)) (read-token c))
                        host/kid-accept! (fn [c t] (swap! accepts inc) (accept c t))]
            (case path
              :default (core/fork! parent)
              :other-owner (core/fork! root {:owner parent})
              :effect (core/with-world parent
                        (task (let [[side _] (core/fork)] (when (= side :parent) (core/await gate)))))
              :instantiate (doto (core/instantiate @pub {:owner parent}) (core/activate! nil))
              :consume (doto (first (core/consume! @pub 1 {:owner parent})) (core/activate! nil)))
            (flush!)
            (is (= [0 1] [@reads @accepts]) (name path)))
          (core/dispose! @pub)
          (core/release-world! root)
          (flush! root)
          (host/fence! h))))))

(defn check-session-close [run-finally]
  (with-turns
    true
    (fn [flush!]
      (let [w (core/world {:slice-ms 0}) caller (core/world {:slice-ms 0})
            s (sp/open! w) child (sp/fork-world! s w)
            remaining (atom nil) answer (atom nil)
            failed #(reset! answer [:err (ex-data %)])
            reopen (fn [_]
                     ;; Let the manual executor advance the root's turn.
                     (engine/host!
                      w
                      (fn []
                        (try (let [new-session (sp/open! w)]
                               (reset! answer [:ok new-session (sp/session w)]))
                             (catch #?(:clj Throwable :cljs :default) e (failed e))))))
            closed (fn []
                     ((sp/close-op s) reopen failed)
                     (reset! remaining (sp/live-world-count s)))
            r (reply (run-finally caller closed))]
        (flush! r some?)
        (flush! answer some?)
        (is (= [:body false] @r))
        (is (= 0 @remaining) "the finalizer claimed the child before it returned")
        (is (core/complete? child))
        (is (= :ok (first @answer)))
        (is (identical? (second @answer) (nth @answer 2 nil)))
        (core/release-world! caller)
        (flush! caller)
        (core/release-world! w)
        (flush! w)))))

(deftest finalizer-can-close-session (check-session-close finally-call))

(defn check-copied-release [make-task]
  (doseq [mode [:finalizer :body :instance :cleaner]]
    (with-turns
      (fn [flush!]
        (let [w (core/world {:verify? true :slice-ms 0})
              actions (atom []) on-collect host/on-collect!
              s (if (= mode :cleaner)
                  ;; the generation's carrier registers when the creation commits
                  (with-redefs [host/on-collect! (fn [ref f]
                                                   (swap! actions conj f)
                                                   (on-collect ref f))]
                    (let [s (core/deferred w)] (flush!) s))
                  (core/signal w :parent))
              d (core/deferred w)
              pub (atom nil)
              _ (core/install-handlers! w {:p #(reset! pub %)})
              _ (flush!)
              id (rows/g (engine/row-of s) rows/ID)
              handles (fn [world]
                        (let [answer (atom ::pending)]
                          (engine/host! world #(reset! answer (some-> (host/mget (rows/g world rows/W-REG) id)
                                                                      (rows/gl rows/HANDLES))))
                          (flush! answer #(not= ::pending %))
                          @answer))
              seen (atom nil)
              drop-it (fn [] (core/release! s) (core/release! s) (reset! seen (core/processing-world)))
              t (make-task w mode d drop-it)
              _ (flush!)
              child (if (= mode :instance)
                      (let [c (core/instantiate @pub)] (core/activate! c :go) c)
                      (core/fork! w))]
          (case mode
            :instance nil
            :finalizer (core/release-world! child)
            (core/deliver! (core/in-world child d) :go))
          (flush! seen some?)
          (is (identical? child @seen))
          ;; fork = snapshot: the copied body released the creator's handle
          ;; object. It is invalid everywhere and its generation ended in the
          ;; creating world (accounted through that world's ingress); the
          ;; child keeps the row it inherited
          (if (= mode :finalizer) (flush! child) (is (= 1 (handles child))))
          (flush!)
          (is (nil? (handles w)) (name mode))
          (if (= mode :cleaner)
            (do (is (= 1 (count @actions))) ((first @actions)) ((first @actions)))
            (do (is (true? (= ::core/released (:type (ex-data (try (core/value-async s (fn [_ _])) nil
                                                                   (catch #?(:clj Throwable :cljs :default) e e)))))))
                (is (nil? (core/release! s)) "idempotent")))
          (flush!)
          (is (nil? (handles w)))
          (when @pub (core/dispose! @pub))
          (core/release-world! w)
          (flush! w)
          (host/fence! t))))))

(deftest copied-release-ends-the-creators-generation
  ;; fork = snapshot (review B3): a copied body's release! invalidates the
  ;; handle object and is accounted in the world that created the row
  (when (verify?)
    (check-copied-release
     (fn [w mode d drop-it]
       (core/with-world w
         (case mode
           :instance (task (core/savepoint :p nil) (drop-it))
           :finalizer (task (try (core/await d) (finally (drop-it))))
           (task (core/await d) (drop-it))))))))

(defn- released-call? [f]
  (try (f) false
       (catch #?(:clj Throwable :cljs :default) e (true? (= ::core/released (:type (ex-data e)))))))

(deftest explicit-release-always-checks-host-admission
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0})
            handles [(core/signal w 0) (core/deferred w)]]
        (core/release-world! w)
        (flush! w)
        (doseq [h handles]
          (dotimes [_ 2] (is (released-call? #(core/release! h)))))))))

(deftest released-world-admits-host-abandonment
  ;; §8.2 (2026-12-01, option C): T21 cancels the task parked on the
  ;; publication and ends it (`:abandoned`, no longer pending); an
  ;; abandonment after it is admitted and does nothing.
  (with-turns
    (fn [flush!]
      (let [w (core/world {:slice-ms 0}) publication (atom nil)
            _ (core/install-handlers! w {:p #(reset! publication %)})
            t (core/with-world w (task (core/savepoint :p nil)))]
        (flush! publication some?)
        (core/release-world! w)
        (flush! w)
        (is (= :abandoned (engine/publication-phase @publication)))
        (is (not (released-call? #(core/abandon! @publication))))
        (flush! w)
        (is (= :abandoned (engine/publication-phase @publication)))
        (host/fence! t)))))
