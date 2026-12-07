(ns org.replikativ.spindel.tests.unbound-handle-test
  "Spec §5.0, unbound handles: a creation's handle is unbound only while its
   item is queued in its home world, and nothing on it runs inline. Every
   handle-taking operation on such a handle, from the host, from a callback
   under the home world's gate, and from a body. The world is not inline,
   so a host creation stays queued; the gate and body cases create the
   handle while the callback or slice holds the gate."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as sp :refer [spin task await await-all await-any track take!]]
            [org.replikativ.spindel.impl.engine :as engine]))

(defn- outcome [^Throwable t]
  (let [d (ex-data t)]
    (if (:type d) [(keyword (name (:type d))) (:reason d)] [(.getSimpleName (class t)) (ex-message t)])))

(defn- pending? [h] (nil? (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0)))

(defn- world [] (sp/world {:inline? false :budget 1 :slice-ms 0}))

(defn- summary [v]
  (cond (instance? org.replikativ.spindel.impl.engine.Handle v) :handle
        (fn? v) :fn
        :else v))

(defn- attempt [f]
  (try (let [v (f)]
         (if (and (instance? clojure.lang.IPending v) (not (fn? v)))
           [:delivers v]
           [:ok (summary v)]))
       (catch Throwable t [:threw (outcome t)])))

(defn- settle [[tag v :as r]]
  (if (= :delivers tag) [:delivers (deref v 5000 :no-delivery)] r))

(defn- on-host
  "(f h) from the host, h made by (mk w) and queued."
  [mk f]
  (let [w (world) h (mk w)]
    [h (settle (attempt #(f h)))]))

(defn- in-gate
  "(f h) in a callback under w's gate, h made by (mk w) while the callback
   holds the gate: [pending? outcome]."
  [mk f]
  (let [w (world) s (sp/signal w 0) hp (promise) out (promise)]
    (sp/value-async s (fn [_ _] (let [h (deref hp 5000 nil)]
                                  (deliver out [h (pending? h) (attempt #(f h))]))))
    (deliver hp (mk w))
    (let [[h p r] (deref out 10000 [nil :timeout :timeout])]
      [h p (settle r)])))

(defn- in-body
  "(f h) in a task of w, h made by (mk w) while its slice holds the gate."
  [mk f]
  (let [w (world) hp (promise) started (promise)
        t (sp/with-world w (task (let [_ (deliver started true)
                                       h (deref hp 5000 nil)]
                                   [(pending? h) (attempt #(f h))])))]
    (deref started 5000 nil)
    (deliver hp (mk w))
    (sp/value t 10000 [:timeout :timeout])))

(defn- mk-spin [w] (sp/with-world w (spin 42)))
(defn- mk-task [w] (sp/with-world w (task 42)))

(def ^:private unbound [:threw [:invalid :unbound]])
(def ^:private b7 [:threw [:invalid :host-call]])

;; [op make f host gate body], each an outcome after the change (§4.0.7 of
;; the #464 design, r8: a synchronous value on a pending handle is B7 under
;; any gate, :unbound in a body, and waits from a free thread). Before it,
;; at engine-v2 4073b439: under the home gate value-async, observe!, pin!
;; and unpin! threw a NullPointerException, the commands returned false (a
;; journaled :unbound refusal) and cancel-task! threw :cancel-task; in a
;; body the same, and await, await-all and await-any threw a
;; NullPointerException; position threw a NullPointerException under the
;; gate and in a body, permits and fork-local? a wrong-kind refusal.
(def ^:private table
  [[:value-async mk-spin #(let [p (promise)] (sp/value-async % (fn [v err?] (deliver p [v err?]))) p)
    [:delivers [42 false]] [:delivers [42 false]] unbound]
   [:observe! mk-spin #(let [p (promise)] (sp/observe! % (fn [v err?] (deliver p [v err?]))) p)
    [:delivers [42 false]] [:delivers [42 false]] unbound]
   [:pin! mk-spin #(do (sp/pin! %) :returned) [:ok :returned] [:ok :returned] unbound]
   [:unpin! mk-spin #(do (sp/unpin! %) :returned) [:ok :returned] [:ok :returned] unbound]
   [:rerun! mk-spin sp/rerun! [:ok nil] [:ok nil] unbound]
   [:write! #(sp/signal % 0) #(sp/write! % 7) [:ok nil] [:ok nil] unbound]
   [:reset! #(sp/signal % 0) #(reset! % 7) [:ok 7] [:ok 7] unbound]
   [:deliver! sp/deferred #(sp/deliver! % 7) [:ok nil] [:ok nil] unbound]
   [:post! sp/mailbox #(sp/post! % 7) [:ok nil] [:ok nil] unbound]
   [:release-permit! #(sp/semaphore % 1) sp/release-permit! [:ok nil] [:ok nil] unbound]
   [:append! sp/stream #(sp/append! % 7) [:ok nil] [:ok nil] unbound]
   [:close! sp/stream sp/close! [:ok nil] [:ok nil] unbound]
   [:cancel-task! mk-task sp/cancel-task! [:ok nil] [:ok nil] unbound]
   [:on-joined mk-task #(let [p (promise)] (sp/on-joined % (fn [] (deliver p :joined))) p)
    [:delivers :joined] [:delivers :joined] unbound]
   [:invoke-kindless #(sp/resolve-ref % (sp/world-ref (sp/mailbox %))) #(% 7) [:ok nil] [:ok nil] unbound]
   ;; synchronous values: B7 under the gate (at a650ae31 :unbound, or a
   ;; NullPointerException / wrong kind before it), :unbound in a body; a
   ;; blocking read in a body keeps its B7
   [:value mk-spin #(sp/value % 5000 ::timeout) [:ok 42] b7 b7]
   [:deref #(sp/signal % 0) deref [:ok 0] b7 b7]
   [:swap! #(sp/signal % 0) #(swap! % inc) [:ok 1] b7 unbound]
   [:swap-changed! #(sp/signal % 0) #(engine/swap-changed! % inc) [:ok true] b7 unbound]
   [:swap-deltas! #(sp/signal % 0) #(engine/swap-deltas! % (fn [v] [(inc v) nil])) [:ok 1] b7 unbound]
   [:compare-and-set! #(sp/signal % 0) #(.compareAndSet ^clojure.lang.IAtom % 0 1) [:ok true] b7 unbound]
   [:add-watch #(sp/signal % 0) #(do (add-watch % ::k (fn [& _])) :returned) [:ok :returned] b7 unbound]
   [:position sp/stream sp/position [:ok :handle] b7 unbound]
   [:ready? #(sp/with-world % (sp/from-coll [1])) sp/ready? [:ok false] b7 unbound]
   [:position-id #(sp/with-world % (sp/from-coll [1])) #(vector? (sp/position-id %)) [:ok true] b7 unbound]
   [:permits #(sp/semaphore % 1) sp/permits [:ok 1] b7 unbound]
   [:fork-local? mk-task sp/fork-local? [:ok false] b7 unbound]])

(deftest every-operation-on-an-unbound-handle
  (doseq [[op mk f host gate body] table]
    (testing (name op)
      (testing "from the host: queued behind the creation"
        (is (= host (second (on-host mk f)))))
      (testing "from a callback under the home gate"
        (let [[_ p r] (in-gate mk f)]
          (is (true? p) "the handle is unbound at the call")
          (is (= gate r))))
      (testing "from a body"
        (let [[p r] (in-body mk f)]
          (is (true? p) "the handle is unbound at the call")
          (is (= body r)))))))

(deftest a-queued-command-applies-after-the-creation
  (testing "write! and deliver! under the home gate take effect"
    (let [[h _ r] (in-gate #(sp/signal % 0) #(sp/write! % 7))]
      (is (= [:ok nil] r))
      (is (= 7 (sp/value h 5000 ::timeout))))
    (let [[h _ r] (in-gate sp/deferred #(sp/deliver! % 7))]
      (is (= [:ok nil] r))
      (is (= 7 (sp/value h 5000 ::timeout))))))

(deftest body-effects-on-an-unbound-handle
  (let [run (fn [mk body]
              (let [w (world) hp (promise) started (promise)
                    t (sp/with-world w (body hp started))]
                (deref started 5000 nil)
                (deliver hp (mk w))
                (sp/value t 10000 :timeout)))
        caught (fn [t] [:threw (outcome t)])]
    (is (= unbound (run mk-spin (fn [hp started] (task (let [_ (deliver started true) h (deref hp 5000 nil)]
                                                         (try (await h) (catch Throwable t (caught t)))))))))
    (is (= unbound (run mk-spin (fn [hp started] (task (let [_ (deliver started true) h (deref hp 5000 nil)]
                                                         (try (await-all [h]) (catch Throwable t (caught t)))))))))
    (is (= unbound (run mk-spin (fn [hp started] (task (let [_ (deliver started true) h (deref hp 5000 nil)]
                                                         (try (await-any [h]) (catch Throwable t (caught t)))))))))
    (is (= unbound (run sp/mailbox (fn [hp started] (task (let [_ (deliver started true) h (deref hp 5000 nil)]
                                                            (try (take! h) (catch Throwable t (caught t)))))))))
    (testing "track, in a computation (it runs when demanded)"
      (let [w (world) hp (promise) started (promise) out (promise)
            c (sp/with-world w (spin (let [_ (deliver started true) h (deref hp 5000 nil)]
                                       (try (track h) (catch Throwable t (caught t))))))]
        (sp/value-async c (fn [v _] (deliver out v)))
        (deref started 5000 nil)
        (deliver hp (sp/signal w 5))
        (is (= unbound (deref out 10000 :timeout)))))))
