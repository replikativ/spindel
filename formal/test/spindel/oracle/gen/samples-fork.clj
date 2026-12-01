;; Fork and savepoint log samples for the layer-2 oracle (samples 14-16): each world's own log.
;; From the repository root: clojure -M:bench -i formal/test/spindel/oracle/gen/samples-fork.clj
(require 'org.replikativ.spindel.tests.group-test 'clojure.pprint)
(in-ns 'org.replikativ.spindel.tests.group-test)
(def dir "formal/test/spindel/oracle/")
(defn dump! [path l] (spit path (with-out-str (clojure.pprint/pprint l))) [path (count l) (frequencies (map (comp first :item) l))])

;; 14: host fork of a world holding a signal, an observed computation, a task parked on a timer
;; and a task parked on an offload. The child's first turn settles the offload with err ::forked
;; (the timer stays armed), then the child writes the signal.
(let [acc (atom [])
      w (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))})
      hold (promise)]
  (binding [core/*world* w]
    (let [s (core/signal 1)
          c (spin (* 2 (iv/get-new (track s))))
          u (core/observe! c (fn [_ _]))
          t1 (task (core/sleep 60000) :never)
          t2 (task (try (core/offload (fn [] (deref hold 5000 nil) :held)) (catch Throwable _ :forked)))
          _ (core/value (core/signal 0) 200 nil)
          child (core/fork! w)
          cs (core/in-world child s)]
      (core/write! cs 5)
      (binding [core/*world* child] (core/value (core/in-world child t2) 2000 :timeout))
      (deliver hold true)
      (core/value t2 2000 :timeout)
      (core/cancel-task! t1)
      (binding [core/*world* child] (core/cancel-task! (core/in-world child t1)))
      (Thread/sleep 100)
      (core/value (core/signal 0) 200 nil)
      (prn (dump! (str dir "log-sample-14-parent.edn") (verify/log w)))
      (prn (dump! (str dir "log-sample-14-child.edn") (verify/log child)))
      (prn :divergences @acc))))
;; 15: the `(fork)` effect in a task body. The parent continues its slice with [:parent child];
;; in the child the same run is resumed at the effect with [:child nil]. Both write the signal;
;; the parent parks on a deferred, so its run scope (the fork's owner, F2) stays open until the
;; child's copy completed; the parent's completion then releases the child.
(let [acc (atom [])
      w (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))})
      kid (promise)]
  (binding [core/*world* w]
    (let [s (core/signal 1)
          c (spin (* 2 (iv/get-new (track s))))
          u (core/observe! c (fn [_ _]))
          gate (core/deferred)
          t (task (let [[side child] (core/fork)]
                    (core/write! s (if (= side :child) 20 10))
                    (when (= side :parent) (deliver kid child) (await gate))
                    side))
          child (deref kid 2000 nil)]
      (core/value (core/in-world child t) 2000 :timeout)
      (core/value (core/in-world child c) 2000 :timeout)
      (let [cl (verify/log child)]
        (core/deliver! gate :done)
        (core/value t 2000 :timeout)
        (Thread/sleep 100)
        (prn (dump! (str dir "log-sample-15-parent.edn") (verify/log w)))
        (prn (dump! (str dir "log-sample-15-child.edn") cl))
        (prn (dump! (str dir "log-sample-15-child-released.edn") (verify/log child)))
        (prn :divergences @acc)))))
;; 16: savepoints. Task a parks at a savepoint and is resumed in place; task b parks at one whose
;; publication is instantiated twice (activated with 1 and 2) and then abandoned; task c is parked
;; at a third savepoint when the instances are made, so in each instance it fails with ::forked.
(let [acc (atom [])
      w (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))})
      pubs (atom {})]
  (core/install-handlers! w {:now (fn [p] (core/resume! p (* 10 (:payload p))))
                           :default (fn [p] (swap! pubs assoc (:payload p) p))})
  (binding [core/*world* w]
    (let [x (core/signal 100)
          a (task (inc (core/savepoint :now 4)))
          _ (core/value a 1000 :timeout)
          c (task (try (core/savepoint :hold :c) (catch Exception e (if (:spindel/forked (ex-data e)) :forked :other))))
          b (task (+ (core/savepoint :choose :b) (iv/get-new (track x))))
          _ (core/value (core/signal 0) 200 nil)
          p (get @pubs :b)
          i1 (doto (core/instantiate p) (core/activate! 1))
          i2 (doto (core/instantiate p) (core/activate! 2))]
      (doseq [i [i1 i2]] (binding [core/*world* i] (core/value (core/in-world i b) 1000 :timeout) (core/value (core/in-world i c) 1000 :timeout)))
      (core/abandon! p)
      (core/abandon! (get @pubs :c))
      (try (core/value b 1000 :timeout) (catch Exception _ nil))
      (Thread/sleep 100)
      (core/value (core/signal 0) 200 nil)
      (prn (dump! (str dir "log-sample-16-parent.edn") (verify/log w)))
      (prn (dump! (str dir "log-sample-16-inst1.edn") (verify/log i1)))
      (prn (dump! (str dir "log-sample-16-inst2.edn") (verify/log i2)))
      (prn :divergences @acc))))
(shutdown-agents)
