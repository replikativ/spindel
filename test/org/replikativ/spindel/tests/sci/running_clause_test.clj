(ns org.replikativ.spindel.tests.sci.running-clause-test
  "B3/B8: a running lexical finalizer can suspend only on a declared cleanup operation."
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.tests.engine-followups-test :as followups]
            [org.replikativ.spindel.tests.lexical-cleanup-test :as lexical]
            [org.replikativ.spindel.tests.running-clause-test :refer [balanced-finally?]]
            [org.replikativ.spindel.tests.sci.support :as s :refer [checked ev]]
            [org.replikativ.spindel.testing.verify :as verify]))

(deftest a-running-clause-refuses-track-and-settled-await
  (checked
   (let [w (s/vworld)
         sig (core/signal w 0)
         d (core/deferred w)
         p (s/interpreter {:bindings {'sig sig 'd d}})]
     (core/deliver! d :ready)
     (doseq [body ["(spin (try :body (finally (track sig))))"
                   "(spin (try :body (finally (await d))))"]]
       (is (= :finalizer (try (core/value (ev w p body) 2000 ::timeout)
                              (catch Exception e (:reason (ex-data e)))))))
     (is (balanced-finally? (verify/log w)))
     (core/release-world! w)
     (is (true? (core/await-complete w 5000 ::timeout))))))

(deftest sealed-wait-resumes-the-sci-finalizer
  (checked
   (let [w (s/vworld)
         child (core/fork! w)
         ready (promise)
         op (engine/cleanup-operation w child (fn [ok _] (deliver ready ok) nil))
         p (s/interpreter {:bindings {'op op}})
         t (ev w p "(task (try :body (finally (await-finalization op))))")
         finish (deref ready 2000 nil)]
     (try
       (is (some? finish))
       (when finish (finish nil))
       (is (= :body (core/value t 2000 ::timeout)))
       (finally (core/release-world! child) (core/release-world! w))))))

(deftest macro-catch-and-nested-finalizers
  (checked
   (let [w (s/vworld) child (core/fork! w) ready (promise) events (atom [])
         op (engine/cleanup-operation w child (fn [ok _] (deliver ready ok) nil))
         p (s/interpreter {:bindings {'op op 'note #(swap! events conj %)}})]
     (try
       (let [t (ev w p "(defmacro recover [& b] (list 'try (cons 'do b) '(catch java.lang.Throwable e :recovered)))
                        (defmacro closing [op] (list 'try :body (list 'finally (list 'await-finalization op))))
                        (task (recover (closing op)) (note :suffix))")
             finish (deref ready 2000 nil) joined (promise)]
         (is (some? finish) "the finalizer registered its wait before cancellation")
         (core/on-joined t #(deliver joined true))
         (core/cancel-task! t)
         (when finish (finish nil))
         (is (= true (deref joined 2000 false)))
         (is (empty? @events)))
       (reset! events [])
       (is (= :body (s/outcome (ev w p "(task (try :body (finally (try (note :inner) (finally (note :exit))))))"))))
       (is (= [:inner :exit] @events))
       (reset! events [])
       (is (= :body (s/outcome (ev w p "(task (try (try :body (finally (try (with-path [:x] (note :bad)) (catch java.lang.Throwable e (note :refused))))) (finally (note :outer))))"))))
       (is (= [:refused :outer] @events))
       ;; A cleanup operation observes its target weakly. Keep the child
       ;; alive through registration and release it with the fixture.
       (finally (core/release-world! child) (core/release-world! w))))))

(deftest completed-target-remains-observable-in-sci
  (checked
   (let [w (s/vworld) child (core/fork! w)
         starts (atom 0) registered (promise)
         op (engine/cleanup-operation w child
                                      (fn [ok _]
                                        (swap! starts inc)
                                        (let [withdraw (core/on-complete child #(ok :closed))]
                                          (deliver registered true)
                                          withdraw)))
         ctx (s/interpreter {:bindings {'op op}})
         body "(task (try :body (finally (await-finalization op))))"]
     (try
       (let [first-wait (ev w ctx body)]
         (is (= true (deref registered 2000 ::timeout)))
         (core/release-world! child)
         (is (= :body (s/outcome first-wait)))
         (is (= :body (s/outcome (ev w ctx body))))
         (is (= 1 @starts)))
       (finally (core/release-world! w))))))

(deftest caller-operands-and-host-admission
  (let [w (s/vworld) child (core/fork! w) events (atom []) starts (atom 0)
        op (engine/cleanup-operation w child (fn [ok _] (swap! starts inc) (core/on-complete child #(ok :ready))))
        cold (core/with-world w (core/spin (swap! events conj :demand)))
        ctx (s/interpreter {:bindings {'op op 'read-cold #(core/value-async cold (fn [_ _] (swap! events conj :callback)))}})]
    (try
      (core/release-world! child)
      (is (= true (core/await-complete child 2000 ::timeout)))
      (doseq [body ["(task (try :outer (finally (await-finalization op))))"
                    "(task (task-with (try {} (finally (await-finalization op))) :child) :outer)"
                    "(task (aseq [s (try 0 (finally (await-finalization op)))] nil) :outer)"]]
        (is (= :outer (s/outcome (ev w ctx body)))))
      (is (= 1 @starts))
      (is (= [:failed {:type ::core/invalid :reason :finalizer}] (s/outcome (ev w ctx "(task (try :value (finally (read-cold))))"))))
      (is (empty? @events))
      (finally (core/release-world! w)))))

(deftest transfer-respects-an-interpreted-wait
  (let [root (s/vworld) w (core/fork! root) child (core/fork! w) ready (promise)
        op (engine/cleanup-operation w child (fn [ok _] (let [off (core/on-complete child #(ok :closed))]
                                                          (deliver ready true) off)))
        ctx (s/interpreter {:bindings {'op op}})]
    (try
      (let [t (ev w ctx "(task (try :body (finally (await-finalization op))))")]
        (is (= true (deref ready 2000 ::timeout)))
        (is (core/transfer! child root))
        (is (false? (core/transfer! w child)))
        (core/release-world! child)
        (is (= :body (s/outcome t))))
      (finally (core/release-world! root)))))

(deftest host-admission-entries-from-an-interpreted-clause
  (let [invoke (atom nil)
        ctx (s/interpreter {:bindings {'invoke (fn [] (@invoke))}})]
    (lexical/check-host-admissions (fn [w f]
                                     (reset! invoke f)
                                     (ev w ctx "(task (try :body (finally (invoke))))")))))

(defn- interpreted-wait [w op]
  (ev w (s/interpreter {:bindings {'op op}}) "(task (try :body (finally (await-finalization op))))"))

(deftest interpreted-owner-installations
  (doseq [kind [:instance :consume :fork]] (lexical/check-owner-reservation interpreted-wait kind)))
(deftest interpreted-detached-observation (lexical/check-detached-terminal interpreted-wait))
(deftest interpreted-reentrant-receipts (lexical/check-reentrant-receipts interpreted-wait))
(deftest interpreted-deferred-ingress
  (lexical/check-deferred-ingress
   (fn [w f] (ev w (s/interpreter {:bindings {'submit f}}) "(task (try :body (finally (submit))))"))))
(deftest interpreted-refused-binding-restores-frame
  (let [w (core/world) t (core/fork! w) op (engine/cleanup-operation w t (fn [_ _] nil))
        cx (s/interpreter {:bindings {'op op}})
        h (ev w cx "(def ^:dynamic *label* :outside) (def seen (atom []))
                    (task (try :body (finally (try (binding [*label* :inside] (await-finalization op))
                                                 (catch java.lang.Throwable e (swap! seen conj *label*)))
                                               (swap! seen conj *label*))))")]
    (is (= :body (core/value h 2000 ::timeout)))
    (is (= [:outside :outside] (ev w cx "@seen")))
    (core/release-world! w)))
(deftest interpreted-terminal-evidence-uses-one-snapshot (lexical/check-terminal-snapshot interpreted-wait))

(deftest interpreted-expanded-binding-installation-is-guarded
  (let [w (core/world) t (core/fork! w) op (engine/cleanup-operation w t (fn [_ _] nil))
        cx (s/interpreter {:bindings {'op op}})
        h (ev w cx "(def ^:dynamic *label* :outside) (def seen (atom nil))
                    (task (try :body (finally
                      (try (do (clojure.core/push-thread-bindings {#'*label* :inside})
                               (try (await-finalization op) (finally (clojure.core/pop-thread-bindings))))
                           (catch java.lang.Throwable e (reset! seen *label*))))))")]
    (is (= :body (core/value h 2000 ::timeout)))
    (is (= :outside (ev w cx "@seen")))
    (core/release-world! t)
    (core/release-world! w)))

(defn- interpreted-finally [w f]
  (ev w (s/interpreter {:bindings {'call f}}) "(task (try :body (finally (call))))"))

(deftest interpreted-one-shot-admission (lexical/check-one-shot-admission interpreted-finally))
(deftest interpreted-watch-domain (lexical/check-watch-domain interpreted-finally))

(deftest interpreted-refusal-releases-acquisition
  (let [w (s/vworld) seen (atom []) d (core/deferred w)
        resource (reify java.io.Closeable (close [_] (swap! seen conj :closed)))
        p (s/interpreter {:bindings {'note #(swap! seen conj %) 'd d 'resource resource}
                          :classes {(symbol (.getName (class resource))) (class resource)}})]
    (is (= :body
           (s/outcome
            (ev w p "(def ^:dynamic *label* :outside)
                     (task
                      (try :body
                           (finally
                            (try (do (note :acquired)
                                     (try (await d) (finally (note :released))))
                                 (catch java.lang.Throwable _ nil))
                            (let [n (count (get-thread-bindings))]
                              (try (with-local-vars [x 1] (await d)) (catch java.lang.Throwable _ nil))
                              (note (= n (count (get-thread-bindings)))))
                            (try (with-open [r resource] (await d)) (catch java.lang.Throwable _ nil))
                            (try (do (do (push-thread-bindings {#'*label* :inside}) nil)
                                     (try (await d) (finally (pop-thread-bindings))))
                                 (catch java.lang.Throwable _ (note *label*))))))"))))
    (is (= [:acquired :released true :closed :outside] @seen))
    (core/release-world! w)))

(deftest interpreted-session-close (lexical/check-session-close interpreted-finally))

(deftest interpreted-copied-release
  (lexical/check-copied-release
   (fn [w mode d drop-it]
     (ev w (s/interpreter {:bindings {'d d 'drop-it drop-it}})
         (case mode
           :instance "(task (savepoint :p nil) (drop-it))"
           :finalizer "(task (try (await d) (finally (drop-it))))"
           "(task (await d) (drop-it))")))))

(defn- run-followup [w call]
  (ev w (s/interpreter {:bindings {'call call}}) "(task (call))"))

(deftest interpreted-release-is-handle-local
  (followups/check-release-is-handle-local run-followup))

(deftest interpreted-release-before-bind
  (followups/check-pending-release run-followup))

(deftest interpreted-publication-routing
  (followups/check-publication-routing run-followup))

(deftest interpreted-consume-initializer-reentry
  (followups/check-consume-initializers run-followup))

(deftest sci-finalizer-requests-and-joins-its-owned-world
  (checked
   (doseq [implicit? [false true]]
     (let [w (s/vworld) target (core/fork! w)
           report (promise)
           p (s/interpreter {:bindings {'child target 'close-child core/close-world!
                                        'observed #(deliver report %)}})]
       (try
         (when implicit? (core/release-world! target) (is (true? (core/await-complete target 3000 false))))
         (is (= :protected
                (s/outcome (ev w p "(task (try :protected (finally (observed (await-finalization (close-child child))))))"))))
         (is (= [] (deref report 2000 ::timeout)))
         (finally (core/release-world! w)))))))

(deftest sci-report-cut-and-forked-close-operation
  (checked
   (let [owner (s/vworld) target (core/fork! owner) copy (core/fork! owner)
         gate (core/deferred target) seen (atom []) report (promise)
         entered {:early (promise) :late (promise)}
         p (s/interpreter {:bindings {'gate gate 'enter #(deliver (entered %) true)
                                      'fail (fn [tag] (throw (ex-info "release" {:site tag})))}})]
     (try
       (let [early (ev target p "(task (try (enter :early) (await gate) (finally (fail :early))))")
             late (ev target p "(task (try (enter :late) (await gate) (finally (fail :late))))")]
         (is (every? #(true? (deref % 3000 false)) (vals entered)))
         (with-redefs [engine/log-cleanup-failure! #(swap! seen conj %)]
           (core/cancel-task! early)
           (is (true? (core/await-joined early 3000 false))))
         (let [op (core/close-world! owner target)
               fork (s/interpreter {:bindings {'op op}})]
           (core/observe-close! op #(deliver report %))
           (is (= [:early] (mapv (comp :site ex-data :error) @seen)))
           (is (= [:late] (mapv (comp :site ex-data :error) (deref report 3000 []))))
           (is (= ::core/forked (:type (second (s/outcome (ev copy fork "(task (try nil (finally (await-finalization op))))"))))))
           (java.lang.ref.Reference/reachabilityFence late)))
       (finally (core/release-world! owner))))))
