(ns org.replikativ.spindel.tests.savepoint-layer-test
  "The savepoint session layer (org.replikativ.spindel.savepoint)."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.testing.modes :as modes]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.savepoint :as sp]
            [org.replikativ.spindel.trace :as trace]))

(use-fixtures :each modes/both-modes)

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defn- ends []
  (let [a (atom [])]
    [a {sp/result-site (fn [e] (swap! a conj [:result (:savepoint/payload e) (:savepoint/world e)]))
        sp/error-site (fn [e] (swap! a conj [:error (:savepoint/world e)]))
        sp/abandoned-site (fn [e] (swap! a conj [:abandoned (:savepoint/world e)]))}]))

(deftest no-handler-is-identity
  (let [w (core/world) [es hs] (ends) s (sp/open! w {:handlers hs})]
    (sp/start! s #(task (inc (sp/savepoint :site 41))))
    (is (wait-until #(seq @es)))
    (is (= [:result 42 w] (first @es)))
    ((sp/close-op s) identity identity)))

(deftest resume-in-place-with-an-address
  (let [w (core/world) seen (atom nil) [es hs] (ends)
        s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! seen p) (sp/resume! p (* 10 (:savepoint/payload p)))))})]
    (sp/start! s #(task (inc (sp/savepoint :choose 4))))
    (is (wait-until #(seq @es)))
    (is (= [:result 41 w] (first @es)))
    (let [[frame key] (:savepoint/address @seen)]
      (is (= [] frame))
      (is (integer? key)))
    (is (not (sp/pending? @seen)))
    ((sp/close-op s) identity identity)))

(deftest explicit-ids
  ;; the handler records the savepoint after resuming it: the test closes the
  ;; session once it sees it, and a resume after that throws on the
  ;; handler's executor thread, uncaught (it reached the next no-uncaught
  ;; test's handler)
  (let [w (core/world) seen (atom nil)
        s (sp/open! w {:handlers {:choose (fn [p] (sp/resume! p 1) (reset! seen p))}})]
    (sp/start! s #(task (sp/savepoint :choose nil {:id [:x 3]})))
    (is (wait-until #(some? @seen)))
    (is (= [:x 3] (:savepoint/address @seen)))
    ((sp/close-op s) identity identity)))

(deftest forks-are-independent-particles-with-their-own-seeds
  (let [w (core/world) pending (atom nil) [es hs] (ends)
        s (sp/open! w {:seed 7 :handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
    (sp/start! s #(task (+ 100 (sp/savepoint :choose nil))))
    (is (wait-until #(some? @pending)))
    (let [p @pending
          kids (mapv (fn [_] (sp/fork! p)) (range 3))]
      (is (sp/pending? p) "forking leaves the source pending")
      (is (every? sp/pending? kids))
      (is (= 3 (count (set (map #(sp/seed (:savepoint/world %)) kids)))) "derived seeds differ")
      (doseq [[k v] (map vector kids [1 2 3])] (sp/resume! k v))
      (is (wait-until #(= 3 (count @es))))
      (is (= #{101 102 103} (set (map second @es))))
      (is (every? #(not= w (nth % 2)) @es) "each ends in its own world")
      (sp/abandon! p)
      (is (wait-until #(= 4 (count @es))))
      (is (= :abandoned (first (last @es)))))
    ((sp/close-op s) identity identity)))

(deftest a-chain-of-forks-never-repeats-a-seed
  ;; each fork is forked again before it runs: a replay from the same site
  ;; of the last fork's world, as an MH chain does
  (let [w (core/world) pending (atom nil)
        s (sp/open! w {:seed 7 :handlers {:choose (fn [p] (reset! pending p))}})]
    (sp/start! s #(task (sp/savepoint :choose nil)))
    (is (wait-until #(some? @pending)))
    (let [chain (take 6 (iterate sp/fork! @pending))
          seeds (map #(sp/seed (:savepoint/world %)) chain)]
      (is (= 6 (count (set seeds))) (str (vec seeds))))
    ((sp/close-op s) identity identity)))

(deftest copy-consumes-the-source
  (let [w (core/world) pending (atom nil) [es hs] (ends)
        s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
    (sp/start! s #(task (* 2 (sp/savepoint :choose nil))))
    (is (wait-until #(some? @pending)))
    (let [p @pending
          [a b] (sp/copy! p 2)]
      (is (not (sp/pending? p)))
      (is (thrown? Exception (sp/resume! p 1)))
      (sp/resume! a 5) (sp/resume! b 6)
      (is (wait-until #(= 2 (count @es))))
      (is (= #{10 12} (set (map second @es)))))
    ((sp/close-op s) identity identity)))

(deftest an-unactivated-fork-is-abandoned-without-running
  (let [w (core/world) pending (atom nil) ran (atom 0)
        s (sp/open! w {:handlers {:choose (fn [p] (reset! pending p))}})]
    (sp/start! s #(task (try (sp/savepoint :choose nil) (finally (swap! ran inc)))))
    (is (wait-until #(some? @pending)))
    (let [k (sp/fork! @pending)]
      (sp/abandon! k)
      (is (not (sp/pending? k)))
      (Thread/sleep 50)
      (is (zero? @ran) "nothing ran in the discarded fork"))
    ((sp/close-op s) identity identity)))

(deftest abandoning-then-releasing-an-unactivated-fork
  ;; abandon gives the fork's world back; the caller's release of it, racing
  ;; or after, does nothing
  (dotimes [_ 50]
    (let [w (core/world) pending (atom nil)
          s (sp/open! w {:handlers {:choose (fn [p] (reset! pending p))}})]
      (sp/start! s #(task (sp/savepoint :choose nil)))
      (is (wait-until #(some? @pending)))
      (let [k (sp/fork! @pending)]
        (sp/abandon! k)
        (is (nil? (sp/release-world! s (:savepoint/world k)))))
      ((sp/close-op s) identity identity))))

(defmacro ^:private no-uncaught [& body]
  `(let [uncaught# (atom [])
         prev# (Thread/getDefaultUncaughtExceptionHandler)]
     (Thread/setDefaultUncaughtExceptionHandler
      (reify Thread$UncaughtExceptionHandler
        (uncaughtException [_# _# e#] (swap! uncaught# conj e#))))
     (try ~@body
          (Thread/sleep 50)
          (is (empty? @uncaught#) (str (first @uncaught#)))
          (finally (Thread/setDefaultUncaughtExceptionHandler prev#)))))

(deftest a-world-released-at-a-savepoint-ends-abandoned
  ;; T21: host waits receive ::released. The root's owner released it, the
  ;; session did not give it back: its end is delivered, abandoned
  (no-uncaught
   (let [w (core/world) pending (atom nil) [es hs] (ends)
         s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
     (sp/start! s #(task (sp/savepoint :choose nil)))
     (is (wait-until #(some? @pending)))
     (core/release-world! w)
     (is (wait-until #(seq @es)))
     (is (= [[:abandoned w]] @es))
     (let [closed (promise)]
       ((sp/close-op s) #(deliver closed [:ok %]) #(deliver closed [:err %]))
       (is (= [:ok nil] (deref closed 1000 ::timeout)) "closing over a released root")))))

(deftest a-savepoint-a-cancelled-parent-ended-is-a-no-op
  ;; not a release: the parked run's parent is cancelled (T14 reaches its
  ;; run scope), so its publication ends `:abandoned`. Resuming or abandoning
  ;; it does nothing (no ::not-pending); its basis stays an anchor
  (let [w (core/world) pending (atom nil) [es hs] (ends)
        s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})
        t (sp/start! s #(task (core/await (task (sp/savepoint :choose nil)))))]
    (is (wait-until #(some? @pending)))
    (core/cancel-task! t)
    (is (wait-until #(not (sp/pending? @pending))))
    (is (nil? (sp/resume! @pending 1)))
    (is (nil? (sp/abandon! @pending)))
    (is (sp/anchor? @pending))
    (is (wait-until #(seq @es)))
    (is (= [[:abandoned w]] @es))
    (sp/dispose! @pending)
    ((sp/close-op s) identity identity)))

(deftest copying-an-ended-savepoint-instantiates-its-basis
  ;; S8 on an ended publication (abandoned, S7, its world not released):
  ;; no continuation is left, so copy and consume instantiate its basis
  (let [w (core/world) pending (atom nil) [es hs] (ends)
        s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
    (sp/start! s #(task (* 2 (sp/savepoint :choose nil))))
    (is (wait-until #(some? @pending)))
    (let [p @pending]
      (sp/abandon! p)
      (is (wait-until #(not (sp/pending? p))))
      (is (not (core/released? w)))
      (let [[a b] (sp/copy! p 2)]
        (sp/resume! a 5)
        (sp/resume! b 6)
        (is (wait-until #(= #{10 12} (set (keep (fn [[k v]] (when (= :result k) v)) @es)))) (str @es)))
      (let [cs (core/consume! (::sp/pub p) 1)]
        (is (= 1 (count cs)))
        (is (every? #(core/world? %) cs))
        (doseq [c cs] (core/release-world! c)))
      (sp/dispose! p))
    ((sp/close-op s) identity identity)))

(deftest a-run-in-a-released-root-rejects
  ;; a trace run waiting at a savepoint settles when its root is released
  (let [w (core/world) s (sp/open! w)
        parked (promise) result (promise)]
    ((trace/run s #(task (sp/savepoint :choose nil) :done)
                (fn [sp' _] (deliver parked sp')
                  (fn [_ _]))) ; never decides
     #(deliver result [:ok %]) #(deliver result [:err %]))
    (is (some? (deref parked 1000 nil)))
    (core/release-world! w)
    (let [[k e] (deref result 1000 ::timeout)]
      (is (= :err k))
      (is (= ::core/released (:type (ex-data e)))))))

(deftest a-fork-released-by-its-owner-ends-abandoned
  ;; an activated instance is owned by the session's root: releasing the
  ;; root releases it, and its end is delivered too
  (no-uncaught
   (let [w (core/world) pending (atom nil) [es hs] (ends)
         s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
     (sp/start! s #(task (sp/savepoint :choose nil) (sp/savepoint :choose nil)))
     (is (wait-until #(some? @pending)))
     (let [first-pending @pending
           k (sp/fork! first-pending)
           kw (:savepoint/world k)]
       (sp/resume! k 1)
       (is (wait-until #(not (identical? first-pending @pending))) "the fork reached its next savepoint")
       (core/release-world! w)
       (is (wait-until #(= 2 (count @es))))
       (is (= #{[:abandoned w] [:abandoned kw]} (set @es)))
       ;; the root's pending savepoint stays reachable: collected, it would
       ;; abandon the root's run (S7), not the release this test is about
       (java.lang.ref.Reference/reachabilityFence first-pending)
       (java.lang.ref.Reference/reachabilityFence k)))))

(deftest a-world-the-session-gave-back-delivers-no-end
  ;; The release's end reaches the session's watch as an observe callback
  ;; under the fork's gate, and `dispatch-terminal!` runs off-world on the
  ;; host executor: no world event is ordered after it. The test waits for
  ;; that dispatch itself (the end decided: skipped), then checks no handler
  ;; got the fork's end
  (no-uncaught
   (let [w (core/world) pending (atom nil) [es hs] (ends)
         kw (promise) dispatched (promise)
         dispatch @#'sp/dispatch-terminal!]
     (with-redefs-fn {#'sp/dispatch-terminal!
                      (fn [s w' hs0 site payload]
                        (try (dispatch s w' hs0 site payload)
                             (finally (when (identical? w' (deref kw 0 nil)) (deliver dispatched site)))))}
       #(let [s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
          (sp/start! s (fn [] (task (sp/savepoint :choose nil) (sp/savepoint :choose nil))))
          (is (wait-until (fn [] (some? @pending))))
          (let [first-pending @pending
                k (sp/fork! first-pending)]
            (deliver kw (:savepoint/world k))
            (sp/resume! k 1)
            (is (wait-until (fn [] (not (identical? first-pending @pending)))))
            (sp/release-world! s @kw)
            (is (= sp/abandoned-site (deref dispatched 10000 ::timeout)) "the fork's end was decided")
            (is (empty? (filter (fn [[_ x]] (identical? x @kw)) @es)) (str @es))
            ;; the root's pending savepoint stays reachable: collected, it
            ;; would abandon the root's run (S7), an end of `w`, not of the fork
            (is (empty? @es) (str @es))
            (java.lang.ref.Reference/reachabilityFence first-pending)
            (java.lang.ref.Reference/reachabilityFence k))
          ((sp/close-op s) identity identity))))))

(deftest handled-counts-the-default-handler
  (let [w (core/world) s (sp/open! w)]
    (is (not (sp/handled? w :x)))
    (sp/install-handlers! w {:default (fn [_])})
    (is (sp/handled? w :x))
    ((sp/close-op s) identity identity)))

(deftest a-handler-forks-and-resumes-its-forks
  ;; from inside the publishing world's callback: no host call into the fork
  (let [w (core/world) [es hs] (ends)
        s (sp/open! w {:handlers (assoc hs :choose (fn [p]
                                                     (let [k (sp/fork! p)]
                                                       (sp/resume! k 7)
                                                       (sp/resume! p 1))))})]
    (sp/start! s #(task (sp/savepoint :choose nil)))
    (is (wait-until #(= 2 (count @es))))
    (is (= #{1 7} (set (map second @es))))
    ((sp/close-op s) identity identity)))

(deftest resuming-a-fork-while-its-world-is-busy
  ;; the activation may wait behind other items of the fork's world; the
  ;; end is watched once it is born
  (let [w (core/world) pending (atom nil) [es hs] (ends)
        s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
    (sp/start! s #(task (+ 1 (sp/savepoint :choose nil))))
    (is (wait-until #(some? @pending)))
    (let [errors (atom 0)]
      (dotimes [_ 200]
        (let [k (sp/fork! @pending)
              fw (:savepoint/world k)
              writer (future (dotimes [j 20] (core/assoc-in-world! fw [:x j] j)))]
          (try (sp/resume! k 1) (catch Exception _ (swap! errors inc)))
          @writer))
      (is (zero? @errors))
      (is (wait-until #(= 200 (count (filter (comp #{:result} first) @es))))))
    ((sp/close-op s) identity identity)))

(deftest disposing-fork-anchors-gives-their-worlds-back
  ;; anchors made by forking a savepoint are unborn instances: disposing
  ;; one discards it (S7), and the publication stays forkable
  (let [w (core/world) pending (atom nil) [es hs] (ends)
        s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
    (sp/start! s #(task (inc (sp/savepoint :choose nil))))
    (is (wait-until #(some? @pending)))
    (let [anchors (vec (repeatedly 5 #(sp/fork! @pending)))]
      (is (= 5 (count (:worlds @(.-lifecycle ^org.replikativ.spindel.savepoint.Session s)))))
      (run! sp/dispose! anchors)
      (is (empty? (:worlds @(.-lifecycle ^org.replikativ.spindel.savepoint.Session s))) "the session gives the anchors' worlds back")
      (is (every? (comp not sp/pending?) anchors))
      (let [k (sp/fork! @pending)]
        (sp/resume! k 41)
        (is (wait-until #(some (fn [[t v]] (= [t v] [:result 42])) @es)) "the publication still forks")))
    ((sp/close-op s) identity identity)))

(deftest the-session-gives-back-only-the-worlds-it-made
  ;; a branch that continued in the root ends first: releasing "its world"
  ;; must not release the root, whose root scope owns the other branches
  (let [w (core/world) pending (atom nil) [es hs] (ends)
        s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
    (sp/start! s #(task (inc (sp/savepoint :choose nil))))
    (is (wait-until #(some? @pending)))
    (let [k (sp/fork! @pending)]
      (sp/resume! @pending 1)
      (is (wait-until #(some (fn [[t v]] (= [t v] [:result 2])) @es)))
      (sp/release-world! s w)
      (sp/resume! k 10)
      (is (wait-until #(some (fn [[t v]] (= [t v] [:result 11])) @es)) "the fork still runs")
      (is (nil? (core/get-in-world w [:probe])) "the root is not released: it still answers"))
    ((sp/close-op s) identity identity)))

(deftest a-fork-given-back-by-its-handler-right-after-activation
  ;; once activated, a fork runs on to its next savepoint, whose handler may
  ;; give its world back before resume has watched its end: nothing is left
  ;; to watch, and neither resume nor a host thread fails
  (let [uncaught (atom [])
        prev (Thread/getDefaultUncaughtExceptionHandler)]
    (Thread/setDefaultUncaughtExceptionHandler
     (reify Thread$UncaughtExceptionHandler
       (uncaughtException [_ _ e] (swap! uncaught conj e))))
    (try
      (let [w (core/world) pending (atom nil) given-back (atom 0) s (promise)
            session (sp/open! w {:handlers {:a (fn [p] (reset! pending p))
                                            :b (fn [p] (sp/release-world! @s (:savepoint/world p))
                                                 (swap! given-back inc))}})]
        (deliver s session)
        (sp/start! session #(task (sp/savepoint :a nil) (sp/savepoint :b nil)))
        (is (wait-until #(some? @pending)))
        (let [errors (atom [])]
          (dotimes [_ 200]
            (try (sp/resume! (sp/fork! @pending) 1) (catch Exception e (swap! errors conj e))))
          (is (empty? @errors) (str (first @errors)))
          (is (wait-until #(= 200 @given-back))))
        (Thread/sleep 50)
        (is (empty? @uncaught) (str (first @uncaught)))
        ((sp/close-op session) identity identity))
      (finally (Thread/setDefaultUncaughtExceptionHandler prev)))))

(deftest an-end-refused-by-a-release-is-delivered-abandoned
  ;; the computation returned, then its world's owner released it before
  ;; the result handler read the world (here: the handler's own release
  ;; stands in for one landing on another thread): the handler is refused
  ;; with ::released, and the end reaches the abandoned site (T21)
  (no-uncaught
   (let [w (core/world) es (atom [])
         s (sp/open! w {:handlers {sp/result-site (fn [e]
                                                    (core/release-world! (:savepoint/world e))
                                                    (is (wait-until #(core/released? w)))
                                                    (swap! es conj [:result (core/get-in-world (:savepoint/world e) [:x])]))
                                   sp/abandoned-site (fn [e] (swap! es conj [:abandoned (= ::core/released (:type (ex-data (:savepoint/payload e))))]))}})]
     (sp/start! s #(task 42))
     (is (wait-until #(seq @es)))
     (is (= [[:abandoned true]] @es)))))

(deftest a-fork-released-while-unborn-ends-abandoned-when-resumed
  ;; the session's root is released after a fork was made and before it was
  ;; resumed: the unborn instance is discarded with its owner (F2, E4);
  ;; resuming it does not throw, and its end is delivered abandoned
  (no-uncaught
   (let [w (core/world) pending (atom nil) [es hs] (ends)
         s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
     (sp/start! s #(task (sp/savepoint :choose nil) (sp/savepoint :choose nil)))
     (is (wait-until #(some? @pending)))
     (let [k (sp/fork! @pending)
           kw (:savepoint/world k)]
       (core/release-world! w)
       (is (wait-until #(core/released? w)))
       (is (nil? (sp/resume! k 1)))
       (is (wait-until #(= 2 (count @es))))
       (is (= #{[:abandoned w] [:abandoned kw]} (set @es)))))))

(deftest a-fork-released-before-it-is-resumed-ends-abandoned
  ;; the fork's world is released directly, before resume: the activation
  ;; is refused, resume does not throw, and the fork's end is delivered
  ;; abandoned, as when the release races the resume
  (no-uncaught
   (let [w (core/world) pending (atom nil) [es hs] (ends)
         s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
     (sp/start! s #(task (sp/savepoint :choose nil) (sp/savepoint :choose nil)))
     (is (wait-until #(some? @pending)))
     (let [k (sp/fork! @pending)
           kw (:savepoint/world k)]
       (core/release-world! kw)
       (is (wait-until #(core/released? kw)))
       (is (nil? (sp/resume! k 1)))
       (is (wait-until #(seq @es)))
       (is (= [[:abandoned kw]] @es)))
     ((sp/close-op s) identity identity))))

(deftest a-wrapped-release-refusal-is-delivered-abandoned
  ;; the result handler wraps the ::released refusal it caught: it is
  ;; recognised as the cause
  (no-uncaught
   (let [w (core/world) es (atom [])
         s (sp/open! w {:handlers {sp/result-site (fn [e]
                                                    (core/release-world! (:savepoint/world e))
                                                    (wait-until #(core/released? w))
                                                    (try (core/get-in-world (:savepoint/world e) [:x])
                                                         (catch Exception x (throw (ex-info "handler failed" {} x)))))
                                   sp/abandoned-site (fn [e] (swap! es conj (= ::core/released (:type (ex-data (:savepoint/payload e))))))}})]
     (sp/start! s #(task 42))
     (is (wait-until #(seq @es)))
     (is (= [true] @es)))))

(deftest a-terminal-handler-throw-is-reported
  ;; a terminal handler's own failure is not a release: it is reported (on
  ;; stderr), not raised into the delivering host thread, and not taken for
  ;; an abandoned end
  (no-uncaught
   (let [w (core/world) es (atom [])
         err (java.io.StringWriter.)
         s (sp/open! w {:handlers {sp/result-site (fn [_] (throw (ex-info "handler bug" {})))
                                   sp/abandoned-site (fn [_] (swap! es conj :abandoned))}})]
     ;; the report runs on the host executor's thread: replace the root
     (with-redefs [*err* (java.io.PrintWriter. err true)]
       (sp/start! s #(task 42))
       (is (wait-until #(.contains (str err) "handler bug")) (str err)))
     (is (empty? @es))
     ((sp/close-op s) identity identity))))

(deftest an-end-refused-after-the-session-gave-the-world-back-is-silent
  ;; the session closes (it gives its worlds back) and the world is released
  ;; after its end was observed and before the result handler read it: the
  ;; refusal is dropped silently, as an end that finds its world given back
  ;; and released before its handler runs, neither reported nor delivered
  ;; abandoned
  (no-uncaught
   (let [w (core/world) es (atom []) read (atom false)
         err (java.io.StringWriter.)
         s (promise)]
     (deliver s (sp/open! w {:handlers {sp/result-site (fn [e]
                                                         ((sp/close-op @s) identity identity)
                                                         (core/release-world! w)
                                                         (wait-until #(core/released? w))
                                                         (reset! read true)
                                                         (core/get-in-world (:savepoint/world e) [:x]))
                                        sp/abandoned-site (fn [_] (swap! es conj :abandoned))}}))
     (with-redefs [*err* (java.io.PrintWriter. err true)]
       (sp/start! @s #(task 42))
       (is (wait-until #(deref read)))
       (Thread/sleep 100))
     (is (not (.contains (str err) "handler failed")) (str err))
     (is (empty? @es)))))

(deftest a-released-roots-savepoint-is-ended-and-copied-from-its-basis
  ;; option C: T21 cancels the run parked at the root's savepoint; the
  ;; savepoint is no longer pending, resuming or abandoning it does nothing
  ;; (no throw), and copying it makes instances of its surviving basis
  (no-uncaught
   (let [owner (core/world)
         w (core/fork! owner)
         pending (atom nil) [es hs] (ends)
         s (sp/open! w {:handlers (assoc hs :choose (fn [p] (reset! pending p)))})]
     (sp/start! s #(task (inc (sp/savepoint :choose 1))))
     (is (wait-until #(some? @pending)))
     (let [p @pending]
       (core/release-world! w)
       (is (wait-until #(not (sp/pending? p))) "no longer pending")
       (is (nil? (sp/resume! p 7)))
       (is (nil? (sp/abandon! p)))
       (is (sp/anchor? p) "its basis stays an anchor")
       (is (true? (core/await-complete w 2000 ::timeout))))
     ((sp/close-op s) identity identity)
     (core/release-world! owner))))

(defn- smc-churn!
  "SMC-shaped: `n` particles park at each of `k` savepoints of a run started
   in session `s`; each step copies the resampled ones (S8), abandons the
   others (S7) and gives every parked world back. Returns weak references
   to every publication's basis and to every world given back. Its own
   frame, so no stack slot of the caller keeps a savepoint."
  [s n k seed]
  (let [rnd (java.util.Random. seed)
        bases (atom [])
        given (atom [])
        weak-basis #(java.lang.ref.WeakReference. (engine/publication-basis (::sp/pub %)))
        take-n (fn [m] (vec (repeatedly m #(.poll ^java.util.concurrent.BlockingQueue (::parked s)
                                                  20 java.util.concurrent.TimeUnit/SECONDS))))]
    (sp/start! (::session s) #(task (loop [i 0 acc 0]
                                      (if (= i k) acc (recur (inc i) (+ acc (sp/savepoint :s i)))))))
    (let [[x0] (take-n 1)]
      (swap! bases conj (weak-basis x0))
      (doseq [c (sp/copy! x0 n)] (sp/resume! c 1)))
    (dotimes [_ (dec k)]
      (let [xs (take-n n)
            _ (is (every? some? xs))
            counts (frequencies (repeatedly n #(.nextInt rnd n)))
            copies (vec (mapcat (fn [[i m]] (sp/copy! (nth xs i) m)) counts))]
        (doseq [[i x] (map-indexed vector xs)]
          (when-not (contains? counts i) (sp/abandon! x))
          (swap! bases conj (weak-basis x))
          (swap! given conj (java.lang.ref.WeakReference. (:savepoint/world x)))
          (sp/release-world! (::session s) (:savepoint/world x)))
        (doseq [c copies] (sp/resume! c 1))))
    {:bases @bases :given @given}))

(defn- live-refs [refs]
  (vec (keep-indexed (fn [i ^java.lang.ref.WeakReference r] (when (.get r) i)) refs)))

(defn- settle-live
  "The indices of `refs` still live after collecting until none is, at most
   50 rounds: a given-back world's release and the abandonments are
   processed asynchronously."
  [refs]
  (loop [i 0]
    (System/gc)
    (Thread/sleep 20)
    (let [l (live-refs refs)] (if (or (empty? l) (>= i 50)) l (recur (inc i))))))

(deftest an-smc-churn-retains-no-basis-and-no-given-back-world
  ;; Every publication is spent and every parked world given back, so
  ;; neither a basis nor a given-back world nor its fork count survives
  ;; while the root lives
  ;; (#405's savepoint controller kept about 63% of the bases; the session's
  ;; fork indices, keyed by the world, kept every copied world)
  (let [n 60 k 6
        root (core/world)
        parked (java.util.concurrent.LinkedBlockingQueue.)
        done (java.util.concurrent.atomic.AtomicLong.)
        s (sp/open! root {:handlers {:s (fn [x] (.put parked x))
                                     sp/result-site (fn [_] (.incrementAndGet done))}})
        {:keys [bases given]} (smc-churn! {::session s ::parked parked} n k 405)]
    (is (wait-until #(= n (.get done))))
    (is (= (inc (* n (dec k))) (count bases)))
    (is (= (* n (dec k)) (count given)))
    (let [l (settle-live bases)] (is (empty? l) (str "retained bases: " l)))
    (let [l (settle-live given)] (is (empty? l) (str "retained given-back worlds: " l)))
    ;; the session's fork counts go with their worlds: only the root's stays
    (let [rid (core/world-id root)
          others #(count (remove (fn [[wid]] (= wid rid)) (keys @(.-fork-indices ^org.replikativ.spindel.savepoint.Session s))))
          left (loop [i 0]
                 (System/gc)
                 (Thread/sleep 20)
                 (let [c (others)] (if (or (zero? c) (>= i 50)) c (recur (inc i)))))]
      (is (zero? left) (str left " fork counts of collected worlds are kept"))
      (is (= 1 (count @(.-fork-indices ^org.replikativ.spindel.savepoint.Session s))) "the root's copy count stays"))
    (is (not (core/released? root)))
    ((sp/close-op s) identity identity)
    (core/release-world! root)))

(defn- fork-the-instance-then-drop-it!
  "Copies the root's savepoint `x` (explicit id) once, forks that copy
   before it runs, gives the fork back and resumes the copy. Returns the
   fork's seed and the copy's address and seq; keeps no savepoint."
  [s x]
  (let [[c] (sp/copy! x 1)
        f (sp/fork! c)
        seed (sp/seed (:savepoint/world f))]
    (sp/abandon! f)
    (sp/release-world! s (:savepoint/world f))
    (sp/resume! c 1)
    [seed (:savepoint/address c) (:savepoint/seq c)]))

(deftest a-worlds-fork-count-outlives-the-publications-that-shared-it
  ;; With an explicit id, a copy's own publication at that id gets the seq
  ;; of the savepoint it was copied from: both count their forks under one
  ;; key, but hold different publications. The count lives with the world,
  ;; so once the first publication is collected, forking the second one
  ;; still does not repeat the first one's fork seed
  (let [root (core/world)
        parked (java.util.concurrent.LinkedBlockingQueue.)
        take! #(.poll parked 5 java.util.concurrent.TimeUnit/SECONDS)
        s (sp/open! root {:seed 7 :handlers {:s (fn [x] (.put parked x))}})]
    (sp/start! s #(task (do (sp/savepoint :s 0 {:id :a}) (sp/savepoint :s 0 {:id :a}))))
    (let [[seed0 address seq] (fork-the-instance-then-drop-it! s (take!))
          y (take!)]
      (is (= [address seq] [(:savepoint/address y) (:savepoint/seq y)]) "one key")
      (dotimes [_ 10] (System/gc) (Thread/sleep 20))
      (let [f (sp/fork! y)]
        (is (not= seed0 (sp/seed (:savepoint/world f))) "no seed repeats")
        (sp/abandon! f))
      (sp/abandon! y))
    ((sp/close-op s) identity identity)))

(defn- give-back-at-the-second-savepoint!
  "A copy of the root's first savepoint runs to its second and third
   savepoints (its end watch registered before those bases were cut); the
   third's basis is kept, the copy is resumed and given back. Returns
   [basis, weak reference to the copy's world]."
  [s parked]
  (let [take! #(.poll ^java.util.concurrent.BlockingQueue parked 20 java.util.concurrent.TimeUnit/SECONDS)
        [c] (sp/copy! (take!) 1)]
    (sp/resume! c 1)
    (let [x1 (take!)
          _ (sp/resume! x1 1)
          x2 (take!)
          w (:savepoint/world x2)
          basis (engine/publication-basis (::sp/pub x2))]
      (sp/resume! x2 1)
      (sp/release-world! s w)
      [basis (java.lang.ref.WeakReference. w)])))

(deftest a-given-back-world-is-freed-while-a-basis-of-it-is-held
  ;; A basis reaches its world's rows (copied lists, basis pointers): no row
  ;; may reach the world. The session's end watch (an observe edge whose
  ;; callback closes over the world and the session) is kept outside the
  ;; edge row, so the held basis does not keep the given-back world
  (let [root (core/world)
        parked (java.util.concurrent.LinkedBlockingQueue.)
        s (sp/open! root {:handlers {:s (fn [x] (.put parked x))}})]
    (sp/start! s #(task (loop [i 0 acc 0] (if (= i 3) acc (recur (inc i) (+ acc (sp/savepoint :s i)))))))
    (let [[basis ww] (give-back-at-the-second-savepoint! s parked)]
      (is (empty? (settle-live [ww])) "the given-back world is freed")
      (is (some? basis)))
    ((sp/close-op s) identity identity)
    (core/release-world! root)))

(deftest close-waits-for-children-already-releasing
  (doseq [release-first? [false true]]
    (let [root (core/world)
          parked (promise)
          registration (promise)
          cancelled (promise)
          s (sp/open! root {:handlers {:park #(deliver parked %)}})
          waiters (repeatedly 2 promise)]
      (try
        (sp/start! s #(task (sp/savepoint :park nil)
                            (core/external (fn [complete!]
                                             (deliver registration complete!)
                                             (fn [] (deliver cancelled true))))))
        (let [p (deref parked 5000 nil)
              child (sp/fork! p)
              w (:savepoint/world child)]
          (sp/resume! child nil)
          (is (fn? (deref registration 5000 nil)))
          (when release-first? (sp/release-world! s w))
          (doseq [waiter waiters]
            ((sp/close-op s) #(deliver waiter [:ok %]) #(deliver waiter [:error %])))
          (is (true? (deref cancelled 5000 nil)))
          (is (every? (complement realized?) waiters))
          (is (false? (core/complete? w)))
          (doseq [op [#(sp/fork! p) #(sp/copy! p 1)]]
            (is (= ::sp/session-closing
                   (try (op)
                        (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))))
          (is (sp/pending? p) "refusing a copy leaves the root publication pending")
          (@registration nil)
          (doseq [waiter waiters] (is (= [:ok nil] (deref waiter 5000 nil))))
          (is (core/complete? w))
          (is (false? (core/released? root)))
          (let [new-session (sp/open! root)
                again (promise)]
            ((sp/close-op s) #(deliver again [:ok %]) #(deliver again [:error %]))
            (is (= [:ok nil] (deref again 5000 nil)))
            (is (identical? new-session (sp/session root)))
            (is (= ::sp/session-closing
                   (try (sp/start! s #(task :late))
                        (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))))
        (finally
          (when (realized? registration) (@registration nil))
          (core/release-world! root))))))

(deftest close-includes-worlds-being-made
  (doseq [[engine-op savepoint-op extract-worlds]
          [[#'engine/instantiate sp/fork! (fn [w] [w])]
           [#'engine/consume! #(sp/copy! % 2) identity]]]
    (let [root (core/world)
          parked (promise)
          created (promise)
          register (promise)
          closed (promise)
          s (sp/open! root {:handlers {:park #(deliver parked %)}})
          original @engine-op]
      (try
        (sp/start! s #(task (sp/savepoint :park nil)))
        (with-redefs-fn
          {engine-op (fn [& args]
                       (let [result (apply original args)]
                         (deliver created (extract-worlds result))
                         (deref register 5000 nil)
                         result))}
          (fn []
            (let [operation (future (savepoint-op (deref parked 5000 nil)))
                  ws (deref created 5000 nil)]
              (is (seq ws))
              ((sp/close-op s) #(deliver closed [:ok %]) #(deliver closed [:error %]))
              (is (not (realized? closed)))
              (deliver register true)
              (is (some? (deref operation 5000 nil)))
              (is (= [:ok nil] (deref closed 5000 nil)))
              (is (every? core/complete? ws)))))
        (finally
          (deliver register true)
          (core/release-world! root))))))

(deftest close-detaches-from-a-busy-root
  (doseq [release-root? [false true]]
    (let [root (core/world)
          s (sp/open! root)
          entering (promise)
          leave (promise)
          closed (promise)]
      (try
        (core/seal! root)
        (future (engine/host! root #(do (deliver entering true) (deref leave 5000 nil))))
        (is (true? (deref entering 5000 nil)))
        (when release-root? (core/release-world! root))
        (is (= :submitted
               (deref (future ((sp/close-op s) #(deliver closed [:ok %]) #(deliver closed [:error %]))
                              :submitted)
                      1000 nil)))
        (is (not (realized? closed)))
        (deliver leave true)
        (is (= [:ok nil] (deref closed 5000 nil)))
        (if release-root?
          (is (core/released? root))
          (do (is (core/sealed? root))
              (is (nil? (sp/session root)))))
        (finally
          (deliver leave true)
          (core/release-world! root))))))

(deftest failed-close-submission-can-be-retried
  (doseq [engine-op [#'engine/on-complete #'engine/release-world!]]
    (let [root (core/world)
          parked (promise)
          first-close (promise)
          second-close (promise)
          failure (ex-info "submission refused" {})
          s (sp/open! root {:handlers {:park #(deliver parked %)}})]
      (try
        (sp/start! s #(task (sp/savepoint :park nil)))
        (let [w (:savepoint/world (sp/fork! (deref parked 5000 nil)))]
          (with-redefs-fn
            {engine-op (fn [& _] (throw failure))}
            #((sp/close-op s) (fn [v] (deliver first-close [:ok v]))
                              (fn [e] (deliver first-close [:error e]))))
          (is (= [:error failure] (deref first-close 5000 nil)))
          (is (false? (core/complete? w)))
          ((sp/close-op s) #(deliver second-close [:ok %]) #(deliver second-close [:error %]))
          (is (= [:ok nil] (deref second-close 5000 nil)))
          (is (core/complete? w)))
        (finally (core/release-world! root)))))
  (testing "a world given back from an item, the host executor refusing the release"
    ;; off-world runs the release once on a fresh thread: close-op does
    ;; not wait for a child already marked as releasing
    (let [root (core/world)
          parked (promise)
          closed (promise)
          s (sp/open! root {:handlers {:park #(deliver parked %)}})
          refusing (reify java.util.concurrent.Executor
                     (execute [_ _] (throw (java.util.concurrent.RejectedExecutionException. "shut down"))))]
      (try
        (sp/start! s #(task (sp/savepoint :park nil)))
        (let [w (:savepoint/world (sp/fork! (deref parked 5000 nil)))]
          (with-redefs [hs/executor (constantly refusing)]
            (engine/host! root #(sp/release-world! s w)))
          ((sp/close-op s) #(deliver closed [:ok %]) #(deliver closed [:error %]))
          (is (= [:ok nil] (deref closed 30000 ::timeout)))
          (is (core/complete? w)))
        (finally (core/release-world! root))))))

(deftest a-fork-of-a-settled-world-outlives-its-source
  (let [root (core/world)
        parked (promise)
        ended (promise)
        closed (promise)
        s (sp/open! root {:handlers {:park #(deliver parked %)
                                     sp/result-site #(deliver ended %)}})]
    (try
      (let [t (sp/start! s #(task (sp/savepoint :park nil) :done))
            instance (sp/fork! (deref parked 5000 nil))
            source (:savepoint/world instance)]
        (sp/resume! instance nil)
        (is (= :done (:savepoint/payload (deref ended 5000 nil))))
        (is (true? (core/await-joined (core/in-world source t) 5000 nil)))
        (core/assoc-in-world! source [:model-state] 42)
        (let [child (sp/fork-world! s source)]
          (is (= 2 (sp/live-world-count s)))
          (sp/release-world! s source)
          (is (true? (core/await-complete source 5000 nil)))
          (is (= 1 (sp/live-world-count s)))
          (is (= 42 (core/get-in-world child [:model-state])))
          ((sp/close-op s) #(deliver closed [:ok %]) #(deliver closed [:error %]))
          (is (= [:ok nil] (deref closed 5000 nil)))
          (is (core/complete? child))
          (is (zero? (sp/live-world-count s)))
          (is (= ::sp/session-closing
                 (try (sp/fork-world! s root)
                      (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))))
      (finally (core/release-world! root)))))
