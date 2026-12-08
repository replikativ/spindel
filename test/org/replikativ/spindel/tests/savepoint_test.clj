(ns org.replikativ.spindel.tests.savepoint-test
  "§8.2 savepoints: publish, in-place resume, instantiate/activate, abandon."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.testing.modes :as modes]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task track await with-scope]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(use-fixtures :each modes/both-modes)

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- outcome [w h]
  (try [:ok (core/value (core/in-world w h) 1000 ::timeout)] (catch Exception e [:err (ex-data e)])))

(deftest no-handler-is-identity
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [t (task (inc (core/savepoint :site 41)))]
         (is (= 42 (core/value t 1000 ::timeout))))))))

(deftest handler-resumes-in-place
  (checked
   (let [w (vworld)]
     (core/install-handlers! w {:site (fn [p] (core/resume! p (* 10 (:payload p))))})
     (core/with-world w
       (let [t (task (inc (core/savepoint :site 4)))]
         (is (= 41 (core/value t 1000 ::timeout))))))))

(deftest instantiate-particles
  (checked
   (let [w (vworld)
         pubs (atom [])]
     (core/install-handlers! w {:choose (fn [p] (swap! pubs conj p))})
     (core/with-world w
       (let [x (core/signal 100)
             t (task (let [v (core/savepoint :choose nil)]
                       (+ v (iv/get-new (track x)))))]
         (is (= ::pending (core/value t 100 ::pending)) "parked at the savepoint")
         (let [p (first @pubs)
               worlds (mapv (fn [v] (doto (core/instantiate p) (core/activate! v))) [1 2 3])]
           (is (= [[:ok 101] [:ok 102] [:ok 103]] (mapv #(outcome % t) worlds)) "independent particles")
           (core/abandon! p)
           (is (= ::core/cancelled (:type (second (outcome w t)))) "the source run is abandoned")))))))

(deftest other-pending-savepoints-fail-in-an-instance
  (checked
   (let [w (vworld)
         pubs (atom {})]
     (core/install-handlers! w {:default (fn [p] (swap! pubs assoc (:payload p) p))})
     (core/with-world w
       (let [a (task (try (core/savepoint :s :a) (catch Exception e (if (= ::core/forked (:type (ex-data e))) :forked (throw e)))))
             b (task (core/savepoint :s :b))]
         (core/value (core/signal 0) 100 nil)
          ;; b's basis was taken while a was pending
         (let [i (doto (core/instantiate (get @pubs :b)) (core/activate! :went))]
           (is (= [:ok :went] (outcome i b)))
           (is (= [:ok :forked] (outcome i a)) "a has no publication in b's instance")))))))

(deftest resume-after-cancel-is-refused
  (checked
   (let [w (vworld)
         pubs (atom [])
         ran (atom false)]
     (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
     (core/with-world w
       (let [t (task (do (core/savepoint :s nil) (reset! ran true) :after))]
         (core/value (core/signal 0) 100 nil)
         (core/cancel-task! t)
         (core/resume! (first @pubs) 7)
         (core/value (core/signal 0) 100 nil)
         (is (= :abandoned (engine/publication-phase (first @pubs))) "the cancelled run ended its publication; the resume does nothing")
         (is (false? @ran) "a cancelled run does not continue from its savepoint")
         (is (= ::core/cancelled (:type (second (outcome w t))))))))))

(deftest cancelling-the-run-ends-its-publication
  ;; T14 cancels the parked run and its savepoint joins: the publication is
  ;; no longer pending (:abandoned) and holds its world only weakly; an
  ;; abandonment after it does nothing; the basis stays an anchor (S9)
  (let [w (core/world {:verify? true :slice-ms 0})
        published (promise)]
    (core/install-handlers! w {:s #(deliver published %)})
    (core/with-world w
      (let [t (task (core/savepoint :s nil))
            pub (deref published 1000 ::timeout)]
        (core/cancel-task! t)
        (is (= ::core/cancelled (:type (second (outcome w t)))))
        (is (nil? (core/abandon! pub)))
        (is (= :abandoned (engine/publication-phase pub)))
        (is (nil? (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Publication pub) 0)))
        (is (some? (engine/publication-basis pub)) "still an anchor")))
    (core/release-world! w)))

(deftest activate-after-cancel-leaves-the-instance-unborn
  (let [w (core/world {:verify? true :slice-ms 0})
        published (promise)]
    (core/install-handlers! w {:s #(deliver published %)})
    (core/with-world w
      (let [t (task (core/savepoint :s nil))
            pub (deref published 1000 ::timeout)
            instance (core/instantiate pub)
            child-task (core/in-world instance t)]
        (core/cancel-task! child-task)
        (let [pending (aget ^objects instance rw/W-PENDING-ACT)
              projection (when (modes/verify?) (verify/projection instance))]
          (is (some? pending))
          (core/activate! instance :too-late)
          (is (true? (aget ^objects instance rw/W-UNBORN)))
          (is (= pending (aget ^objects instance rw/W-PENDING-ACT)))
          (when (modes/verify?)
            (is (= projection (verify/projection instance)))
            (is (= [:resource-fire pending] (:item (peek (verify/log instance)))))
            (is (false? (:accepted (peek (verify/log instance)))))))
        (core/release-world! instance)))
    (core/release-world! w)))

(deftest consume-preflights-every-instance-before-claiming-the-publication
  (doseq [refusal [:foreign-owner :second-initializer]]
    (let [w (core/world {:verify? true :slice-ms 0})
          foreign (core/world {:slice-ms 0})
          published (promise)
          failure (ex-info "invalid initial state" {})]
      (core/install-handlers! w {:s #(deliver published %)})
      (core/with-world w
        (let [t (task (try (core/savepoint :s nil) (finally nil)))
              pub (deref published 1000 ::timeout)
              snapshot (fn []
                         (let [r (aget ^objects (engine/row-of t) rw/K-RUN)]
                           [(#'engine/peek-id w) (engine/publication-phase pub) (aget ^objects r rw/R-FINS)
                            (count (filter :accepted (verify/log w)))]))]
          (core/host-call! w
                           (fn []
                             (let [before (snapshot)
                                   error (try
                                           (case refusal
                                             :foreign-owner (core/consume! pub 1 {:owner foreign})
                                             :second-initializer
                                             (core/consume! pub 2 {:owner w :init-of (fn [i] (fn [s] (if (zero? i) s (throw failure))))}))
                                           nil
                                           (catch Exception e e))]
                               (case refusal
                                 :foreign-owner (is (= :lineage (:reason (ex-data error))))
                                 :second-initializer (is (identical? failure error)))
                               (is (= before (snapshot)) (name refusal)))))
          (core/resume! pub :retry)
          (is (= [:ok :retry] (outcome w t)))))
      (core/release-world! foreign)
      (core/release-world! w))))

(deftest computation-body-refuses-a-publication
  (testing "S1: with a handler, a savepoint in a computation body fails"
    (checked
     (let [w (vworld)
           pubs (atom [])]
       (core/install-handlers! w {:choose (fn [p] (swap! pubs conj p))})
       (core/with-world w
         (let [c (spin (core/savepoint :choose 1))
               [tag _] (outcome w (task (await c)))]
           (is (= :err tag))
           (is (empty? @pubs) "no publication reaches the handler")))
       (core/release-world! w))))
  (testing "S1: without a handler it is the identity, as in any body"
    (checked
     (let [w (vworld)]
       (core/with-world w
         (let [c (spin (inc (core/savepoint :choose 1)))]
           (is (= [:ok 2] (outcome w (task (await c)))))))
       (core/release-world! w)))))

(defn- wait-until-true [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

;; A run live after T21 (§3.1 root 4): a computation C awaits its basis
;; task T1; T1 spawns T3, which awaits C, and works inside an open explicit
;; scope. The scope's parent is T1's run scope, outside the root scope's
;; subtree (T1 is owned by C), so T21's cascade does not close it; as a root
;; it keeps T3's run, whose wait edge keeps C, whose basis keeps T1.
(defmacro ^:private scope-held!
  "Starts the shape above in `w` with `body` inside T1's explicit scope (a
   macro: the effects of `body` must be lexical in the task, Rule 2), once
   the host delivers the returned gate. Returns {:c :gate}; `log` gets
   :t3-awaiting when T3 parked on C."
  [w log & body]
  `(core/with-world ~w
     (let [self# (atom nil)
           gate# (core/deferred)
           c# (spin (let [t1# (task (let [_t3# (task (swap! ~log conj :t3-awaiting) (await @self#))]
                                      (with-scope (await gate#) ~@body)
                                      :t1))]
                      (await t1#)))]
       (reset! self# c#)
       (core/observe! c# (fn [_# _#]))
       (is (wait-until-true #(some #{:t3-awaiting} @~log)))
       {:c c# :gate gate#})))

(deftest no-savepoint-is-armed-in-a-released-world
  ;; The run in the open explicit scope (live by root 4 before T21) releases
  ;; its own world and then publishes. T21 closes every open explicit scope
  ;; and cancels every run, this one included: its savepoint unwinds with
  ;; the cancellation instead of arming, the handler never sees it, and the
  ;; world completes.
  (let [w (core/world {:verify? true})
        published (atom 0)
        log (atom [])]
    (core/install-handlers! w {:s (fn [_] (swap! published inc))})
    (let [{:keys [gate]} (scope-held! w log
                                      (core/release-world! w)
                                      (swap! log conj [:released (core/released? w)])
                                      (try (core/savepoint :s 1)
                                           (swap! log conj :armed)
                                           (finally (swap! log conj :unwound))))]
      (core/deliver! gate :go))
    (is (wait-until-true #(= 3 (count @log))) (str @log))
    (is (= [:t3-awaiting [:released true] :unwound] @log)
        "cancelled by T21: the savepoint unwinds, nothing after it runs")
    (when (modes/verify?)
      (let [items (map :item (verify/log w))
            after (rest (drop-while #(not= :release-world (first %)) items))]
        (is (some #(= :release-world (first %)) items))
        (is (not-any? #(= :arm (first %)) after) "nothing is armed after the release")))
    (is (true? (core/await-complete w 2000 ::timeout)))
    (is (zero? @published) "the handler never sees a publication")))

(defn- pending-pub
  "A publication in a run that will be live after T21 (`scope-held!`): the
   run parks at a savepoint. Returns the world, the publication and the
   log."
  []
  (let [w (core/world {:verify? true})
        pub (promise)
        log (atom [])]
    (core/install-handlers! w {:s (fn [p] (deliver pub p))})
    (let [{:keys [gate]} (scope-held! w log
                                      (try (swap! log conj [:resumed (core/savepoint :s 1)])
                                           (finally (swap! log conj :finally))))]
      (core/deliver! gate :go))
    (let [p (deref pub 2000 nil)]
      (is (some? p) "armed before the release")
      [w p log])))

(defn- pending-at-release
  "`pending-pub`, then the world is released: T21 cancels the parked run
   (it unwinds) and ends the publication."
  []
  (let [[w p log] (pending-pub)]
    (core/release-world! w)
    (is (wait-until-true #(some #{:finally} @log)) "the parked run is cancelled and unwinds")
    (is (not-any? #(and (vector? %) (= :resumed (first %))) @log))
    (is (= :abandoned (engine/publication-phase p)) "the publication is no longer pending")
    (is (true? (core/await-complete w 2000 ::timeout)) "no run outlives T21")
    [w p log]))

(deftest a-released-worlds-publication-is-ended-and-stays-an-anchor
  ;; Option C (2026-12-01): T21 cancels the run parked at a savepoint like
  ;; any other; the publication survives as a snapshot. Resume and abandon
  ;; do nothing and return nil (a handler racing the release does not
  ;; throw); its basis stays an anchor until S9.
  (testing "resume, abandon, dispose do nothing and do not throw"
    (let [[w p log] (pending-at-release)
          before @log]
      (is (nil? (core/resume! p 7)))
      (is (nil? (core/abandon! p)))
      (Thread/sleep 50)
      (is (= before @log) "nothing runs")
      (is (some? (engine/publication-basis p)) "an anchor until disposed")
      (is (nil? (core/dispose! p)))
      (is (nil? (engine/publication-basis p)))
      (is (true? (core/complete? w)))))
  (testing "instantiate (S3) on the surviving basis, with a live owner of the family"
    (let [owner (core/world {:verify? true})
          ;; the publication's world: a fork, so its release leaves the owner
          w (core/fork! owner)
          pub (promise)
          ran (atom [])]
      (core/install-handlers! w {:s (fn [p] (deliver pub p))})
      (let [t (core/with-world w (task (let [v (core/savepoint :s 1)] (swap! ran conj v) (* 2 v))))
            p (deref pub 2000 nil)]
        (core/release-world! w)
        (is (wait-until-true #(= :abandoned (engine/publication-phase p))))
        (let [i (doto (core/instantiate p {:owner owner}) (core/activate! 21))]
          (is (= [:ok 42] (outcome i t)) "the instance continues from the basis")
          (core/release-world! i))
        (core/release-world! owner))))
  (testing "consume (S8) is k instantiations of the surviving basis"
    (let [owner (core/world {:verify? true})
          ;; the publication's world: a fork, so its release leaves the owner
          w (core/fork! owner)
          pub (promise)]
      (core/install-handlers! w {:s (fn [p] (deliver pub p))})
      (let [t (core/with-world w (task (inc (core/savepoint :s 1))))
            p (deref pub 2000 nil)]
        (core/release-world! w)
        (is (wait-until-true #(= :abandoned (engine/publication-phase p))))
        (let [insts (core/consume! p 2 {:owner owner})]
          (is (= 2 (count insts)))
          (doseq [[i v] (map vector insts [10 20])]
            (core/activate! i v))
          (is (= [[:ok 11] [:ok 21]] (mapv #(outcome % t) insts)))
          (run! core/release-world! insts))
        (core/release-world! owner)))))

(defn- with-release-injected
  "`(f)` with the release of `w` (T21) committed at the first admission or
   ingress of `w` that `f` reaches: between an operation's start (and any
   check it makes there) and its admission or item."
  [w f]
  (let [admit @#'engine/admit-world!
        ingress @#'engine/ingress*
        armed (atom true)
        inject! (fn [x]
                  (when (and (identical? x w) (compare-and-set! armed true false))
                    (core/release-world! w)
                    (is (wait-until-true #(core/released? w)))))]
    (with-redefs-fn {#'engine/admit-world! (fn [x] (inject! x) (admit x))
                     #'engine/ingress* (fn [x g a?] (inject! x) (ingress x g a?))}
      #(do (f) (is (false? @armed) "the release was injected")))))

(deftest an-owners-operation-racing-the-release-does-nothing
  ;; T21 commits after the owner's resume or abandonment started and before
  ;; its item: the operation does not throw; T21 cancelled the run (it
  ;; unwinds, its value never seen) and the world completes
  (doseq [op [:abandon :resume]]
    (testing (name op)
      (let [[w p log] (pending-pub)]
        (with-release-injected w #(is (nil? (case op
                                              :abandon (core/abandon! p)
                                              :resume (core/resume! p 7)))))
        (is (wait-until-true #(some #{:finally} @log)) "the parked run unwinds")
        (is (not-any? #(and (vector? %) (= :resumed (first %))) @log))
        (is (true? (core/await-complete w 2000 ::timeout)))))))

(deftest an-unborn-instance-released-refuses-observe-with-released
  ;; T21 before E4's unborn refusal: an instance discarded by its release
  ;; refuses a host observe with ::released
  (let [w (core/world)
        pub (promise)]
    (core/install-handlers! w {:s (fn [p] (deliver pub p))})
    (let [t (core/with-world w (task (core/savepoint :s 1)))
          p (deref pub 2000 nil)
          inst (core/instantiate p)]
      (core/release-world! inst)
      (is (wait-until-true #(core/released? inst)))
      (is (= :released (try (core/observe! (core/in-world inst t) (fn [_ _])) :observed
                            (catch clojure.lang.ExceptionInfo e
                              (cond (= ::core/released (:type (ex-data e))) :released
                                    (= ::core/unborn (:type (ex-data e))) :unborn
                                    :else e)))))
      (core/release-world! w))))

;; ---------------------------------------------------------------------------
;; T21 winds the world down (2026-12-01, option C)

(deftest a-release-cancels-a-run-awaiting-a-host-deferred-outside-the-root-subtree
  ;; the shape of `scope-held!`: T1 (a computation's task) awaits, in an open
  ;; explicit scope outside the root scope's subtree, a deferred the host
  ;; can no longer deliver after the release; the scope (root 4) holds T3,
  ;; which awaits C, which holds T1. Before option C that run outlived T21
  ;; and the world never completed; now T21 closes the scope and cancels
  ;; every run
  (let [w (core/world {:verify? true})
        log (atom [])]
    (scope-held! w log (swap! log conj :never))
    (core/release-world! w)
    (is (true? (core/await-complete w 2000 ::timeout)))
    (is (not-any? #{:never} @log))))

(deftest a-release-collects-a-computation-and-its-task-awaiting-it
  ;; c is observed; its basis task t awaits c, and c awaits a deferred that
  ;; never comes: a retention cycle. T21 cancels both, and the world
  ;; completes
  (let [w (core/world {:verify? true})
        log (atom [])]
    (core/with-world w
      (let [never (core/deferred)
            self (atom nil)
            c (spin (let [_t (task (try (swap! log conj :t-waiting) (await @self)
                                        (finally (swap! log conj :t-finally))))]
                      (try (await never) (finally (swap! log conj :c-finally)))))]
        (reset! self c)
        (core/observe! c (fn [_ _]))
        (is (wait-until-true #(some #{:t-waiting} @log)))))
    (core/release-world! w)
    (is (true? (core/await-complete w 2000 ::timeout)))
    (is (every? (set @log) [:t-finally :c-finally]) "t and c were cancelled")))

(deftest a-finalizer-waiting-before-the-release-keeps-its-scope
  ;; S1: a run cancelled before T21 waits in its finalizer, inside its own
  ;; open explicit scope, for a cleanup operation (Z#56/Z#66). T21 leaves
  ;; that scope open: after the wait the finalizer still writes the source
  ;; the scope owns, and the world completes once it is done
  (let [w (core/world {:verify? true :slice-ms 0})
        child (core/fork! w)
        ack (atom nil)
        op (engine/cleanup-operation w child (fn [ok _] (reset! ack ok) nil))
        log (atom [])
        t (core/with-world w
            (task (with-scope
                    (let [s (core/signal 0)]
                      (try (swap! log conj :running) (await (core/deferred))
                           (finally
                             (core/await-finalization op)
                             (core/write! s 1)
                             (swap! log conj :wrote)))))))]
    (is (wait-until-true #(some #{:running} @log)))
    (core/cancel-task! t)
    (is (wait-until-true #(some? @ack)) "the finalizer waits")
    (core/release-world! w)
    (is (wait-until-true #(core/released? w)))
    (is (false? (core/complete? w)) "the finalizer is still waiting")
    (@ack nil)
    (is (wait-until-true #(some #{:wrote} @log)) (str @log))
    (is (true? (core/await-complete w 2000 ::timeout)))
    ;; the log is read once the world is complete (nothing appends to it)
    (when (modes/verify?)
      (is (not-any? #(and (= :write (first (:item %))) (false? (:accepted %))) (verify/log w))
          "the scope's source was still open: the write was not refused"))))

(deftest a-finalizer-at-the-release-runs-to-completion-and-its-children-are-cancelled
  ;; T21 cancels a run executing a finally clause like any other (T14): its
  ;; waiting finalizer runs to completion, and the task in its run scope is
  ;; cancelled with that scope's subtree (C1 R4)
  (let [w (core/world {:slice-ms 0})
        child (core/fork! w)
        ack (atom nil)
        op (engine/cleanup-operation w child (fn [ok _] (reset! ack ok) nil))
        log (atom [])]
    (core/with-world w
      (task (let [_c (task (try (await (core/deferred))
                                (finally (swap! log conj :child-cancelled))))]
              (try (swap! log conj :running)
                   (finally
                     (core/await-finalization op)
                     (swap! log conj :finalizer-done))))))
    (is (wait-until-true #(some? @ack)) "the finalizer waits")
    (is (= [:running] @log))
    (core/release-world! w)
    (is (wait-until-true #(some #{:child-cancelled} @log)) (str @log))
    (is (false? (core/complete? w)) "the finalizer is still waiting")
    (@ack nil)
    (is (true? (core/await-complete w 2000 ::timeout)))
    (is (= [:running :child-cancelled :finalizer-done] @log))))

(deftest a-forks-inherited-parked-run-is-cancelled-with-the-fork
  ;; Q4: a fork inherits a run parked at its parent's savepoint (dormant
  ;; there). Its release cancels that copy consistently (after first-entry!):
  ;; the fork completes, and the parent's publication stays pending
  (let [w (core/world {:verify? true})
        pub (promise)]
    (core/install-handlers! w {:s (fn [p] (deliver pub p))})
    (let [t (core/with-world w (task (inc (core/savepoint :s 1))))
          p (deref pub 2000 nil)
          f (core/fork! w)]
      (core/release-world! f)
      (is (true? (core/await-complete f 2000 ::timeout)))
      (is (= :pending (engine/publication-phase p)) "the parent's publication is untouched")
      (core/resume! p 41)
      (is (= [:ok 42] (outcome w t)))
      (core/release-world! w))))

(defn- collected?
  "Whether weak reference `r` clears, collecting until it does (at most 50
   rounds): a dropped publication's abandonment (S7 on collection) and its
   world's processing of it can take several collections under load."
  [^java.lang.ref.WeakReference r]
  (loop [n 0]
    (System/gc)
    (Thread/sleep 20)
    (cond (nil? (.get r)) true
          (>= n 50) false
          :else (recur (inc n)))))

(deftest a-dropped-publications-basis-is-freed-while-its-world-lives
  ;; P is host data and pins only its basis (§8.2): once the publication is
  ;; dropped its basis is garbage, although its world lives on. The
  ;; savepoint's controller (#405) holds the publication's cell only
  ;; weakly; the resource row outlives the publication (the basis's MVCC
  ;; token cell lists it), so a strong cell kept the basis alive
  (doseq [end [:resumed :dropped-pending :cancelled]]
    (testing (name end)
      (let [w (vworld)
            basis (atom nil)
            held (atom nil)]
        (core/install-handlers! w {:s (fn [p]
                                        (reset! basis (java.lang.ref.WeakReference. (engine/publication-basis p)))
                                        (if (= :resumed end) (core/resume! p 41) (reset! held p)))})
        (core/with-world w
          (let [t (task (inc (core/savepoint :s 0)))]
            (is (wait-until-true #(some? @basis)))
            (case end
              :resumed (is (= [:ok 42] (outcome w t)))
              :dropped-pending (do (is (= :pending (engine/publication-phase @held)))
                                   (reset! held nil)
                                   ;; S7 on collection: the run unwinds
                                   (is (collected? @basis))
                                   (is (= ::core/cancelled (:type (second (outcome w t))))))
              :cancelled (do
                           (core/cancel-task! t)
                           (is (wait-until-true #(= :abandoned (engine/publication-phase @held))))
                           ;; a boolean: the report must not hold the basis
                           (let [anchor? (some? (engine/publication-basis @held))]
                             (is anchor? "an anchor while the handle is held"))
                           (reset! held nil)))
            (is (collected? @basis) "the basis is freed")
            (is (not (core/released? w)) "its world lives on")))
        (core/release-world! w)))))

(defn- park-and-release!
  "A world whose run parks at a savepoint, released while its publication
   is held: returns [publication, weak reference to the world]. The host
   bound the world around the creation, dropped the task's handle and
   observes the task with a callback closing over the world: each was a
   path from the basis back to the world (the run's frame, the row's
   handle, the observe edge). Its own frame, so no stack slot of the caller
   keeps the world."
  []
  (let [w (vworld)
        published (promise)]
    (core/install-handlers! w {:s #(deliver published %)})
    (let [t (core/with-world w (task (inc (core/savepoint :s 1))))]
      (core/observe! t (fn [_ _] (some? w))))
    (let [p (deref published 2000 nil)]
      (core/release-world! w)
      (is (wait-until-true #(= :abandoned (engine/publication-phase p))))
      (is (true? (core/await-complete w 2000 ::timeout)))
      [p (java.lang.ref.WeakReference. w)])))

(deftest a-released-world-is-freed-while-its-publication-and-basis-are-held
  ;; T21 cancels the parked run and ends the publication: the controller
  ;; finds the held publication's cell and drops its strong world reference
  ;; (#405). The basis, an anchor the publication still holds, reaches the
  ;; world's rows but no row reaches the world: the world is collected
  (let [[p ww] (park-and-release!)
        cell ^objects (.-cell ^org.replikativ.spindel.impl.engine.Publication p)
        let-go? (nil? (aget cell 0))
        ended? (= :abandoned (engine/publication-phase p))]
    (is let-go? "the cancellation dropped the strong world reference")
    (is ended?)
    (is (collected? ww) "the released world is freed, its publication and basis held")
    (let [anchor? (some? (engine/publication-basis p))]
      (is anchor? "the publication keeps its basis"))
    (core/dispose! p)))

(defn- park-with-captured-handles!
  "A world whose bodies capture handles the host made (tasks awaiting a
   deferred and a mailbox, an observed computation, an aseq), cut by a
   savepoint while they are in flight, then released. Returns
   [publication, weak reference to the world]; the publication keeps the
   basis, which reaches the rows holding those captures."
  []
  (let [w (vworld)
        published (promise)]
    (core/install-handlers! w {:s #(deliver published %)})
    (core/with-world w
      (let [d (core/deferred) d2 (core/deferred) mb (core/mailbox)
            xs (core/aseq [n 0] (await d2) [n (inc n)])
            c (spin (await d))]
        (task (await d))
        (task (core/take! mb))
        (task (await xs))
        (core/observe! c (fn [_ _]))
        (task (core/savepoint :s 0))))
    (let [p (deref published 2000 nil)]
      (core/release-world! w)
      (is (true? (core/await-complete w 2000 ::timeout)))
      [p (java.lang.ref.WeakReference. w)])))

(deftest a-basis-holding-captured-handles-keeps-no-released-world
  ;; the basis reaches rows whose bodies, inputs and continuations hold the
  ;; world's handles; a handle reaches its world only through the world's
  ;; anchor, which T21 clears
  (let [[p ww] (park-with-captured-handles!)]
    (is (collected? ww) "the released world is freed, the basis held")
    (let [anchor? (some? (engine/publication-basis p))]
      (is anchor?))
    (core/dispose! p)))

(deftest a-released-worlds-handles-refuse-every-host-operation
  (let [w (vworld)
        [t s d mb] (core/with-world w [(task 42) (core/signal 1) (core/deferred) (core/mailbox)])]
    (is (= 42 (core/value t 2000 ::timeout)))
    (core/release-world! w)
    (is (true? (core/await-complete w 2000 ::timeout)))
    (is (nil? (engine/anchor-world t)) "the handle no longer reaches its world")
    (doseq [[op f] [[:deref #(deref t)] [:value #(core/value t 100 ::timeout)]
                    [:value-async #(core/value-async t (fn [_ _]))] [:read-signal #(deref s)]
                    [:write! #(core/write! s 2)] [:deliver! #(core/deliver! d 3)]
                    [:post! #(core/post! mb 1)] [:observe! #(core/observe! t (fn [_ _]))]
                    [:cancel-task! #(core/cancel-task! t)]]]
      (is (= ::core/released (:type (try (f) nil (catch Exception e (ex-data e))))) (name op)))))

(defn- answer
  "How a callback operation `f` (taking the callback) answers on the host:
   [:threw :released], or [:returned [thread what]] with the thread the
   callback ran on relative to the caller."
  [f]
  (let [p (promise) caller (Thread/currentThread)
        cb (fn [& args]
             (deliver p [(if (identical? caller (Thread/currentThread)) :same-thread :other-thread)
                         (let [[v err?] args]
                           (cond (nil? args) :called
                                 (and err? (= ::core/released (:type (ex-data v)))) :released-err
                                 :else [:value v]))]))]
    (try (f cb)
         [:returned (deref p 1500 :no-callback)]
         (catch clojure.lang.ExceptionInfo e
           [:threw (if (= ::core/released (:type (ex-data e))) :released (ex-data e))]))))

(defn- callback-ops [t]
  {:observe! (answer #(core/observe! t %))
   :value-async (answer #(core/value-async t %))
   :on-joined (answer #(core/on-joined t (fn [] (%))))})

(deftest a-released-worlds-callback-operations-answer-as-before-the-anchor
  ;; pins df238a2f's answers (#411 review round 2): from host code, observe!
  ;; and value-async throw ::released at once; on-joined calls back on the
  ;; caller's thread; whether the world completed (its anchor cleared) or
  ;; not, and for a released unborn instance
  (let [expected {:observe! [:threw :released]
                  :value-async [:threw :released]
                  :on-joined [:returned [:same-thread :called]]}]
    (testing "released, complete"
      (let [w (vworld) t (core/with-world w (task 42))]
        (is (= 42 (core/value t 2000 ::timeout)))
        (core/release-world! w)
        (is (true? (core/await-complete w 2000 ::timeout)))
        (is (= expected (callback-ops t)))))
    (testing "released, not complete (an op that never settles holds the cleanup)"
      (let [w (vworld)
            t (core/with-world w (task 42))]
        (core/with-world w (task (core/await-op (fn [_ _] nil))))
        (is (= 42 (core/value t 2000 ::timeout)))
        (Thread/sleep 50)
        (core/release-world! w)
        (is (= ::timeout (core/await-complete w 300 ::timeout)))
        (is (= expected (callback-ops t)))))
    (testing "an unborn instance, released"
      (let [w (vworld) pub (promise)]
        (core/install-handlers! w {:s #(deliver pub %)})
        (let [t (core/with-world w (task (core/savepoint :s 1)))
              inst (core/instantiate (deref pub 2000 nil))
              ti (core/in-world inst t)]
          (core/release-world! inst)
          (is (true? (core/await-complete inst 2000 ::timeout)))
          (is (= expected (callback-ops ti)))
          (core/release-world! w))))))

(defn- copy-outliving-its-origin-world!
  "Root `r`; `p` forked from it creates a signal and a computation that
   tracks it; `a`, forked from `p` but owned by `r` (so it outlives `p`),
   copies both rows: each copy holds the row it came from in `p` as its
   origin (S1). Then `p` is released. Returns [a, a's handles, a's copies,
   weak reference to p]. Its own frame, so no stack slot keeps `p`."
  [r]
  (let [p (core/fork! r)
        [s c] (core/with-world p
                (let [s (core/signal 1)
                      c (spin (* 10 (iv/get-new (track s))))]
                  (core/observe! c (fn [_ _]))
                  [s c]))
        a (core/fork! p {:owner r})
        as (core/in-world a s)
        ac (core/in-world a c)]
    (core/observe! ac (fn [_ _]))
    (core/write! as 2)
    (is (= 20 (core/value ac 2000 ::timeout)))
    (let [copies (core/host-call! a #(mapv engine/row-of [as ac]))]
      (is (every? #(not (identical? % (rw/origin %))) copies) "a holds its own copies")
      (core/release-world! p)
      (is (true? (core/await-complete p 2000 ::timeout)))
      [a [as ac] copies (java.lang.ref.WeakReference. p)])))

(deftest a-fork-copys-origin-keeps-no-released-world
  ;; S1 (option A): a fork's copy keeps the creator's row (its origin)
  ;; strongly; held, never read. The origin is a row, and no engine-placed
  ;; reference leads from a row to a world (#411): the released creator is
  ;; freed while the copy, its origin and the fork's handles live.
  (let [r (vworld)
        [a hs copies wp] (copy-outliving-its-origin-world! r)]
    (is (collected? wp) "the released origin world is freed")
    (is (every? #(some? (rw/origin %)) copies) "the origins are still held")
    (core/write! (first hs) 3)
    (is (= 30 (core/value (second hs) 2000 ::timeout)) "the fork keeps working")
    (core/release-world! a)
    (core/release-world! r)))
