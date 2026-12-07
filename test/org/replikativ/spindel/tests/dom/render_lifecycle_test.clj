(ns org.replikativ.spindel.tests.dom.render-lifecycle-test
  "The mount lifecycle (phase-d design §3.5, §3.6 M1-M10,
   §5.1-§5.3; addendum §3.8.4, §3.8.8): render! observes the root, its
   observe callback stores the delivery and posts one flush item to the
   world, and the flush commits the newest delivery the mount holds. A
   stop or unmount asked for while the mount runs user code is held in
   the request slot until that code returns. The ledger holds the
   successful setups whose cleanup has not yet been claimed. A failed
   commit runs no new setup and cleans up the ledger. Tests synchronize on
   the committed render revision."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.incremental :as ic]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin track await]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(defn- ref-fn
  "A ref recording `[tag attached?]`; it returns no cleanup, so its
   cleanup is `(f nil)`."
  [log tag]
  (fn [el] (swap! log conj [tag (some? el)])))

(defn- once-each?
  "Whether every tag in `log` saw exactly one element call and one nil call."
  [log]
  (every? (fn [[_ calls]] (= #{[true 1] [false 1]} (set (frequencies (map second calls)))))
          (group-by first log)))

(defn- dom [env] (mock/dom (:discharge (:mock env)) :container))

(defn- clears
  "How many times the mock's container was cleared (initial mounts and
   teardowns)."
  [env]
  (count (filter #(= :clear-container (:op %)) @(:log (:mock env)))))

;; ---------------------------------------------------------------------------
;; Static root, updates, revision

(deftest static-root-render-and-unmount
  (fx/each-world
   (fn [env]
     (let [root (spin (el/div {:id "r"} (el/p "hello")))
           {:keys [state] :as ctl} (fx/render! env root)]
       (is (= :mounted (render/phase state)))
       (is (= 1 (render/revision state)))
       (is (= [[:div {:id "r"} [:p {} "hello"]]] (dom env)))
       (is (identical? (fx/read! env root) (render/committed state))
           "the committed vdom is the root's value")
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))
       (is (= ::render/unmounted (render/await-revision state 5 100)) "a later waiter is released")
       (testing "unmount is idempotent"
         (fx/unmount! env ctl)
         (is (= :unmounted (render/phase state)))
         (is (= 2 (clears env))))
       (is (empty? (fx/violations)))))))

(deftest updates-commit-through-the-store
  (fx/each-world
   (fn [env]
     (let [s (core/signal 1)
           root (spin (let [x (iv/get-new (track s))]
                        (el/div {:class (str "c" x)} (str x))))
           {:keys [state] :as ctl} (fx/render! env root)]
       (is (= [[:div {:class "c1"} "1"]] (dom env)))
       (fx/write! env s 2)
       (is (= [[:div {:class "c2"} "2"]] (dom env)))
       (is (= 2 (render/revision state)))
       (is (identical? (fx/read! env root) (render/committed state)))
       (fx/unmount! env ctl)
       (fx/write! env s 3)
       (is (= 2 (render/revision state)) "no commit after teardown")
       (is (empty? (fx/leftovers env state)))))))

(deftest the-revision-waiter
  (fx/with-world
    {}
    (fn [env]
      (let [s (core/signal 1)
            root (spin (el/div (str (iv/get-new (track s)))))
            {:keys [state] :as ctl} (fx/render! env root)]
        (is (= :ok (render/await-revision state 1 10)) "reached: returns at once")
        (is (= ::render/timeout (render/await-revision state 2 10)))
        (let [f (future (render/await-revision state 2 5000))]
          (Thread/sleep 20)
          (fx/write! env s 2)
          (is (= :ok (deref f 5000 :hung)) "a commit wakes the waiter"))
        (let [f (future (render/await-revision state 10 5000))]
          (Thread/sleep 20)
          (fx/unmount! env ctl)
          (is (= ::render/unmounted (deref f 5000 :hung)) "teardown releases it"))
        (testing "on-revision calls back"
          (let [seen (atom nil)]
            (render/on-revision state 1 #(reset! seen %))
            (is (= ::render/unmounted @seen))))))))

;; ---------------------------------------------------------------------------
;; M1: a delivery queued before :stop!/:unmount! does not commit afterwards.
;; Another observer of the root makes the request in the same callback batch
;; as the mount's delivery: registered before the mount, its callback runs
;; first and the mount's delivery is still queued; registered after, the
;; mount has already posted its flush.

(deftest m1-a-queued-delivery-does-not-commit-after-a-request
  (doseq [request [:unmount! :stop!]
          order [:callback-queued :flush-posted]]
    (testing (str request " " order)
      (fx/with-world
        {:inline? false :budget 8}
        (fn [env]
          (let [s (core/signal 1)
                root (spin (el/div (str (iv/get-new (track s)))))
                ctl (volatile! nil)
                other (fn [v _]
                        (when (= "2" (get-in v [:children 0 :content]))
                          ((get @ctl request))))
                _ (when (= order :callback-queued) (core/observe! root other))
                {:keys [state] :as c} (fx/render! env root)]
            (vreset! ctl c)
            (when (= order :flush-posted) (core/observe! root other))
            (fx/settle! env)
            (fx/write! env s 2)
            (is (= 1 (render/revision state)) "the queued delivery did not commit")
            (is (= (if (= request :unmount!) :unmounted :stopped) (render/phase state)))
            (if (= request :unmount!)
              (is (empty? (fx/leftovers env state)))
              (is (= [[:div {} "1"]] (dom env)) "a stopped mount keeps its DOM"))
            (fx/write! env s 3)
            (is (= 1 (render/revision state)) "and nothing later commits")))))))

;; ---------------------------------------------------------------------------
;; M2: :unmount! from a mount ref during the first commit

(deftest m2-unmount-from-a-ref-during-the-first-commit
  (fx/each-world
   (fn [env]
     (let [d (core/deferred)
           log (atom [])
           ctl (volatile! nil)
           unmount! #((:unmount! @ctl))
           root (spin (let [x (await d)]
                        (el/div {:ref (ref-fn log :outer)}
                                (el/span {:ref (fn [el]
                                                 (swap! log conj [:inner (some? el)])
                                                 ;; twice during the commit, and once from its
                                                 ;; nil call during the teardown
                                                 (unmount!) (unmount!))}
                                         (str x)))))
           {:keys [state] :as c} (fx/render! env root)]
       (vreset! ctl c)
       (is (= :pending (render/phase state)))
       (core/deliver! d "x")
       (fx/settle! env)
       (is (= :unmounted (render/phase state)) "the commit completed, then the teardown")
       (is (= [[:inner true] [:inner false]] @log)
           "the outer ref, after the request, never ran; the inner one is claimed once")
       (is (= 1 (render/revision state)) "the commit counted")
       (is (= 2 (clears env)) "one mount, one teardown")
       (is (empty? (fx/leftovers env state)))))))

(deftest m2-a-ref-writes-a-signal-of-its-world
  (fx/each-world
   (fn [env]
     (let [d (core/deferred)
           s (core/signal 1)
           wrote (atom nil)
           root (spin (let [_ (await d) x (iv/get-new (track s))]
                        (el/div {:ref (fn [el] (when el (reset! wrote (core/write! s 5))))} (str x))))
           {:keys [state] :as ctl} (fx/render! env root)]
       (core/deliver! d true)
       (fx/settle! env)
       (is (true? @wrote) "the write ran at once: it observed its commit")
       (is (= 2 (render/revision state)) "the next delivery committed after the first commit")
       (is (= [[:div {} "5"]] (dom env)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

;; ---------------------------------------------------------------------------
;; M3: :unmount! from another thread during a slow commit waits for it

(deftest m3-unmount-from-another-thread-waits-for-a-slow-commit
  (fx/with-world
    {}
    (fn [env]
      (let [s (core/signal 1)
            in-commit (promise)
            release (promise)
            root (spin (let [x (iv/get-new (track s))]
                         (el/div (if (= x 2)
                                   (el/span {:ref (fn [el] (when el (deliver in-commit true) (deref release 5000 nil) nil))} "slow")
                                   (el/i "fast")))))
            {:keys [state] :as ctl} (fx/render! env root)
            writer (future (core/write! s 2))]
        (is (true? (deref in-commit 5000 false)) "the slow commit runs")
        (let [unmounter (future ((:unmount! ctl)) :done)
              ingress (aget ^objects (:w env) rw/W-INGRESS)
              deadline (+ (System/currentTimeMillis) 5000)]
          ;; the acknowledgement: the unmount's item is queued behind the commit
          (while (and (hs/mpsc-empty? ingress) (< (System/currentTimeMillis) deadline))
            (Thread/sleep 1))
          (is (not (hs/mpsc-empty? ingress)) "the unmount's item is queued")
          (is (not (realized? unmounter)) "the unmount waits for the commit")
          (deliver release true)
          (is (= :done (deref unmounter 5000 :hung))))
        (deref writer 5000 nil)
        (fx/settle! env)
        (is (= 2 (render/revision state)) "the slow commit completed; none after the teardown")
        (is (empty? (fx/leftovers env state)))))))

;; ---------------------------------------------------------------------------
;; M4: the control object kept after unmount holds no tree

(defn- m4-mount
  "Renders a root whose body creates a child computation (kept in `kept`)
   and records a weak reference to its run in `run`; releases the root
   handle. Returns the control map."
  [env kept run]
  (let [root (spin (reset! run (java.lang.ref.WeakReference. (#'engine/processing-run*)))
                   (let [child (spin (el/span "child"))]
                     (reset! kept child)
                     (el/div (await child))))
        c (fx/render! env root)]
    (core/release! root)
    c))

(defn- gc! [env]
  (verify/gc-settle! (:w env))
  (fx/settle! env)
  (verify/gc-settle! (:w env)))

(deftest m4-the-control-object-holds-no-tree-after-unmount
  ;; every weak read outside `is`, whose try block keeps its values in frame slots
  (fx/with-world
    {:verify? false}
    (fn [env]
      (let [kept (atom nil)
            run (atom nil)
            {:keys [state] :as ctl} (m4-mount env kept run)
            weak (java.lang.ref.WeakReference. (render/committed state))
            mounted? (some? (.get weak))]
        (is mounted?)
        (fx/unmount! env ctl)
        (is (nil? (render/committed state)))
        (gc! env)
        (let [run-gone? (nil? (.get ^java.lang.ref.WeakReference @run))]
          (is run-gone? "a retained child computation does not keep its creator's run (D8)"))
        (reset! kept nil)
        (gc! env)
        (let [tree-gone? (nil? (.get weak))]
          (is tree-gone? "with the child dropped too, the vnode tree is collectable"))
        (is (= :unmounted (render/phase (:state ctl))))))))

(deftest m4-a-retained-child-releases-its-ancestors-result
  (fx/with-world
    {:verify? false}
    (fn [env]
      (let [kept (atom nil)
            run (atom nil)
            {:keys [state] :as ctl} (m4-mount env kept run)
            weak (java.lang.ref.WeakReference. (render/committed state))]
        (fx/unmount! env ctl)
        (gc! env)
        (let [child-kept? (some? @kept)
              ancestor-result-gone? (nil? (.get weak))]
          (is child-kept?)
          (is ancestor-result-gone? "the ancestor's result is collectable while the child is kept"))))))

;; ---------------------------------------------------------------------------
;; M5: two mounts of one world share nothing

(deftest m5-two-mounts-of-one-world
  (fx/each-world
   (fn [env]
     (let [s (core/signal 1)
           log (atom [])
           r1 (spin (el/div {:id "a" :ref (ref-fn log :a)} (str (iv/get-new (track s)))))
           r2 (spin (el/div {:id "b" :ref (ref-fn log :b)} (str (iv/get-new (track s)))))
           m2 (mock/make-mock)
           c1 (fx/render! env r1)
           c2 (render/render! :container r2 (:discharge m2))]
       (fx/settle! env)
       (fx/unmount! env c1)
       (fx/write! env s 2)
       (is (empty? (fx/leftovers env (:state c1))))
       (is (= [[:div {:id "b"} "2"]] (mock/dom (:discharge m2) :container)) "the other mount still commits")
       (is (= 2 (render/revision (:state c2))))
       (is (= 1 (count (render/ledger (:state c2)))))
       (is (= 1 (count @(:elements m2))))
       (is (= [[:a true] [:b true] [:a false]] @log))
       (fx/unmount! env c2)
       (is (once-each? @log))))))

;; ---------------------------------------------------------------------------
;; M6, M7: a failed commit

(defn- failing-root
  "A div with an optional `p` (ref :x) in slot 0 and, in slot 1, an `i`, or
   for x = 2 a `span` whose creation the mock fails when told to."
  [s log]
  (spin (let [x (iv/get-new (track s))]
          (el/div {:ref (ref-fn log :root)}
                  (when (>= x 2) (el/p {:ref (ref-fn log :x)} "x"))
                  (if (= x 2) (el/span "bad") (el/i (str x)))))))

(defn- fail-span! [env on?]
  (mock/fail-when! (:discharge (:mock env))
                   (when on? (fn [op] (and (= :create-element (:op op)) (= :span (:tag op)))))))

(deftest m6-m7-a-failed-commit-cleans-up-and-the-next-delivery-remounts
  (fx/each-world
   (fn [env]
     (let [s (core/signal 1)
           log (atom [])
           {:keys [state] :as ctl} (fx/render! env (failing-root s log))]
       (fail-span! env true)
       (fx/write! env s 2)
       (is (= :failed (render/phase state)))
       (is (= [[:root true] [:root false]] @log)
           "M7: the ref of the subtree the failed commit attached never ran; the mounted ones are claimed")
       (is (empty? (render/ledger state)) "M6: the ledger is empty")
       (is (empty? @(:elements (:mock env))) "no stale registry entry")
       (is (empty? (mock/children (:discharge (:mock env)) :container)))
       (is (= 1 (render/revision state)) "a failed commit does not count")
       (is (some? (render/error state)))
       (fail-span! env false)
       (fx/write! env s 3)
       (is (= :mounted (render/phase state)) "the next delivery remounts")
       (is (= [[:div {} [:p {} "x"] [:i {} "3"]]] (dom env)))
       (is (nil? (render/error state)))
       (is (= [[:root true] [:root false] [:x true] [:root true]] @log))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

;; ---------------------------------------------------------------------------
;; M8: :stop! from a mount ref during a commit

(deftest m8-stop-from-a-ref-during-a-commit
  (fx/each-world
   (fn [env]
     (let [d (core/deferred)
           s (core/signal 1)
           log (atom [])
           ctl (volatile! nil)
           root (spin (let [_ (await d) x (iv/get-new (track s))]
                        (el/div {:ref (ref-fn log :outer)}
                                (el/span {:ref (fn [el]
                                                 (swap! log conj [:inner (some? el)])
                                                 (when el ((:stop! @ctl))))}
                                         (str x)))))
           {:keys [state] :as c} (fx/render! env root)]
       (vreset! ctl c)
       (core/deliver! d true)
       (fx/settle! env)
       (is (= :stopped (render/phase state)))
       (is (= [[:inner true] [:outer true]] @log) "a stop lets the commit run everything")
       (fx/write! env s 2)
       (is (= 1 (render/revision state)) "no later commit")
       (is (= [[:div {} [:span {} "1"]]] (dom env)) "the DOM stays")
       (fx/unmount! env c)
       (is (empty? (fx/leftovers env state)))
       (is (once-each? @log))))))

;; ---------------------------------------------------------------------------
;; M9: a request from a removal cleanup, then the walk fails

(deftest m9-a-request-during-a-commit-that-then-fails
  (doseq [request [:unmount! :stop!]]
    (testing request
      (fx/each-world
       (fn [env]
         (let [s (core/signal 1)
               ctl (volatile! nil)
               root (spin (let [x (iv/get-new (track s))]
                            (el/div (when (= x 1)
                                      (el/p {:ref (fn [_] #((get @ctl request)))} "p"))
                                    (if (= x 2) (el/span "bad") (el/i "ok")))))
               {:keys [state] :as c} (fx/render! env root)]
           (vreset! ctl c)
           (fail-span! env true)
           (fx/write! env s 2)
           (is (= (if (= request :unmount!) :unmounted :stopped) (render/phase state))
               "never :failed")
           (when (= request :stop!) (fx/unmount! env c))
           (is (empty? (fx/leftovers env state)))))))))

;; ---------------------------------------------------------------------------
;; M10: the observe error ::released

(deftest m10-a-released-world-stops-the-mount
  (fx/each-world
   (fn [env]
     (let [log (atom [])
           root (spin (el/div {:ref (ref-fn log :r)} "r"))
           {:keys [state] :as ctl} (fx/render! env root)]
       (core/release-world! (:w env))
       (fx/settle! env)
       (is (= :stopped (render/phase state)))
       (is (= [[:div {} "r"]] (dom env)) "the DOM stays")
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)) "a later :unmount! tears down")
       (is (once-each? @log))))))

;; ---------------------------------------------------------------------------
;; C2a: the mount coalesces its deliveries (addendum §3.8.8)

(defn- vnode [i] (el/div {:id (str "v" i)} (str i)))

(deftest cb3b-deliveries-stored-before-the-flush-commit-once
  (fx/each-world
   (fn [env]
     (let [v (core/signal (vnode 0))
           {:keys [state] :as ctl} (fx/render! env v)]
       (engine/host! (:w env) #(do (reset! v (vnode 1)) (reset! v (vnode 2))))
       (fx/settle! env)
       (is (= 2 (render/revision state)) "two deliveries, one commit")
       (is (= [[:div {:id "v2"} "2"]] (dom env)) "of the newest")
       (fx/unmount! env ctl)))))

(deftest cb3c-a-write-queued-behind-the-flush-commits-in-a-second-flush
  (fx/each-world
   (fn [env]
     (let [s (core/signal 1)
           w (:w env)
           root (spin (el/div (str (iv/get-new (track s)))))
           {:keys [state] :as ctl} (fx/render! env root)
           _ (core/observe! root (fn [vn _]
                                   (when (= "2" (get-in vn [:children 0 :content]))
                                     (core/send-world! w #(core/write! s 3)))))]
       (fx/settle! env)
       (fx/write! env s 2)
       (is (= 3 (render/revision state)) "the flush committed the older delivery, a second one the newest")
       (is (= [[:div {} "3"]] (dom env)))
       (fx/unmount! env ctl)))))

(deftest cb3d-a-burst-coalesces-before-the-mount-flush
  (fx/with-world
    {:inline? false :budget 8}
    (fn [env]
      (let [commits (atom [])
            ;; each committed tree records itself: its hook fn is new every time
            node (fn [i] (el/div {:id (str "v" i) :on-commit (fn [_] (swap! commits conj i) nil)} (str i)))
            v (core/signal (node 0))
            {:keys [state] :as ctl} (fx/render! env v)]
        (engine/host! (:w env) #(dotimes [i 10] (reset! v (node (inc i)))))
        (fx/settle! env)
        (is (= [0 10] @commits) "the mount receives the newest pending tree")
        (is (= [[:div {:id "v10"} "10"]] (dom env)) "the final committed tree is the newest delivery")
        (is (= 2 (render/revision state)))
        (fx/unmount! env ctl)
        (engine/host! (:w env) #(dotimes [i 10] (reset! v (node (+ 20 i)))))
        (fx/settle! env)
        (is (= [0 10] @commits) "no commit after :unmount!")
        (is (empty? (fx/leftovers env state)))))))

(deftest cb4-observers-deliver-the-latest-value-and-accumulated-deltas
  (fx/each-world
   (fn [env]
     (let [s (core/signal [])
           seen (atom [])
           deltas (atom [])
           root (spin (el/ul (str (iv/get-new (track s)))))
           dc (spin (:deltas (track s)))
           {:keys [state] :as ctl} (fx/render! env root)]
       (core/observe! s (fn [x _] (swap! seen conj x)))
       (core/observe! dc (fn [x _] (when x (swap! deltas conj x))))
       (fx/settle! env)
       (engine/host! (:w env) #(do (ic/swap-recording-deltas! s conj :a) (ic/swap-recording-deltas! s conj :b)))
       (fx/settle! env)
       (is (= [[] [:a :b]] @seen) "a plain observer sees the latest pending value")
       (is (= [[{:delta :add :path [0] :value :a} {:delta :add :path [1] :value :b}]] @deltas)
           "a delta-valued observer sees both deltas")
       (is (= [:a :b] (fx/read! env s)) "value-async is unchanged")
       (is (= 2 (render/revision state)) "the mount commits once")
       (fx/unmount! env ctl)))))

(deftest cb6-delivery-kinds
  (fx/each-world
   (fn [env]
     ;; the mount's observe callback fed synthetic deliveries, two per host item
     (let [v (core/signal (vnode 0))
           w (:w env)]
       (let [{:keys [state] :as ctl} (fx/render! env v)
             deliver! (fn [x err?] (#'render/deliver! state x err?))
             boom (ex-info "boom" {})]
         (testing "error then success in one batch: a commit, no overlay"
           (engine/host! w #(do (deliver! boom true) (deliver! (vnode 1) false)))
           (fx/settle! env)
           (is (= 2 (render/revision state)))
           (is (nil? (render/error state))))
         (testing "success then error: the overlay, the last frame kept"
           (engine/host! w #(do (deliver! (vnode 2) false) (deliver! boom true)))
           (fx/settle! env)
           (is (= 2 (render/revision state)))
           (is (= boom (render/error state)))
           (is (= [[:div {:id "v1"} "1"]] (dom env)))
           (is (= :mounted (render/phase state))))
         (testing "::released with a flush posted: stopped, the flush does nothing"
           (engine/host! w #(do (deliver! (vnode 3) false) (deliver! (engine/released-ex) true)))
           (fx/settle! env)
           (is (= :stopped (render/phase state)))
           (is (= 2 (render/revision state))))
         (fx/unmount! env ctl)
         (is (empty? (fx/leftovers env state))))))))

(deftest cb6-an-initial-delivery-and-writes-before-the-flush
  (fx/with-world
    {:inline? false :budget 8}
    (fn [env]
      (let [v (core/signal (vnode 0))
            {:keys [state] :as ctl} (render/render! :container v (:discharge (:mock env)))]
        (core/write! v (vnode 1))
        (core/write! v (vnode 2))
        (fx/settle! env)
        (is (= 1 (render/revision state)) "one commit")
        (is (= [[:div {:id "v2"} "2"]] (dom env)) "the first commit shows the newest")
        (fx/unmount! env ctl)))))

(deftest settle-includes-the-handoff-of-an-in-flight-turn
  (let [read-result (promise)
        empty-poll (promise)
        handed-off (promise)
        wait-for (fn [p] (or (deref p fx/wait-ms nil)
                             (throw (ex-info "handoff test timed out" {}))))
        q (proxy [java.util.concurrent.LinkedBlockingQueue] []
            (poll []
              (or (proxy-super poll)
                  (do (deliver empty-poll true) (wait-for handed-off) nil))))
        ex (reify java.util.concurrent.Executor (execute [_ r] (.add q r)))]
    (with-redefs [fx/manual-executor (fn [] [ex q])]
      (fx/with-world {:budget 2}
        (fn [{:keys [w mock] :as env}]
          (let [v (el/div "fresh")
                root (core/signal v)
                ctl (promise)
                ;; A competing inline caller owns the turn, as a verify-mode
                ;; handle drop can. Both callbacks fit; the flush is the next item.
                worker (future
                         (try
                           (engine/host! w
                                         #(do (deliver ctl (render/render! :container root (:discharge mock)))
                                              (core/value-async root
                                                                (fn [x _]
                                                                  (deliver read-result x)
                                                                  (wait-for empty-poll)))))
                           true
                           (finally (deliver handed-off (.size q)))))]
            (try
              (is (= v (wait-for read-result)))
              (fx/settle! env)
              (is (pos? (wait-for handed-off)) "the competing turn queued its drainer")
              (is (= 1 (render/revision (:state (wait-for ctl)))))
              (finally
                (deliver empty-poll true)
                (wait-for handed-off)
                (wait-for worker)
                (fx/unmount! env (wait-for ctl))))))))))
