(ns org.replikativ.spindel.tests.dom.mount-test
  "The opaque mount (0.2 API cut §2.3, §3): `render!` observes the root's
   alias in the render world, the mount holds that alias until its
   observation is withdrawn, and `on-revision` registrations end once or
   are withdrawn."
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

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

(defn- refused-registration
  "A render from p's run into fork c, its registration queued behind
   `(refuse! c)`: the refusal stops the mount and drops the alias."
  [refuse!]
  (fx/async-world
   {}
   (fn [env done]
     (let [p (:w env)
           root (spin (el/div "x"))
           c (core/fork! p)
           m (fx/read! env (core/task
                            (core/send-world! c #(refuse! c))
                            (render/render! :container root (:discharge (mock/make-mock)) {:world c})))
           check (fn []
                   (is (= [:stopped nil] [(render/phase m) (:root @(.-state m))])
                       "stopped, and the alias is dropped")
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

(deftest a-registration-behind-a-seal-stops-the-mount (refused-registration core/seal!))
(deftest a-registration-behind-a-release-stops-the-mount (refused-registration core/release-world!))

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
