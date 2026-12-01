(ns org.replikativ.spindel.tests.dom.batch-cljs-test
  "CB2 (phase-d addendum §3.8.9): on CLJS a bare swap! on a world that is
   not inline goes through host-call!, which enqueues the item and then
   throws because it did not run synchronously. The operation is already
   queued: it applies once, and a retry would apply it twice. In a `batch`
   the nested swap! runs in the item: once, no throw. CB10 on CLJS: after
   an inline throw the propagation comes in a later macrotask."
  (:require [cljs.test :refer-macros [deftest is async]]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.render :as render :refer [batch]]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(defn- read-later
  "Calls `(k v)` with the value of `s` once the items queued before this
   read have run: the read is an item of its own, behind them (FIFO)."
  [s k]
  (core/value-async s (fn [v _] (k v))))

(deftest cb2-swap-on-a-non-inline-world
  (async done*
         (let [done (fx/guard-done done*)
               w (core/world {:inline? false})
               s (core/signal w 0)
               thrown (try (swap! s inc) nil (catch :default e (ex-message e)))]
           (is (re-find #"synchronously" (str thrown)) "a bare swap! throws after enqueueing")
           (read-later s (fn [v]
                           (is (= 1 v) "it applied once")
                           (let [thrown (binding [core/*world* w]
                                          (try (batch (swap! s inc)) nil (catch :default e e)))]
                             (is (nil? thrown) "in a batch: no throw")
                             (read-later s (fn [v]
                                             (is (= 2 v) "once")
                                             (core/release-world! w)
                                             (done)))))))))

(deftest cb10-a-write-then-a-throw
  (async done*
         (let [done (fx/guard-done done*)
               w (core/world {:slice-ms nil})
               m (mock/make-mock)]
           (binding [core/*world* w]
             (let [a (core/signal 0)
                   {:keys [state] :as ctl} (render/render! :container (spin (el/div (str (iv/get-new (track a)))))
                                                           (:discharge m))
                   thrown (try (batch (reset! a 1) (throw (ex-info "after the write" {}))) nil
                               (catch :default e (ex-message e)))]
               (is (= "after the write" thrown) "inline, the throw reaches the caller")
               (render/on-revision state 2
                                   (fn [_]
                                     (is (= [[:div {} "1"]] (mock/dom (:discharge m) :container))
                                         "the first write stays and propagates")
                                     (js/setTimeout (fn [] ((:unmount! ctl)) (core/release-world! w) (done)) 0))))))))
