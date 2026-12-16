(ns org.replikativ.spindel.tests.dom.batch-cljs-test
  "CB2 (phase-d addendum §3.8.9, 0.2 API cut §2.4): on CLJS a bare swap! on
   a world that is not inline goes through host-call!, which refuses before
   submission (:not-synchronous): the swap never applies, so a retry in a
   body or item is safe. In a `batch` the nested swap! runs in the item:
   once, no throw. CB10 on CLJS: after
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
               thrown (try (swap! s inc) nil (catch :default e (:reason (ex-data e))))]
           (is (= :not-synchronous thrown) "a bare swap! refuses before submission")
           (read-later s (fn [v]
                           (is (= 0 v) "it never applied")
                           (let [thrown (core/with-world w
                                          (try (batch (swap! s inc)) nil (catch :default e e)))]
                             (is (nil? thrown) "in a batch: no throw")
                             (read-later s (fn [v]
                                             (is (= 1 v) "once")
                                             (core/release-world! w)
                                             ;; cljs.test may start the next test inside this callback.
                                             (js/setTimeout done 0)))))))))

(deftest cb10-a-write-then-a-throw
  (async done*
         (let [done (fx/guard-done done*)
               w (core/world {:slice-ms 0})
               m (mock/make-mock)]
           (core/with-world w
             (let [a (core/signal 0)
                   ctl (render/render! :container (spin (el/div (str (iv/get-new (track a)))))
                                       (:discharge m))
                   _ (is (= 1 (render/revision ctl)) "the initial render committed before the write")
                   thrown (try (batch (reset! a 1) (throw (ex-info "after the write" {}))) nil
                               (catch :default e (ex-message e)))]
               (is (= "after the write" thrown) "inline, the throw reaches the caller")
               (render/on-revision ctl 2
                                   (fn [_]
                                     (is (= [[:div {} "1"]] (mock/dom (:discharge m) :container))
                                         "the first write stays and propagates")
                                     (js/setTimeout (fn [] (render/unmount! ctl) (core/release-world! w) (done)) 0))))))))
