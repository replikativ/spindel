(ns org.replikativ.spindel.tests.dom.budget-render-test
  "R-CLJS (sol T6, phase-d design §5.4): a render whose work exceeds the
   turn budget. With `{:budget 8}` a 100-item list does not finish within
   the operation that starts it: the rest is handed off, and the commit
   arrives in a later macrotask (on the JVM: once the test runs the handed
   off work). The revision waiter sees it, and nothing is stranded: the
   committed tree is complete and the world is idle afterwards."
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            #?(:cljs [org.replikativ.spindel.impl.host :as hs])
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(defn- items [n] (mapv (fn [i] {:id i :v (str "item " i)}) (range n)))

(defn- lis [m] (mock/children (:discharge m) (first (mock/children (:discharge m) :container))))

(deftest r-cljs-a-commit-past-the-budget-arrives-later
  (fx/async-world {:budget 8}
                  (fn [env done]
                    (let [m (mock/make-mock)
                          xs (core/signal (items 100))
                          root (spin (el/ul (ifor-each :id (track xs) (fn [x] (el/li (:v x))))))
                          ctl (render/render! :container root (:discharge m))]
                      (swap! (:cleanups env) conj #(render/unmount! ctl))
                      (is (= 0 (render/revision ctl)) "100 items do not fit 8 units: no commit yet")
                      (fx/on-revision env ctl 1
                                      (fn [x]
                                        (is (= :ok x))
                                        (fx/after-turns env
                                                        (fn []
                                                          (is (= 100 (count (lis m))) "the whole list is committed")
                                                          (core/write! xs (vec (reverse (items 100))))
                                                          (is (= 1 (render/revision ctl)) "the reversal does not fit either")
                                                          (fx/on-revision env ctl 2
                                                                          (fn [x]
                                                                            (is (= :ok x))
                                                                            (fx/after-turns env
                                                                                            (fn []
                                                                                              (is (= [:li {} "item 99"] (first (mock/dom (:discharge m) (first (mock/children (:discharge m) :container))))))
                                                                                              (is (= 100 (count (lis m))))
                                                                                              (is (= 2 (render/revision ctl)) "one commit for the write")
                                                                                              (is (empty? (:waiters @(:rev @(.-state ctl)))) "no waiter left")
                                                                                              (is (fx/idle! env) "nothing stranded: the world is idle")
                                                                                              (render/unmount! ctl)
                                                                                              #?(:clj ((:settle! env)))
                                                                                              (is (= :unmounted (render/phase ctl)))
                                                                                              (done)))))))))))))

#?(:cljs
   (deftest a-test-macrotask-can-precede-the-world-handoff
     (fx/async-world
      {:budget 1}
      (fn [{:keys [w] :as env} done]
        (let [ran (atom 0)]
          ;; Put the test callback and the first handoff on the same FIFO.
          ;; The callback is posted inside the item; H2 posts the handoff on exit.
          (with-redefs [hs/macrotask! (fn [run] (js/setTimeout run 0))]
            (engine/host! w (fn []
                              (dotimes [_ 3] (core/send-world! w #(swap! ran inc)))
                              (fx/after-turns env (fn []
                                                    (is (= 3 @ran))
                                                    (done)))))))))))
