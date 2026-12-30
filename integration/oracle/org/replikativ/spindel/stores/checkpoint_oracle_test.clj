(ns org.replikativ.spindel.stores.checkpoint-oracle-test
  "Observe the real target map and replay the decision through Ansatz."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as sp :refer [task]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.stores :as stores]
            [org.replikativ.spindel.stores.store :as store]
            [org.replikativ.spindel.stores.yggdrasil :as y]
            [yggdrasil.convergent.lwwr :as reg]
            [yggdrasil.installation :as model]))

(defn- entry [w]
  (engine/get-in-world w [::stores/stores :map "kb"]))

(defn- write-on! [w x]
  (let [put (fn [a] (when x (swap! a reg/set-register x)) :done)]
    (is (= :done (sp/value (sp/with-world w (task (stores/write "kb" put))) 10000 ::timeout)))))

(defn- gated [s entered resume mode]
  (reify store/Store
    (-identity [_] (store/-identity s))
    (-head [_] (store/-head s))
    (-view [_ id f] (store/-view s id f))
    (-attempt! [_ r id f] (store/-attempt! s r id f))
    (-branches [_] (store/-branches s))
    (-remove! [_ roots] (store/-remove! s roots))
    store/Retainable
    (-retain! [_ root id]
      (deliver entered root)
      (when-not (deref resume 15000 false) (throw (ex-info "Schedule timed out" {})))
      (when (= mode :before-reservation) (throw (ex-info "Refused" {})))
      (let [result (store/-retain! s root id)]
        (when (= mode :lost-reply) (throw (ex-info "Lost reply" {})))
        result))))

(defn- close! [w]
  (is (= :deleted (:status (stores/await-closed (stores/close! w) 10000)))))

(defn- replay! [mode]
  (let [root (sp/world)
        entered (promise)
        resume (promise)
        s (y/world-store (reg/lwwr "oracle" {:init :base}) {:ephemeral true})]
    (stores/register! root "kb" (gated s entered resume mode))
    (let [source (stores/fork! root)
          target (stores/fork! root)]
      (try
        (write-on! source :approved)
        (let [expected (entry root)
              result (entry source)
              review (stores/changes source)
              decision (stores/land-in-fork! target review)
              name (deref entered 10000 nil)]
          (is (string? name))
          (is (= expected (entry target)) "no early installation")
          (case mode
            :same-content (write-on! target nil)
            :advance (write-on! target :other)
            :source-advances (write-on! source :later)
            nil)
          (let [current (entry target)
                old-value (stores/view-in target "kb" reg/value)]
            (stores/close! source)
            (deliver resume true)
            (let [outcome (deref decision 10000 nil)
                  _ (close! source)
                  complete (not (#{:before-reservation :lost-reply} mode))
                  ;; The source has closed. Inspect the destination's actual
                  ;; root and payload separately, including on a lost reply.
                  held (contains? (set (store/-branches s)) name)
                  present (and held (= :approved (store/-view s (:version result) reg/value)))
                  installed (model/install-held (:id expected) (:id current) (:id result)
                                                complete held present)
                  accepted? (= installed (:id result))]
              (is (= (not= :before-reservation mode) held))
              (is (= held present))
              (is (= (cond (not complete) :failed accepted? :landed :else :conflict)
                     (:status outcome)))
              (is (= installed (:id (entry target))))
              (is (= (if accepted? result current) (entry target)))
              (is (= (if accepted? :approved old-value) (stores/view-in target "kb" reg/value)))
              (is (= expected (entry root))))))
        (finally
          (deliver resume true)
          (doseq [w [source target root]] (close! w))))
      (is (empty? (store/-branches s))))))

(deftest replay-fork-installation
  (doseq [mode [:clean :advance :same-content :source-advances :before-reservation :lost-reply]]
    (testing (name mode) (replay! mode))))
