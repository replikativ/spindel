(ns org.replikativ.spindel.tests.router-cljc-test
  "PR 10(b) on both platforms: a router's close obligation at its source's
   end, its source's or `topic-fn`'s failure and its owner's close; late
   subscriptions; `pub`'s source kinds; the run-bound router of a
   computation; the reply as a read capability; seal at the call; and on
   CLJS a `sub` on a pending router (§4.2 item 2). JVM-only rows (verify
   supply, threads, the collector) are in `router-test`."
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing async]])
            [org.replikativ.spindel.core :as sp :refer [task await spin]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.pubsub :as ps]
            [org.replikativ.spindel.seq :as as]
            [org.replikativ.spindel.diagnostics :as diag])
  #?(:cljs (:require-macros [org.replikativ.spindel.core :refer [task spin with-scope]])))

(defn- now
  "The settled outcome of `h`: its value, or [:err type reason message].
   CLJS inline worlds without a time slice settle synchronously."
  [h]
  (let [err (fn [e] [:err (:type (ex-data e)) (:reason (ex-data e)) (ex-message e)])]
    #?(:clj (try (sp/value h 5000 ::timeout) (catch Exception e (err e)))
       :cljs (let [a (atom ::pending)]
               (sp/value-async h (fn [v err?] (reset! a (if err? (if (some? v) (err v) [:err nil nil nil]) v))))
               @a))))

(defn- refusal [f]
  (try (f) :returned
       (catch #?(:clj Throwable :cljs :default) e [(:type (ex-data e)) (:reason (ex-data e))])))

(defn- in-world [f]
  (let [w (sp/world {:slice-ms 0})]
    (try (sp/with-world w (f w)) (finally (sp/release-world! w)))))

(defn- drain [pos] (now (as/into [] pos)))
(defn- r-state [w p]
  (some-> (get (rw/g w rw/W-ROUTERS) (second (#'engine/router-cell p))) (rw/g rw/RT-STATE)))

(deftest the-source-end-settles-the-router
  (in-world
   (fn [w]
     (let [bus (sp/stream)
           p (ps/pub (sp/position bus) :t)
           a (now (ps/sub p :a))]
       (sp/append! bus {:t :a :x 1})
       (sp/append! bus {:t :b})
       (sp/close! bus)
       (is (= [{:t :a :x 1}] (drain a)))
       (is (= :ended (r-state w p)) "the worker returned :ended")
       (is (= [] (drain (now (ps/sub p :late)))) "a late sub: an alias of T at its end")
       (is (nil? (rw/g (rw/g w rw/W-ROOT) rw/S-OBLIG)) "the obligation is gone")
       (is (not (contains? (:rows-by-kind (diag/census w)) :task)) "no worker left")))))

(deftest a-source-error-fails-the-tails
  (in-world
   (fn [w]
     (let [bus (sp/stream)
           p (ps/pub (sp/position bus) :t)
           a (now (ps/sub p :a))]
       (sp/append! bus {:t :a})
       (sp/close! bus (ex-info "boom" {}))
       (is (= "boom" (peek (drain a))))
       (is (= :failed (r-state w p)))
       (is (= "boom" (peek (drain (now (ps/sub p :late))))) "a late sub fails with it")))))

(deftest a-topic-fn-throw-fails-the-router
  (testing "on the first element"
    (in-world
     (fn [w]
       (let [bus (sp/stream)
             p (ps/pub (sp/position bus) (fn [_] (throw (ex-info "tf" {}))))
             a (now (ps/sub p :a))]
         (sp/append! bus 1)
         (is (= "tf" (peek (drain a))))
         (is (= :failed (r-state w p)))))))
  (testing "part-way through a routing: what it routed is kept"
    (in-world
     (fn [_]
       (let [bus (sp/stream)
             p (ps/pub (sp/position bus)
                       (fn [x] (if (= x 2) (lazy-seq (cons :a (lazy-seq (throw (ex-info "late" {}))))) [:a :b]))
                       {:multi? true})
             a (now (ps/sub p :a))
             b (now (ps/sub p :b))]
         (sp/append! bus 1)
         (sp/append! bus 2)
         (is (= [1 2] (now (as/into [] (as/take 2 a)))) ":a received 2 before the throw")
         (is (= "late" (peek (drain a))) "then the failure")
         (is (= "late" (peek (drain b))) ":b did not receive 2")
         (is (= [1] (now (as/into [] (as/take 1 b))))))))))

#?(:cljs
   (deftest a-nil-throw-is-a-failure
     ;; the tagged internal close: a CLJS nil throw is not the end
     (in-world
      (fn [w]
        (let [bus (sp/stream)
              p (ps/pub (sp/position bus) (fn [_] (throw nil)))
              a (now (ps/sub p :a))]
          (sp/append! bus 1)
          (is (= :failed (r-state w p)))
          (is (= :err (first (drain a))) "a failure, not the end"))))))

(deftest a-closing-scope-settles-its-pending-reply
  ;; T16: the scope closes with a body sub still queued on the control
  ;; stream: the reply gets an alias of T failing ::cancelled
  (in-world
   (fn [_]
     (let [bus (sp/stream)
           box (atom nil)
           t (task (try (sp/with-scope
                          (let [p (ps/pub (sp/position bus) :t)]
                            (reset! box (ps/sub p :a))
                            (throw (ex-info "leave" {}))))
                        (catch #?(:clj Exception :cljs :default) _ :left)))]
       (is (= :left (now t)))
       (is (= [:err ::sp/cancelled ::sp/cancelled "cancelled"] (now (now @box))))))))

(deftest pub-takes-nil-or-a-position
  (in-world
   (fn [_]
     (is (= [] (drain (now (ps/sub (ps/pub nil :t) :a)))) "nil: an empty source")
     (is (= [::sp/invalid :pub] (refusal #(ps/pub false :t))))
     (is (= [::sp/invalid :pub] (refusal #(ps/pub 42 :t))))
     (is (= [::sp/invalid :pub] (refusal #(ps/pub (sp/signal 0) :t))) "a handle of another kind")
     (is (= [::sp/invalid :pub] (refusal #(ps/pub (sp/position (sp/stream)) 7))) "topic-fn")
     (is (= [::sp/invalid :sub] (refusal #(ps/sub {:ctl 1} :a))) "not a router")
     (is (nil? (:ctl (ps/pub nil :t))) "a Router exposes no control stream"))))

(deftest a-reply-is-read-only
  (in-world
   (fn [_]
     (let [p (ps/pub (sp/position (sp/stream)) :t)
           d (ps/sub p :a)]
       (is (= [::sp/invalid :reply] (refusal #(sp/deliver! d 1))))
       (is (sp/handle? (now d)) "the router's own value")))))

(deftest a-sealed-world-refuses-pub-and-sub-at-the-call
  (let [w (sp/world {:slice-ms 0})
        src (sp/with-world w (sp/position (sp/stream)))
        p (sp/with-world w (ps/pub src :t))]
    (sp/seal! w)
    (is (= [::sp/sealed nil] (refusal #(sp/with-world w (ps/pub src :t)))))
    (is (= [::sp/sealed nil] (refusal #(sp/with-world w (ps/sub p :a)))))
    (sp/release-world! w)))

(deftest a-computation-rerun-cancels-the-old-router
  ;; B2: the worker is bound to the run that made it
  (in-world
   (fn [_]
     (let [bus (sp/stream)
           src (sp/position bus)
           sig (sp/signal 0)
           park (sp/deferred)
           seen (atom [])
           c (spin (let [_ (sp/track sig) p (ps/pub src :t)] (swap! seen conj p) (await park)))
           unobserve (sp/observe! c (fn [& _]))
           _ (is (= 1 (count @seen)))
           pos1 (now (ps/sub (first @seen) :a))]
       (sp/write! sig 1)
       (is (= 2 (count @seen)))
       (let [pos2 (now (ps/sub (second @seen) :a))]
         (sp/append! bus {:t :a})
         (sp/close! bus)
         (is (= [:err ::sp/cancelled ::sp/cancelled "cancelled"] (drain pos1)) "the old subscribers see the cancelled end")
         (is (= [{:t :a}] (drain pos2)) "the new router serves"))
       (unobserve)))))

;; ---------------------------------------------------------------------------
;; CLJS: `sub` on a pending router, from the host

#?(:cljs
   (deftest a-pending-router-on-a-non-inline-world
     (async done
            (let [w (sp/world {:inline? false})
                  p (sp/with-world w (ps/pub nil :t))]
              (is (= :pending (first (#'engine/router-cell p))))
              (is (= [::sp/invalid :not-synchronous] (refusal #(sp/with-world w (ps/sub p :a))))
                  "nothing enqueued")
              (js/setTimeout
               (fn []
                 (is (= :published (first (#'engine/router-cell p))))
                 (let [d (sp/with-world w (ps/sub p :a))]
                   (js/setTimeout
                    (fn []
                      (sp/value-async d (fn [v err?]
                                          (is (and (not err?) (sp/handle? v)) "a sub after publication is served")
                                          ;; outside the world's gate: the next test must not start there
                                          (js/setTimeout
                                           (fn []
                                             (sp/release-world! w)
                                             (js/setTimeout
                                              (fn []
                                                (is (= [::sp/released nil] (refusal #(sp/with-world w (ps/sub p :a))))
                                                    "after T21")
                                                (done))
                                              20))
                                           0))))
                    20)))
               20)))))

#?(:cljs
   (deftest a-router-behind-t21
     ;; the creation and the release are both queued: the sub is refused
     ;; ::released once T21 ran, whatever the Router's state
     (async done
            (let [w (sp/world {:inline? false})
                  p (sp/with-world w (ps/pub nil :t))]
              (sp/release-world! w)
              (js/setTimeout
               (fn []
                 (is (= [::sp/released nil] (refusal #(sp/with-world w (ps/sub p :a)))) "T21 first")
                 (done))
               20)))))

#?(:cljs
   (deftest a-missed-barrier-allocates-nothing
     ;; an inline world with a one-item budget and a backlog: the pub queues,
     ;; the sub's barrier misses the turn
     (async done
            (let [w (sp/world {:budget 1})
                  src (sp/with-world w (sp/position (sp/stream)))]
              (sp/send-world! w (fn [] nil))
              (sp/send-world! w (fn [] nil))
              (let [p (sp/with-world w (ps/pub src :t))
                    before (:rows-by-kind (diag/census w))]
                (is (= [::sp/invalid :not-synchronous] (refusal #(sp/with-world w (ps/sub p :a)))))
                (is (= before (:rows-by-kind (diag/census w))) "census unchanged")
                (js/setTimeout
                 (fn []
                   (let [d (sp/with-world w (ps/sub p :a))]
                     (js/setTimeout
                      (fn []
                        (sp/value-async d (fn [v err?]
                                            (is (and (not err?) (sp/handle? v)) "a later sub is served")
                                            (js/setTimeout (fn [] (sp/release-world! w) (done)) 0))))
                      20)))
                 20))))))

#?(:cljs
   (deftest pub-on-a-pending-source-from-a-free-cljs-caller
     (let [w (sp/world {:inline? false})
           src (sp/with-world w (sp/from-coll [1]))]
       (is (= [::sp/invalid :not-synchronous] (refusal #(sp/with-world w (ps/pub src :t)))) "no Router")
       (sp/release-world! w))))
