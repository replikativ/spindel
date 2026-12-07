(ns org.replikativ.spindel.tests.host-call-sync-test
  "§2.4 of the 0.2 API cut (CLJS): a synchronous `host-call!` either answers
   or never runs `f`; its tags carry nil and false, returned or thrown. §4.4
   on CLJS: a queued command returns nil and commits later; a handle pending
   at admission is refused :kind in its item, and a command on it from inside
   the gate is queued behind its creation (§5.0)."
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is async]])
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.testing.verify :as verify]))

#?(:cljs
   (defn- reason [f]
     (try (f) :answered (catch :default e (:reason (ex-data e))))))

#?(:cljs
   (defn- later [f] (js/setTimeout f 20)))

#?(:cljs
   (defn- finish
     "Ends the test outside the world's gate: a callback runs under it, and
      the next test must not start there."
     [w done]
     (js/setTimeout (fn [] (core/release-world! w) (done)) 0)))

#?(:cljs
   (defn- refusals [w tag]
     (keep (fn [{:keys [item reason]}]
             (cond (= tag (first item)) reason
                   (and (= :refused-local (first item)) (= tag (first (second item)))) reason))
           (verify/log w))))

#?(:cljs
   (deftest a-world-that-is-not-inline-refuses-before-submission
     (async done
            (let [w (core/world {:inline? false :verify? true})
                  n (atom 0)
                  before (count (verify/log w))]
              (is (= :not-synchronous (reason #(core/host-call! w (fn [] (swap! n inc))))))
              (later (fn []
                       (is (zero? @n) "f never ran")
                       (is (= before (count (verify/log w))) "no journal entry")
                       (core/release-world! w)
                       (done)))))))

#?(:cljs
   (deftest a-missed-item-is-withdrawn
     ;; an inline world with a one-item budget and a backlog: the turn misses
     ;; the wrapper, the caller withdraws it; it never runs, not even later
     (async done
            (let [w (core/world {:budget 1 :verify? true})
                  n (atom 0)
                  d (core/deferred w)]
              (core/send-world! w (fn [] nil))
              (core/send-world! w (fn [] nil))
              (is (= :not-synchronous (reason #(core/host-call! w (fn [] (swap! n inc))))))
              (core/send-world! w (fn [] nil))
              (is (= :not-synchronous (reason #(core/host-call! w (fn [] (throw nil)))))
                  "never f's thrown nil")
              (core/send-world! w (fn [] nil))
              (is (nil? (core/deliver! d 1)) "a late ordinary command is not withdrawn: nil")
              (later (fn []
                       (is (zero? @n) "f never ran, after draining")
                       (core/value-async d (fn [v _]
                                             (is (= 1 v) "the command committed later")
                                             (finish w done)))))))))

#?(:cljs
   (deftest nil-and-false-survive-every-cljs-path
     (let [w (core/world)
           thrown (fn [f] (try (f) ::none (catch :default t t)))]
       (is (nil? (core/host-call! w (fn [] nil))) "inline")
       (is (false? (core/host-call! w (fn [] false))))
       (is (nil? (thrown #(core/host-call! w (fn [] (throw nil))))))
       (is (false? (thrown #(core/host-call! w (fn [] (throw false))))))
       (is (= [nil false nil false]
              (core/host-call! w (fn [] [(core/host-call! w (fn [] nil))
                                         (core/host-call! w (fn [] false))
                                         (thrown #(core/host-call! w (fn [] (throw nil))))
                                         (thrown #(core/host-call! w (fn [] (throw false))))])))
           "the held-gate direct call")
       (core/send-world! w (fn [] nil))
       (is (false? (core/host-call! w (fn [] false))) "own-item, behind a backlog")
       (core/send-world! w (fn [] nil))
       (is (nil? (thrown #(core/host-call! w (fn [] (throw nil))))) "own-item, a thrown nil")
       (core/send-world! w (fn [] nil))
       (is (false? (thrown #(core/host-call! w (fn [] (throw false))))) "own-item, a thrown false")
       (core/release-world! w))))

#?(:cljs
   (deftest queued-commands-on-cljs
     (async done
            (let [w (core/world {:inline? false :verify? true})
                  d (core/deferred w)
                  h (core/signal w 0)            ; pending: its creation is queued
                  out (atom nil)
                  pending (atom nil)]
              (is (nil? (core/deliver! d 1)) "queued: nil")
              (is (nil? (core/deliver! h 1)) "a pending handle: admitted, decided in the item")
              ;; a wrapper queued ahead of a creation: its command on the
              ;; still unbound handle is queued behind the creation (§5.0)
              (core/send-world! w (fn [] (reset! out [(core/deliver! @pending 1)])))
              (reset! pending (core/deferred w))
              (later (fn []
                       (is (= [nil] @out) "queued, not decided inline")
                       (is (= [:kind] (vec (refusals w :deliver))))
                       (core/value-async @pending (fn [v _]
                                                    (is (= 1 v) "delivered after its creation")
                                                    (core/value-async d (fn [v _]
                                                                          (is (= 1 v) "committed later")
                                                                          (finish w done)))))))))))

#?(:cljs
   (deftest iatom-interop-on-cljs
     ;; a refusal decided during the call throws its condition; a queued
     ;; reset! returns the value; a bare swap! on a world that is not
     ;; inline refuses before submission
     (async done
            (let [w (core/world {:verify? true})
                  t (core/with-world w (task (core/signal 0)))
                  kind (fn [f] (try (f) :returned (catch :default e (:type (ex-data e)))))]
              (core/value-async t (fn [s _]
                                    (later
                                     (fn []
                                       (is (false? (core/write! s 1)) "the task's signal closed with its scope")
                                       (is (= ::core/closed (kind #(reset! s 1))))
                                       (is (= ::core/closed (kind #(swap! s inc))))
                                       (let [nw (core/world {:inline? false})
                                             s2 (core/signal nw 0)]
                                         (is (= 5 (reset! s2 5)) "queued: the value")
                                         (is (= :not-synchronous (reason #(swap! s2 inc))))
                                         (core/value-async s2 (fn [v _]
                                                                (is (= 5 v) "the queued write committed, the swap never ran")
                                                                (core/release-world! nw)
                                                                (finish w done))))))))))))
