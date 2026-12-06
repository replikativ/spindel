(ns org.replikativ.spindel.tests.command-outcome-test
  "§4.4 of the 0.2 API cut: a command (write!, post!, deliver!, append!,
   close!, rerun!, release-permit!, detach!, activate!) is one host item
   decided by one side-effect-free probe; its status is what the call
   observed: true committed, false refused, nil queued and not decided during
   the call. JVM witnesses with deterministic producer barriers: the world's
   gate held on the test thread while other threads submit."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task await]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- vworld
  ([] (vworld {}))
  ([opts] (core/world (merge {:verify? true} opts))))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defn- queued [w] (count (seq (rw/g w rw/W-INGRESS))))

(defn- held
  "Holds `w`'s gate while `(submit)` starts producers on other threads that
   enqueue `n` items; then releases it and drains. Returns the producers'
   results (each a future or a value)."
  [w n submit]
  (let [lk (rw/g w rw/W-LOCK)]
    (hs/lock! lk)
    (let [r (try (let [r (submit)]
                   (is (wait-until #(= n (queued w))) "the items are queued")
                   r)
                 (finally (hs/unlock! lk)))]
      (#'engine/process! w)
      (mapv #(if (future? %) (deref % 2000 ::timeout) %) r))))

(defn- entries
  "The journal entries of `w` for command `tag`, refused-local ones included,
   as [accepted? reason item]."
  [w tag]
  (keep (fn [{:keys [item accepted reason]}]
          (cond (= tag (first item)) [accepted reason item]
                (and (= :refused-local (first item)) (= tag (first (second item)))) [accepted reason item]))
        (verify/log w)))

(defn- row [h] (engine/row-of h))

(defn- refusal-of [f]
  (try (f) (catch clojure.lang.ExceptionInfo e [(:type (ex-data e)) (:reason (ex-data e))])))

;; ---------------------------------------------------------------------------
;; Status

(deftest commands-return-what-the-call-observed
  (let [w (vworld)]
    (core/with-world w
      (let [s (core/signal 0) d (core/deferred) mb (core/mailbox) st (core/stream)
            sem (core/semaphore 1) c (spin 1) t (task (await (core/deferred)))]
        (is (true? (core/write! s 1)))
        (is (true? (core/post! mb :m)))
        (is (true? (core/deliver! d 1)))
        (is (false? (core/deliver! d 2)) "already final")
        (is (true? (core/append! st 1)))
        (is (true? (core/close! st)))
        (is (false? (core/close! st)) "already closed: now a refused entry")
        (is (false? (core/append! st 2)) "a closed stream")
        (is (false? (core/release-permit! sem)) "at the maximum: Q9")
        (is (true? (core/rerun! c)))
        (is (true? (core/rerun! c)) "with an invalidation pending: the effects coalesce")
        (is (some? (core/value (task (core/detach! t)) 2000 ::timeout)))
        (is (= [[false :final] [false :closed] [false :closed] [false :over-release]]
               (mapv (juxt :accepted :reason) (remove :accepted (verify/log w)))))
        (core/cancel-task! t)))
    (core/release-world! w)))

(deftest close-with-a-false-error-ends-with-that-error
  ;; `some?`, not truthiness: false is an error value (tag 2)
  (let [w (vworld)]
    (core/with-world w
      (let [st (core/stream) p (core/position st)]
        (is (true? (core/close! st false)))
        (is (= 2 (nth (:item (last (verify/log w))) 2)) "the journal's tag is 2")
        (is (= [false true] (let [r (promise)] (core/value-async p (fn [v err?] (deliver r [v err?]))) (deref r 2000 ::timeout)))
            "a reader gets the false error")))
    (core/release-world! w)))

(deftest invoking-a-deferred-returns-the-delivery-status
  (let [w (vworld)]
    (core/with-world w
      (let [d (core/deferred)]
        (core/seal! w)
        (is (= [::core/sealed nil] (refusal-of #(d 1))) "admission at the call")
        (core/unseal! w)
        (is (true? (d 1)))
        (is (false? (d 2)))))
    (testing "a seal landing while it is queued: (d v) returns nil, not true"
      (let [d (core/deferred w)
            [_ r] (held w 2 #(let [sealing (future (core/seal! w))]
                               (is (wait-until (fn [] (= 1 (queued w)))))
                               [sealing (future (d :v))]))]
        (is (nil? r))
        (is (= [false :sealed] (vec (take 2 (last (entries w :deliver))))))
        (core/unseal! w)))
    (core/release-world! w)))

;; ---------------------------------------------------------------------------
;; §4.4 witnesses

(deftest a-duplicate-delivery-race-commits-once
  (let [w (vworld)
        d (core/deferred w)
        rs (held w 2 #(vector (future (core/deliver! d :a)) (future (core/deliver! d :b))))]
    (is (= [nil nil] rs) "neither call observed its decision")
    (is (= #{[true nil] [false :final]} (set (map (juxt first second) (entries w :deliver))))
        "exactly one commit, one refused :final")
    (core/release-world! w)))

(deftest close-then-append-refuses-the-append
  (let [w (vworld)
        st (core/stream w)
        rs (held w 3 #(vector (future (core/close! st))
                              (future (do (Thread/sleep 50) (core/append! st 1)))
                              (future (do (Thread/sleep 100) (core/close! st)))))]
    (is (= [nil nil nil] rs))
    (is (= [[true nil] [false :closed]] (map (juxt first second) (entries w :close))))
    (is (= [[false :closed]] (map (juxt first second) (entries w :append))))
    (core/release-world! w)))

(deftest a-seal-or-release-between-admission-and-decision-refuses
  (doseq [shut [:seal :release]]
    (let [w (vworld)
          d (core/deferred w)
          ;; a seal queued ahead of the admitted command; a release run by the
          ;; gate holder (T21 inline) while the command is queued
          rs (held w (if (= shut :seal) 2 1)
                   #(if (= shut :seal)
                      (let [sealing (future (core/seal! w))]
                        (is (wait-until (fn [] (= 1 (queued w)))))
                        [(future (core/deliver! d 1)) sealing])
                      (let [f (future (core/deliver! d 1))]
                        (is (wait-until (fn [] (= 1 (queued w)))))
                        (core/release-world! w)
                        [f])))]
      (is (nil? (first rs)))
      (is (= [[false (if (= shut :seal) :sealed :released)]] (map (juxt first second) (entries w :deliver))) (name shut))
      (when (= shut :seal) (core/unseal! w) (core/release-world! w)))))

(deftest a-queued-command-on-a-released-handle-is-refused
  ;; the handle is released between the admission and the decision: refused
  ;; :released-handle, the deferred stays undelivered, nothing is reported,
  ;; and no alias or copy is made; the flip's stamp precedes the probe's
  (let [w (vworld)
        d (core/deferred w)
        d2 (core/in-world w d)              ; another allowance keeps the row
        x (row d)
        handles (rw/gl x rw/HANDLES)
        err (java.io.StringWriter.)
        rs (binding [*err* err]
             (held w 1 #(let [f (future (core/deliver! d 1))]
                          (is (wait-until (fn [] (= 1 (queued w)))))
                          (core/release! d)
                          [f])))]
    (is (= [nil] rs))
    (let [[[accepted reason item]] (entries w :deliver)
          [_ _ _ hid stamp] item
          flips (filter #(= :h-release (first %)) (verify/handle-events w))]
      (is (= [false :released-handle] [accepted reason]))
      (is (some (fn [[_ h s]] (and (= h hid) (< s stamp))) flips) "the release's stamp precedes the probe's"))
    (is (= [::core/released nil] (refusal-of #(core/deliver! d 2))) "a released handle is refused at the call")
    (is (= :pending (core/value d2 100 :pending)) "the deferred stays undelivered")
    (is (= handles (rw/gl x rw/HANDLES)) "no alias acquired")
    (is (= "" (str err)) "nothing reported")
    (core/release-world! w)))

(deftest a-release-before-the-probe-refuses-one-after-it-does-not
  ;; JVM linearization against `release!`: the snapshot under the cell
  ;; monitor is the command's linearization point
  (let [w (vworld)
        s (core/signal w 0)
        keep (core/in-world w s)]
    (testing "after the snapshot (forced inside the item): the command commits"
      (let [orig @#'engine/closed?
            armed (atom true)]
        (with-redefs-fn {#'engine/closed? (fn [x]
                                            (when (and @armed (identical? x (#'engine/peek-row w (row keep))))
                                              (reset! armed false)
                                              @(future (core/release! s)))
                                            (orig x))}
          #(is (true? (core/write! s 1))))
        (is (= 1 (core/value keep))))
      (let [[[accepted _ item]] (entries w :write)
            entry (last (filter #(= :write (first (:item %))) (verify/log w)))
            [hid stamp] (:probe entry)
            [[_ _ flip]] (filter #(and (= :h-release (first %)) (= hid (second %))) (verify/handle-events w))]
        (is accepted)
        (is (< stamp flip) "the flip came after the snapshot")))
    (testing "before the snapshot: refused :released-handle"
      (let [s2 (core/in-world w keep)]
        (is (= [nil] (held w 1 #(let [f (future (core/write! s2 2))]
                                  (is (wait-until (fn [] (= 1 (queued w)))))
                                  (core/release! s2)
                                  [f]))))
        (is (= [false :released-handle] (vec (take 2 (last (entries w :write))))))
        (is (= 1 (core/value keep)) "unchanged")))
    (core/release-world! w)))

(deftest pending-then-wrong-kind-vs-still-unbound
  (testing "pending at admission, bound to a signal at the decision: :kind"
    (let [w (vworld)
          [r] (held w 2 #(let [h (deref (future (core/signal w 0)))]
                           [(future (core/deliver! h 1))]))]
      (is (nil? r))
      (is (= [[false :kind]] (map (juxt first second) (entries w :deliver))))
      (core/release-world! w)))
  (testing "still unbound at the decision (a held-gate command runs first): :unbound"
    (let [w (vworld)
          lk (rw/g w rw/W-LOCK)]
      (hs/lock! lk)
      (let [h (try (let [h (deref (future (core/signal w 0)))]
                     (is (= 1 (queued w)))
                     (is (false? (core/deliver! h 1)) "the held-gate call decides inline: false")
                     h)
                   (finally (hs/unlock! lk)))]
        (#'engine/process! w)
        (let [[[accepted reason [_ _ _ _ _ [creation state]]]] (entries w :deliver)]
          (is (= [false :unbound :pending] [accepted reason state]))
          (is (some #(and (= :h-bind (first %)) (= creation (second %))) (verify/handle-events w))
              "the creation bound it afterwards"))
        (is (= [::core/invalid :deliver] (refusal-of #(core/deliver! h 1))) "bound now: refused at the call"))
      (core/release-world! w))))

(deftest a-release-queued-ahead-of-a-confirmation-wrapper
  ;; the portable confirmation (§4.4): the wrapper runs after T21, so the
  ;; command's own admission throws inside it
  (let [w (vworld)
        d (core/deferred w)
        out (promise)
        confirm (fn []
                  (try
                    (core/send-world! w (fn [] (deliver out (try [:ok (core/deliver! (core/in-world w d) 1)]
                                                                 (catch Exception e [:admission (:type (ex-data e))])))))
                    (catch Exception e (deliver out [:not-submitted (:type (ex-data e))]))))]
    (held w 2 #(let [r (future (core/release-world! w))]
                 (is (wait-until (fn [] (= 1 (queued w)))))
                 (confirm)
                 [r]))
    (is (= [:admission ::core/released] (deref out 2000 ::timeout))))
  (let [w (vworld) d (core/deferred w) out (promise)]
    (core/send-world! w (fn [] (deliver out [:ok (core/deliver! (core/in-world w d) 1)])))
    (is (= [:ok true] (deref out 2000 ::timeout)) "decided inline in the wrapper")
    (core/release-world! w)))

(deftest send-world-confirmation-in-a-fork
  (let [w (vworld) d (core/deferred w) f (core/fork! w) out (promise)]
    (core/send-world! f (fn [] (deliver out (core/deliver! (core/in-world f d) :x))))
    (is (true? (deref out 2000 ::timeout)))
    (is (= :pending (core/value d 100 :pending)) "the parent's deferred is untouched")
    (is (= :x (core/value (core/in-world f d))))
    (core/release-world! f)
    (core/release-world! w)))

(deftest activation-races
  (let [w (vworld) pubs (atom [])]
    (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
    (core/with-world w (task (core/savepoint :s nil)))
    (is (wait-until #(seq @pubs)))
    (testing "losing to the owner's release: refused"
      (let [i (core/instantiate (first @pubs))]
        (core/release-world! w)
        (is (false? (core/activate! i 1)))
        (is (= :released (:reason (last (verify/log i)))))))
    (testing "activated already: the pending resource is gone"
      (let [w (vworld) pubs (atom [])]
        (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
        (core/with-world w (task (core/savepoint :s nil)))
        (is (wait-until #(seq @pubs)))
        (let [i (core/instantiate (first @pubs))]
          (is (true? (core/activate! i 1)))
          (is (false? (core/activate! i 2)))
          (is (= :born (:reason (last (verify/log i)))))
          (core/release-world! i))
        (core/release-world! w)))))

(deftest the-cleanup-exception-is-per-command
  ;; Z#40: a finalizer of a cancelled run after T21 still delivers; it may
  ;; not invalidate a computation or detach a task
  (let [w (vworld)
        d (core/deferred w)
        c (core/with-world w (spin 1))
        t2 (core/with-world w (task (await (core/deferred))))
        out (promise)
        _ (core/with-world w
            (task (try (await (core/deferred))
                       (finally
                         (deliver out [(core/deliver! d :fin)
                                       (core/rerun! c)
                                       (try (core/detach! t2) (catch Exception e [(:type (ex-data e)) (:reason (ex-data e))]))])))))]
    (Thread/sleep 50)
    (core/release-world! w)
    (let [[delivered rerun detach] (deref out 2000 ::timeout)]
      (is (true? delivered) "deliver! keeps the cleanup exception")
      (is (false? rerun) "rerun! has none")
      (is (contains? #{false [::core/invalid :finalizer]} detach) "detach! has none"))
    (is (= [false :released] (vec (take 2 (first (entries w :rerun))))))))

(deftest a-held-gate-command-decides-before-the-threads-queued-items
  ;; H1: inside an item, a command runs at once, ahead of a send-world! item
  ;; the same thread queued earlier
  (let [w (vworld) d (core/deferred w) order (atom []) out (promise)]
    (core/send-world! w (fn []
                          (core/send-world! w #(swap! order conj [:queued (core/deliver! d :late)]))
                          (swap! order conj [:inline (core/deliver! d :early)])
                          (deliver out true)))
    (deref out 2000 nil)
    (is (wait-until #(= 2 (count @order))))
    (is (= [[:inline true] [:queued false]] @order))
    (core/release-world! w)))

(deftest two-queued-releases-compete-for-one-permit
  ;; Q9: one commits, the other is refused :over-release
  (let [w (vworld) s (core/semaphore w 1)]
    (is (= :acquired (core/value (core/with-world w (task (core/acquire! s))))))
    (is (= [nil nil] (held w 2 #(vector (future (core/release-permit! s)) (future (core/release-permit! s))))))
    (is (= #{[true nil] [false :over-release]} (set (map (juxt first second) (entries w :release)))))
    (is (= 1 (core/permits s)))
    (core/release-world! w)))

(deftest a-queued-command-on-a-non-inline-world-returns-nil
  (let [w (vworld {:inline? false}) d (core/deferred w)]
    (is (wait-until #(core/value (core/with-world w (task true)) 2000 false)))
    (is (nil? (core/deliver! d 1)))
    (is (= 1 (core/value d 2000 ::timeout)) "it commits later")
    (core/release-world! w)))

;; ---------------------------------------------------------------------------
;; Decisions on #451: a handle of another family throws at the call; IAtom
;; interop reports a refusal decided during the call as its condition

(defn- outcome [f]
  (try (let [v (f)] [:returned v])
       (catch clojure.lang.ExceptionInfo e [(:type (ex-data e)) (:reason (ex-data e))])))

(deftest a-handle-of-another-family-throws-at-the-call
  (let [a (vworld) b (vworld)
        [s d mb st sem c] (core/with-world a [(core/signal 0) (core/deferred) (core/mailbox) (core/stream)
                                              (core/semaphore 1) (spin 1)])
        k (core/with-world a (task (await (core/deferred))))
        before (count (verify/log b))
        lineage [::core/invalid :lineage]]
    (core/with-world b
      (is (= (vec (repeat 13 lineage))
             (core/value
              (task [(outcome #(core/write! s 1)) (outcome #(reset! s 1)) (outcome #(swap! s inc))
                     (outcome #(compare-and-set! s 0 1)) (outcome #(core/deliver! d 1)) (outcome #(d 1))
                     (outcome #(core/post! mb 1)) (outcome #(core/append! st 1)) (outcome #(core/close! st))
                     (outcome #(core/release-permit! sem)) (outcome #(core/rerun! c)) (outcome #(core/detach! k))
                     (outcome #(core/swap-deltas! s (fn [v] [v nil])))])
              2000 ::timeout))))
    (is (empty? (filter #(#{:write :deliver :post :append :close :release :rerun :detach :refused-local} (first (:item %)))
                        (drop before (verify/log b))))
        "no command was submitted to b")
    (is (= 0 (core/value s)) "a unchanged")
    (core/release-world! a) (core/release-world! b)))

(deftest iatom-interop-reports-a-decided-refusal
  (let [w (vworld)
        s (core/value (core/with-world w (task (core/signal 0))) 2000 ::timeout)]
    ;; s was owned by the task's run scope: closed once the task retired
    (is (wait-until #(false? (core/write! s 1))) "a write to the closed signal is refused")
    (testing "decided during the call: the condition of its reason"
      (is (= [::core/closed nil] (outcome #(reset! s 1))))
      (is (= [::core/closed nil] (outcome #(swap! s inc))))
      (is (= [::core/closed nil] (outcome #(core/swap-deltas! s (fn [v] [(inc v) nil])))))
      (is (= [:returned false] (outcome #(compare-and-set! s 0 1))) "compareAndSet: false"))
    (testing "the fork-cut relation (same family): refused in the item, reported by reset!"
      (let [left (core/fork! w)
            sl (core/signal left 0)
            right (core/fork! w)]
        (is (= [[:returned false] [::core/invalid :lineage] [::core/invalid :lineage] [:returned false]]
               (core/value (core/with-world right
                             (task [(outcome #(core/write! sl 1)) (outcome #(reset! sl 1))
                                    (outcome #(swap! sl inc)) (outcome #(compare-and-set! sl 0 1))]))
                           2000 ::timeout)))
        (is (= 0 (core/value sl)))
        (core/release-world! left) (core/release-world! right)))
    (testing "queued: reset! returns the value, the write is decided as write! is"
      (let [s2 (core/signal w 0)
            [_ r] (held w 2 #(let [sealing (future (core/seal! w))]
                               (is (wait-until (fn [] (= 1 (queued w)))))
                               [sealing (future (reset! s2 7))]))]
        (is (= 7 r))
        (is (= [false :sealed] (vec (take 2 (last (entries w :write))))))
        (is (= 0 (core/value s2)))
        (core/unseal! w)))
    (testing "decided inline while unbound: :unbound with its evidence"
      (let [lk (rw/g w rw/W-LOCK)]
        (hs/lock! lk)
        (let [r (try (let [h (deref (future (core/signal w 0)) 2000 ::timeout)]
                       (is (= 1 (queued w)))
                       (try (reset! h 1) :returned (catch clojure.lang.ExceptionInfo e (ex-data e))))
                     (finally (hs/unlock! lk)))]
          (#'engine/process! w)
          (is (= [::core/invalid :unbound :write] ((juxt :type :reason :op) r)))
          (is (vector? (:evidence r)) "verify mode: the probe's evidence"))))
    (core/release-world! w)))
