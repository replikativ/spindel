;; From the repository root:
;; clojure -Sdeps '{:paths ["src" "test"]}' -M -i formal/test/spindel/oracle/gen/samples-allocation.clj
(ns samples-allocation
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [await await-all await-any spin task track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]))

(defn- record!
  "Records `scenario`'s log; `expect` states the logged event the scenario exists for."
  [name scenario expect]
  (let [w (core/world {:verify? true :slice-ms nil :hook (verify/projecting-hook)})]
    (try
      (core/with-world w
        (scenario w)
        (core/host-call! w (constantly nil))
        (let [items (verify/log w)]
          (expect items)
          (spit (str "formal/test/spindel/oracle/allocation-" name ".edn")
                (verify/recording-edn items true))))
      (finally
        (core/release-world! w)
        (assert (= true (core/await-complete w 5000 ::timeout)))))))

(defn- task-read! [_]
  (let [s (core/signal 7)
        t (task [(await s) (await-all [s s])])
        joined (promise)
        stop (core/on-joined t #(deliver joined true))]
    (try (assert (= true (deref joined 5000 ::timeout)))
         (finally (stop)))
    (assert (= [7 [7 7]] (core/value t 5000 ::timeout)))))

(defn- observe-once! [c expected]
  (let [result (promise)
        stop (core/observe! c #(deliver result [%1 %2]))]
    (try
      (assert (= [expected false] (deref result 5000 ::timeout)))
      (finally (stop)))))

(defn- restore! [w stale?]
  (let [runs (atom [])
        s (core/signal 7)
        t (when stale? (core/signal 1))
        d (spin (swap! runs conj :d) (iv/get-new (track s)))
        c (if stale?
            (spin (swap! runs conj :c) (+ (iv/get-new (track t)) (await d)))
            (spin (swap! runs conj :c) (inc (await d))))]
    (observe-once! c 8)
    (core/host-call! w (constantly nil))
    (when stale? (core/write! t 2))
    (observe-once! c (if stale? 9 8))
    (assert (= (if stale? [:c :d :c] [:c :d]) @runs))))

(defn- restore-pinned! [w]
  (let [runs (atom 0)
        s (core/signal 7)
        t (core/signal 0)
        d (spin (swap! runs inc) (iv/get-new (track s)))
        c (spin (if (zero? (iv/get-new (track t))) (await d) 9))]
    (observe-once! c 7)
    (core/host-call! w (constantly nil))
    (core/pin! d)
    (core/write! t 1)
    (observe-once! c 9)
    (core/write! s 8)
    (core/host-call! w (constantly nil))
    ;; The pin retains D and its restored edge but does not demand a rerun.
    (assert (= 1 @runs))
    (let [fork (core/fork! w)]
      (try
        (assert (= 21 (core/world-id fork)))
        (finally
          (core/release-world! fork)
          (assert (= true (core/await-complete fork 5000 ::timeout))))))))

(defn- unread-dependency! [w]
  (let [ready (core/signal 1)
        pending (core/deferred)
        source (core/signal 2)
        debtor (spin (iv/get-new (track source)))
        owner (spin (await-any [pending ready]) (await debtor))]
    ;; The losing await-any dependency never delivered a version. Even though
    ;; debtor did, the next observation must rerun the owner.
    (dotimes [_ 2]
      (observe-once! owner 2)
      (core/host-call! w (constantly nil)))))

(defn- repeated-restoration! [w]
  (let [left (core/signal 1)
        right (core/signal 2)
        a (spin (iv/get-new (track left)))
        b (spin (iv/get-new (track right)))
        total (spin (+ (await a) (await b)))]
    ;; The third observation uses the certificate made from restored edges.
    (dotimes [_ 3]
      (observe-once! total 3)
      (core/host-call! w (constantly nil)))))

(defn- check-restored-site! []
  (let [w (core/world {:slice-ms nil})]
    (try
      (core/with-world w
        (let [a (core/signal 0)
              b (core/signal 7)
              c (spin (track a)
                      (let [i (track b)] [(iv/get-old i) (iv/get-new i)]))
              initial (promise)
              changed (promise)]
          (observe-once! c [nil 7])
          (core/host-call! w (constantly nil))
          (let [stop (core/observe! c (fn [value error?]
                                        (if (realized? initial)
                                          (deliver changed [value error?])
                                          (deliver initial [value error?]))))]
            (try
              (assert (= [[nil 7] false] (deref initial 5000 ::timeout)))
              (core/write! b 8)
              (assert (= [[7 8] false] (deref changed 5000 ::timeout)))
              (finally (stop))))))
      (finally
        (core/release-world! w)
        (assert (= true (core/await-complete w 5000 ::timeout)))))))

(record! "restore-unread" unread-dependency!
         #(gs/expect-item! % :dispatch "restore-unread: the owner reruns on the next observation"))
(record! "restore-repeated" repeated-restoration!
         #(do (gs/expect! (= 3 (count (gs/entries % :observe true))) "restore-repeated: three observations")
              (gs/expect-no-item! % :dispatch "restore-repeated: every observation restores without a rerun")))
(record! "task-signal" task-read!
         #(gs/expect-item! % :spawn-top "task-signal: a task reads the signal"))
(record! "restore-valid" #(restore! % false)
         #(gs/expect-no-item! % :dispatch "restore-valid: the second observation restores without a rerun"))
(record! "restore-stale" #(restore! % true)
         #(do (gs/expect-item! % :write "restore-stale: the tracked signal is written")
              (gs/expect-item! % :dispatch "restore-stale: the stale computation reruns")))
(record! "restore-pinned" restore-pinned!
         #(do (gs/expect-item! % :pin "restore-pinned: D is pinned")
              (gs/expect-item! % :fork-host "restore-pinned: a fork after the restoration")))
(check-restored-site!)
