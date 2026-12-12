(ns org.replikativ.spindel.tests.formal-review-test
  "Engine fixes from the ansatz formal review (2026-11-17): I12 on revalidation,
   host items refused after release, exact `blocked?` beyond depth 64, kind
   checks on host source operations, `(await-any [])`, readoption by kind."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task await track]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.gate :refer [with-held-gate]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def ^:dynamic *divergences* nil)
(defn- vworld [] (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))
(defn- pworld [] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook *divergences*))}))
(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))
(defn- wait-until [f] (loop [n 400] (or (f) (when (pos? n) (Thread/sleep 5) (recur (dec n))))))
(defn- rank [w h] (core/host-call! w #(aget ^objects (#'engine/row-of h) rw/C-RANK)))
(defn- invalid [f] (try (f) :accepted (catch clojure.lang.ExceptionInfo e (or (:reason (ex-data e)) (throw e)))))

(deftest revalidation-raises-the-rank
  ;; I12/I14: c reads d; c is demoted; d reruns with the same value and now awaits a deeper
  ;; e, so it is raised; c's revalidation must raise c above d
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [flag (core/signal false)
             e1 (spin 1) e2 (spin (inc (await e1))) e3 (spin (inc (await e2)))
             d (spin (if (iv/get-new (track flag)) (do (await e3) 1) 1))
             c (spin (inc (await d)))
             stop-d (core/observe! d (fn [_ _]))
             stop-c (core/observe! c (fn [_ _]))]
         (is (= 2 (core/value c 1000 ::timeout)))
         (stop-c)
         (core/write! flag true)
         (is (= 1 (core/value d 1000 ::timeout)))
         (is (wait-until #(> (long (rank w d)) 1)) "d was raised")
         (is (= 2 (core/value c 1000 ::timeout)))
         (is (> (long (rank w c)) (long (rank w d))) "I12 after revalidation")
         (stop-d))))))

(deftest host-items-queued-before-release-are-refused
  (checked
   (let [w (vworld)
         s (core/with-world w (core/signal 1))
         ran (atom false)
         queued #(count (seq (aget ^objects w rw/W-INGRESS)))
         ops (promise)]
     ;; the turn after the release is this thread's: it gets no refusal
     (is (nil? (try (with-held-gate [w :turn]
                      (let [op1 (future (core/write! s 2))
                            _ (is (wait-until #(= 1 (queued))))
                            op2 (future (core/with-world w (task (reset! ran true) :ran)))
                            _ (is (wait-until #(= 2 (queued))))
                            drop (future (core/release! s))]
                        (deliver ops [op1 op2])
                        (is (nil? (deref drop 1000 ::timeout)))
                        (is (= 3 (queued)))
                        (core/release-world! w)))  ; T21 first
                    nil
                    (catch Throwable t t))))
     (do
       (run! #(deref % 1000 ::timeout) @ops)
       (is (true? (core/await-complete w 2000 ::timeout)))
       (is (false? @ran) "no task body runs in a released world")
       ;; §4.4: the world-shut check comes first, so the write (through the
       ;; handle object `release!` invalidated meanwhile) is refused :released
       (is (= [[:release-world true nil] [:write false :released] [:spawn-top false nil] [:handle-drop false nil]]
              (mapv (juxt (comp first :item) :accepted :reason)
                    (drop-while #(not= :release-world (first (:item %))) (verify/log w)))))))))

(deftest a-blocked-chain-deeper-than-64
  ;; §4.5.6 is a least fixpoint without a depth bound: 100 tasks, each awaiting the next,
  ;; the last a deferred: the first is blocked
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [gate (core/deferred)
             ts (loop [i 0 prev gate acc []]
                  (if (= i 100) acc
                      (let [t (let [p prev] (task (await p)))] (recur (inc i) t (conj acc t)))))
             top (peek ts)]
         (is (wait-until #(core/host-call! w (fn [] (#'engine/blocked? w (#'engine/row-of top) 0)))))
         (core/deliver! gate :go)
         (is (= :go (core/value top 2000 ::timeout))))))))

(deftest host-source-operations-check-kinds
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/signal 1) d (core/deferred) m (core/mailbox {:capacity 1}) t (task 1)]
         (is (= [:write :deliver :post :release]
                [(invalid #(core/write! d 1)) (invalid #(core/deliver! s 1))
                 (invalid #(core/post! s 1)) (invalid #(core/release-permit! m))]))
         (is (= :accepted (invalid #(do (core/pin! t) (core/unpin! t)))) "a task may be pinned")
         (is (= :take (try (core/value (task (core/take! s)) 1000 ::timeout) nil
                           (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))))
         (is (= 1 (core/value s)) "nothing changed")
         (core/post! m :x)
         (is (= :x (core/value (task (core/take! m)) 1000 ::timeout)) "the right kind still works"))))))

(deftest await-any-of-nothing-is-an-error
  (checked
   (let [w (vworld)]
     (core/with-world w
       (is (= [::core/invalid :await-any :non-empty]
              (try (core/value (task (core/await-any [])) 1000 ::timeout) nil
                   (catch clojure.lang.ExceptionInfo e ((juxt :type :reason :expected) (ex-data e))))))
       (is (= [] (core/value (task (core/await-all [])) 1000 ::timeout)))))))

(deftest readoption-needs-the-same-kind
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [flag (core/signal false)
             c (spin (if (iv/get-new (track flag)) (core/mailbox {:capacity 1}) (core/signal 1)))
             stop (core/observe! c (fn [_ _]))
             h1 (core/value c 1000 ::timeout)]
         (is (= 1 (core/value h1 1000 ::timeout)))
         (core/write! flag true)
         (is (wait-until #(not= h1 (core/value c 1000 ::timeout))))
         (let [h2 (core/value c 1000 ::timeout)]
           (core/post! h2 :x)                      ; a mailbox, not the readopted signal
           (is (= :x (core/value (task (core/take! h2)) 1000 ::timeout))))
         (stop))))))

(deftest world-id-is-the-worlds-own
  (let [w (core/world {})
        c (core/fork! w)]
    (is (number? (core/world-id w)))
    (is (not= (core/world-id w) (core/world-id c)) "a fork has its own id")))

(deftest a-host-operation-inside-a-slice-starts-no-nested-slice
  ;; D0: one slice per world. observe!/value-async/pin! of a computation that needs a run,
  ;; called from a running body, queue its run; an await (which parks first) still runs the
  ;; debtor inline
  (let [depths (atom [])
        orig @#'engine/slice!]
    (with-redefs [engine/slice! (fn [r g]
                                  (let [r* (#'engine/processing-run*)]
                                    (swap! depths conj (boolean (and r* (aget ^objects r* rw/R-SLICE)))))
                                  (orig r g))]
      (checked
       (let [w (vworld)]
         (core/with-world w
           (let [c (spin (+ 1 2)) d (spin (+ 3 4)) seen (promise) seen2 (promise)]
             (is (= :ok (core/value (task (core/observe! c (fn [v _] (deliver seen v)))
                                          (core/value-async d (fn [v _] (deliver seen2 v)))
                                          :ok)
                                    1000 ::timeout)))
             (is (= [3 7] [(deref seen 1000 ::none) (deref seen2 1000 ::none)]))
             (is (not-any? true? @depths) "no slice starts while another run holds the slice")
             (is (= 2 (core/value (task (inc (await (spin 1)))) 1000 ::timeout)) "awaits unchanged"))))))))

(deftest host-creations-queued-before-release-are-refused
  ;; a host signal or pull sequence admitted before T21 and processed after it (refusal
  ;; samples, root-shut): refused like every other host item
  (checked
   (let [w (vworld)
         queued #(count (seq (aget ^objects w rw/W-INGRESS)))
         creations (promise)]
     ;; the turn after the release is this thread's: it gets no refusal
     (is (nil? (try (with-held-gate [w :turn]
                      (let [a (future (core/with-world w (core/signal 3)))
                            _ (is (wait-until #(= 1 (queued))))
                            b (future (core/with-world w (core/aseq [k 0] (when (< k 1) [k (inc k)]))))
                            _ (is (wait-until #(= 2 (queued))))]
                        (deliver creations [a b])
                        (core/release-world! w)))
                    nil
                    (catch Throwable t t))))
     (do
       (run! #(deref % 1000 nil) @creations)
       (is (= [[:release-world true] [:create-source-top false] [:create-link-top false]]
              (mapv (juxt (comp first :item) :accepted)
                    (drop-while #(not= :release-world (first (:item %))) (verify/log w)))))
       (is (true? (core/await-complete w 2000 ::timeout)))))))

(deftest a-body-creates-nothing-after-its-world-is-released
  ;; user decision 2026-11-18 (model root-shut on body paths): a released world takes no new
  ;; work from bodies either. Releasing from a body cancels every run (tasks through the root
  ;; scope, computations through their revoked demand), and a creation in a released world
  ;; throws ::released before any item; either way nothing is created
  (doseq [mk [:task :spin]]
    (checked
     (let [w (vworld)
           seen (atom [])
           attempt (fn [label f]
                     (swap! seen conj [label (try (some? (f))
                                                  (catch clojure.lang.ExceptionInfo _ false))]))]
       (core/with-world w
         (let [body (fn [] (core/release-world! w))
               x (case mk
                   :task (task (body)
                               (attempt :spawn #(task 1))
                               (attempt :create-comp #(spin 1))
                               (attempt :signal #(core/signal 1))
                               (attempt :aseq #(core/aseq [k 0] (when (< k 1) [k (inc k)]))))
                   :spin (spin (body)
                               (attempt :spawn #(task 1))
                               (attempt :create-comp #(spin 1))
                               (attempt :signal #(core/signal 1))
                               (attempt :aseq #(core/aseq [k 0] (when (< k 1) [k (inc k)])))))]
           (when (= mk :spin) (core/value-async x (fn [_ _])))
           (is (true? (core/await-complete w 2000 ::timeout)))
           (is (every? (comp false? second) @seen) (str mk ": no handle " @seen))
           (is (not-any? #(#{:spawn :create-comp :create-source :create-link} (first (:item %)))
                         (drop-while #(not= :release-world (first (:item %))) (verify/log w))))))))))

(deftest a-refused-cycle-changes-no-rank
  ;; I12 (refusal sample 44): a's await of b would close a cycle (b awaits a). The raise is
  ;; planned and refused as a whole: every live dep edge keeps rank(creditor) > rank(debtor)
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [cell (atom nil)
             a (spin (await (deref cell)))
             b (spin (inc (await a)))
             _ (reset! cell b)]
         (is (vector? (try (core/value a 1000 ::timeout) (catch clojure.lang.ExceptionInfo e [:err (ex-message e)]))))
         (core/host-call! w
                          (fn []
                            (doseq [row (hs/mvals (aget ^objects w rw/W-REG))
                                    :when (and (== rw/T-EDGE (aget ^objects row rw/TYPE))
                                               (== rw/EK-DEP (aget ^objects row rw/E-KIND)))]
                              (let [c (#'engine/rv w (aget ^objects row rw/E-CRED))
                                    d (#'engine/rv w (aget ^objects row rw/E-DEBTOR))]
                                (when (and (== rw/T-COMP (aget ^objects c rw/TYPE)) (== rw/T-COMP (aget ^objects d rw/TYPE)))
                                  (is (> (long (aget ^objects c rw/C-RANK)) (long (aget ^objects d rw/C-RANK)))
                                      "I12 on every live dep edge"))))))
         (core/release-world! w)
         (is (true? (core/await-complete w 2000 ::timeout))))))))

(deftest a-re-await-consumes-the-suffix-baseline
  ;; §4.4: after a restart, a suffix debtor stays cached until the new run awaits it again;
  ;; the re-await's own edge retains it, so its adoption baseline entry is consumed then, not
  ;; at completion. Checked while the restarted run is parked after its re-await.
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/signal 1)
             gates [(core/deferred) (core/deferred)]
             runs (atom -1)
             d (spin 10)
             c (spin (let [x (iv/get-new (track s))
                           i (swap! runs inc)
                           y (await d)]
                       (+ x y (await (nth gates (min i 1))))))
             stop (core/observe! c (fn [_ _]))
             adopt-base #(core/host-call! w (fn [] (count (seq (aget ^objects (#'engine/row-of c) rw/C-ADOPT-BASE)))))]
         (core/deliver! (first gates) 0)
         (is (= 11 (core/value c 1000 ::timeout)))
         (core/write! s 2)                     ; restart: d's edge (after the track) becomes a suffix entry
         (is (wait-until #(= 1 @runs)) "the second run started")
         (is (zero? (adopt-base)) "parked after re-awaiting d: its entry was consumed")
         (core/deliver! (second gates) 0)
         (is (= 12 (core/value c 1000 ::timeout)))
         (stop))))))

(deftest a-refused-multi-member-await-changes-nothing
  ;; T6 refusal is atomic: the second member closes a cycle, so the first member gets no edge
  ;; or copy-on-write row, and no rank changes.
  (checked
   (let [parent (pworld)
         e (core/with-world parent (spin 5))
         w (core/fork! parent)]
     (core/with-world w
       (let [cell (atom nil)
             refused-state (atom nil)
             state (fn []
                     (let [r (#'engine/processing-run*)]
                       [(#'engine/peek-id w) (aget ^objects r rw/R-EIDX) (aget ^objects r rw/R-CURSOR)
                        (set (keys (aget ^objects w rw/W-FWD)))]))
             a (spin (let [before (state)]
                       (try (core/await-all [e (deref cell)])
                            (catch clojure.lang.ExceptionInfo ex
                              (reset! refused-state [before (state)])
                              (throw ex)))))
             b (spin (inc (first (await a))))
             _ (reset! cell b)]
         ;; b first: b's edge on a exists when a's await reaches its second member, b
         (is (some? (try (core/value b 1000 ::timeout) nil
                         (catch clojure.lang.ExceptionInfo ex ex))) "b fails (a's await was refused)")
         (let [[before after] @refused-state]
           (is (some? before))
           (is (= before after) "allocator, effect index, cursor and fork copies survive refusal"))
         (is (some #(and (= :await (first (:item %))) (false? (:accepted %))) (verify/log w))
             "the await was refused")
         ;; the commit right after the refusal: no dep edge from a was left behind
         (let [aid (core/host-call! w #(aget ^objects (#'engine/row-of a) rw/ID))
               l (verify/log w)
               i (first (keep-indexed (fn [i e] (when (and (= :await (first (:item e))) (false? (:accepted e))) i)) l))
               nxt (first (filter :proj (drop (inc i) l)))]
           (is (empty? (filter (fn [[_ ed]] (and (= :dep (:kind ed)) (= aid (:creditor ed))))
                               (:edges (:proj nxt))))
               (str "edges after the refusal: " (:edges (:proj nxt)))))
         (core/release-world! w)
         (is (true? (core/await-complete w 2000 ::timeout)))))
     (core/release-world! parent))))
