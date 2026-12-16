(ns org.replikativ.spindel.tests.sci.effects-test
  "Effects from SCI bodies: registered custom effects exposed by symbol (R3),
   and the built-in effects whose callbacks run SCI code on host threads
   (offload, external, await-op)."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.sci :as ssci]
            [org.replikativ.spindel.tests.sci.support :as s :refer [checked ev v outcome]]
            [sci.core :as sci]))

(core/register-effect! `twice (fn [[x] _] [:value (* 2 x)]))
(core/register-effect! `park (fn [[h] _] [:await h]))
(core/register-effect! `where (fn [_ ctx] [:value (select-keys ctx [:path :site])]))
(core/register-effect! `later (fn [_ _] [:value :effect]))
(core/register-effect! `unexposed (fn [_ _] [:value :leaked]))

(deftest custom-effects-from-sci
  (checked
   (let [w (s/vworld)
         d (core/with-world w (core/deferred))
         ctx (s/interpreter {:bindings {'d d}} {:effects {'fx/twice `twice 'fx/park `park}})]
     (is (= 42 (v (ev w ctx "(task (fx/twice 21))"))))
     (testing "an effect that suspends resumes the SCI body on its heap"
       (let [t (ev w ctx "(def seen (atom [])) (task (let [x (fx/park d)] (swap! seen conj x) @seen))")]
         (core/deliver! d :delivered)
         (is (= [:delivered] (v t)))))
     (testing "the handler sees the site and with-path's path"
       (ssci/expose-effect! ctx 'fx/where `where)
       (let [[a b c] (v (ev w ctx "(task [(fx/where) (with-path [:a 1] (fx/where)) (fx/where)])"))]
         (is (nil? (:path a)))
         (is (= [:a 1] (:path b)))
         (is (nil? (:path c)) "the path is restored when with-path exits")
         (is (= 3 (count (set (map :site [a b c])))) "each call site has its own site")))
     (testing "only exposed effects are reachable: no SCI name reaches another registered effect"
       (is (nil? (ev w ctx (str "(resolve '" `unexposed ")")))))
     (core/release-world! w))))

(deftest rendezvous-put-from-sci
  (checked
   (let [w (s/vworld)
         mb (core/mailbox w {:capacity 0})
         ctx (s/interpreter {:bindings {'mb mb}})]
     (try
       (let [sender (ev w ctx "(require '[org.replikativ.spindel.core :refer [put!]])
                               (task (put! mb :message))")]
         (is (false? (core/post! mb :bypass)))
         (is (= :message (v (core/with-world w (core/task (core/take! mb))))))
         (is (= true (v sender))))
       (finally (core/release-world! w))))))

(deftest bounded-stream-append-from-sci
  (checked
   (let [w (s/vworld)
         stream (core/stream w {:capacity 1})
         head (core/position stream)
         ctx (s/interpreter {:bindings {'stream stream}})]
     (try
       (is (= :accepted (core/offer! stream :first)))
       (let [tail (core/position stream)
             writer (ev w ctx "(require '[org.replikativ.spindel.core :refer [append!]])
                               (task (append! stream :second))")]
         (is (= :full (core/offer! stream :bypass)))
         (is (= :first (first (v head))))
         (is (true? (v writer)))
         (is (= :second (first (v (core/with-world w (core/task (core/await tail))))))))
       (finally (core/release-world! w))))))

(deftest mailbox-select-from-sci
  (checked
   (let [w (s/vworld)
         a (core/mailbox w {:capacity 0})
         b (core/mailbox w {:capacity 0})
         ctx (s/interpreter {:bindings {'a a 'b b}})]
     (try
       (let [choice (ev w ctx "(require '[org.replikativ.spindel.core :refer [select!]])
                               (task (select! [[:take a] [:take b]]))")]
         (is (true? (core/post! b :message)))
         (is (= [1 :message] (v choice)))
         (is (false? (core/post! a :loser))))
       (finally (core/release-world! w))))))

(deftest bodies-compiled-before-exposure-do-not-see-the-effect
  ;; R3: the breakpoint is fixed when the body is compiled
  (checked
   (let [w (s/vworld)
         ctx (s/interpreter {:namespaces {'fx {'later (fn [] :plain)}}})
         before (ev w ctx "(defn before [] (task (fx/later)))")]
     (ssci/expose-effect! ctx 'fx/later `later)
     (is (some? before))
     (is (= :plain (v (ev w ctx "(before)"))) "compiled before: a plain call")
     (is (= :effect (v (ev w ctx "(task (fx/later))"))) "compiled after: the effect")
     (is (thrown? Exception (ssci/expose-effect! ctx 'later `later)) "qualified symbols only")
     (core/release-world! w))))

(deftest host-callbacks-run-in-the-interpreter
  ;; offload's f, external's f and its cancel fn, and await-op's op run on
  ;; host threads outside the slice; they see the interpreter's heap
  (checked
   (let [w (s/vworld) ctx (s/interpreter)]
     (ev w ctx "(def counter (atom 0))")
     (is (= 1 (v (ev w ctx "(task (offload (fn [] (swap! counter inc))))"))))
     (is (= 2 (v (ev w ctx "(task (offload (fn [] (swap! counter inc)) {}))"))))
     (is (= 8 (v (ev w ctx "(task (external (fn [complete!] (complete! (+ 5 (swap! counter inc))) nil)))"))))
     (is (= 13 (v (ev w ctx "(task (await-op (fn [ok _] (ok (+ 9 (swap! counter inc))))))"))))
     (testing "external's cancel fn runs when the task is cancelled"
       (let [t (ev w ctx "(def cancelled (atom false))
                          (task (external (fn [_] (fn [] (reset! cancelled true) :joined))))")]
         (Thread/sleep 20)
         (core/cancel-task! t)
         (is (s/wait-until #(true? (ev w ctx "@cancelled"))))))
     (core/release-world! w))))

(deftest group-and-consuming-effects-from-sci
  (checked
   (let [w (s/vworld)
         mb (core/with-world w (core/mailbox))
         ctx (s/interpreter {:bindings {'mb mb}})]
     (is (= [1 2] (v (ev w ctx "(task (await-all [(task 1) (task (sleep 1) 2)]))"))))
     (is (= :fast (v (ev w ctx "(task (await-any [(task (sleep 500) :slow) (task :fast)]))"))))
     ;; Either take can still be waiting to register when the sender runs.
     (let [receiver (ev w ctx "(task [(take! mb) (take! mb)])")
           sender (core/with-world w (core/task [(core/put! mb :a) (core/put! mb :b)]))]
       (is (= [:a :b] (v receiver)))
       (is (= [true true] (v sender))))
     (is (= 5 (v (ev w ctx "(task (savepoint :site 5))"))) "a savepoint without a handler is the identity")
     (core/release-world! w))))

(defn- held-executor
  "An executor that runs nothing until `run-held!`."
  []
  (let [held (atom [])]
    [(reify java.util.concurrent.Executor (execute [_ r] (swap! held conj r)))
     (fn [] (let [[rs] (reset-vals! held [])] (run! #(.run ^Runnable %) rs)))]))

(deftest a-host-callback-runs-where-the-resolver-says-when-it-runs
  ;; offload's f and external's cancel fn resolve their interpreter when they
  ;; are called, as bodies and continuations do: after a staged replacement
  ;; they act on the staged heap, also when the replaced one is retired
  ;; (before, a retired one made the cancel fn throw: the resource never
  ;; joined and the world never completed)
  (doseq [retire? [false true]]
    (testing (str "replaced interpreter retired: " retire?)
      (checked
       (let [w (s/vworld)
             [ex run-held!] (held-executor)
             p (s/interpreter {:bindings {'ex ex}})
             registry (atom {w p})
             _ (ssci/set-resolver! p (fn [world _] (get @registry world)))
             off (ev w p "(def n (atom 0)) (task (offload (fn [] (swap! n inc)) {:pool ex}))")
             ext (ev w p "(def cancelled (atom false))
                          (task (try (external (fn [_] (fn [] (reset! cancelled true) :joined)))
                                     (finally :cleanup)))")
             staged (sci/fork p)]
         (swap! registry assoc w staged)
         (when retire? (sci/retire! p))
         (run-held!)
         (is (= 1 (v off)) "offload's f ran on the staged heap")
         (is (= 1 (sci/eval-string* staged "@n")))
         (core/cancel-task! ext)
         (is (core/cancelled? (try (core/value ext 2000 ::timeout) (catch Exception e e))))
         (is (true? (sci/eval-string* staged "@cancelled")) "the cancel fn ran on the staged heap")
         (when-not retire?
           (is (= [0 false] (sci/eval-string* p "[@n @cancelled]")) "the replaced heap is untouched"))
         (core/release-world! w)
         (is (not= ::timeout (core/await-complete w 2000 ::timeout)) "the cancelled run retired"))))))

(deftest a-refused-host-callback-runs-no-sci-code
  (testing "offload's f and await-op's op fail their effect with ::no-interpreter"
    (checked
     (let [w (s/vworld)
           p (s/interpreter)]
       ;; refuses calls outside a slice (executor threads), answers slices
       (ssci/set-resolver! p (fn [_ ctx] (when (core/in-run?) ctx)))
       (ev w p "(def ran (atom 0))")
       (is (= [:caught ::ssci/no-interpreter]
              (v (ev w p "(task (try (offload (fn [] (swap! ran inc))) (catch Exception e [:caught (:type (ex-data e))])))"))))
       (is (= [:caught ::ssci/no-interpreter]
              (v (ev w p "(task (try (await-op (fn [ok _] (swap! ran inc) (ok 1))) (catch Exception e [:caught (:type (ex-data e))])))"))))
       (is (= 0 (sci/eval-string* p "@ran")) "neither ran SCI code")
       (core/release-world! w))))
  (testing "a refused cancel fn counts as joined"
    (checked
     (let [w (s/vworld)
           p (s/interpreter)
           refuse? (atom false)
           _ (ssci/set-resolver! p (fn [_ ctx] (when-not @refuse? ctx)))
           t (ev w p "(def cancelled (atom false))
                      (task (external (fn [_] (fn [] (reset! cancelled true) nil))))")]
       (reset! refuse? true)
       (core/cancel-task! t)
       (is (some? (try (core/value t 2000 ::timeout) (catch Exception e e))))
       (is (false? (sci/eval-string* p "@cancelled")) "the cancel fn did not run")
       (core/release-world! w)
       (is (not= ::timeout (core/await-complete w 2000 ::timeout)) "the resource joined; the world completed")))))

(deftest an-effects-namespace-is-loaded-first-then-read-only
  ;; the supported order: the namespace's SCI code is loaded, then the effect
  ;; is exposed; afterwards only the host's add-namespace! extends it
  (checked
   (let [w (s/vworld)
         p (s/interpreter)
         refused? (fn [f] (try (f) false
                               (catch Exception e
                                 (boolean (some #(re-find #"read-only" (str (ex-message %)))
                                                (take-while some? (iterate ex-cause e)))))))]
     (ev w p "(ns fx) (defn helper [] :lib) (def state (atom 0)) (in-ns 'user)")
     (ssci/expose-effect! p 'fx/twice `twice)
     (is (= [:lib 1 42] [(ev w p "(fx/helper)") (ev w p "(swap! fx/state inc)") (v (ev w p "(task (fx/twice 21))"))])
         "the library loaded first still works, with the effect")
     (sci/add-namespace! p 'fx {'added (fn [] :added)})
     (is (= :added (ev w p "(fx/added)")) "the host extends it with add-namespace!")
     (is (refused? #(ev w p "(intern 'fx 'later 1)")))
     (is (refused? #(ev w p "(ns fx) (defn helper [] :lib2)")) "no redefinition by evaluated library code")
     (is (refused? #(sci/intern p (sci/find-ns p 'fx) 'later 1)) "nor by sci/intern")
     (is (refused? #(ev w p "(require 'fx :reload)")))
     (ev w p "(in-ns 'user)")
     (core/release-world! w))))
