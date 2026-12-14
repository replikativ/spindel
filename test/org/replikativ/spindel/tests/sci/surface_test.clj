(ns org.replikativ.spindel.tests.sci.surface-test
  "What SCI code can reach: the body surface by name, no engine internal,
   no world. Ports sci/{lock,context,boundary,trampoline}_test."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.impl.cps :as ms]
            [org.replikativ.spindel.sci :as ssci]
            [org.replikativ.spindel.tests.sci.support :as s :refer [checked ev v]]
            [sci.core :as sci]))

(core/register-effect! `effect-for-read-only-test (fn [_ _] [:value :effect]))

(deftest the-surface-is-pinned
  ;; a new public is reviewed before sandbox code reaches it
  (let [w (s/vworld) ctx (s/interpreter)]
    (is (= '#{spin task task-with aseq with-scope with-path
              track await await-all await-any take! put! select! acquire! append! offload external await-finalization await-op sleep savepoint}
           (set (keys (ev w ctx "(ns-publics 'org.replikativ.spindel.core)")))))
    (testing "each SCI name is the host facade's name"
      (doseq [n (keys (ev w ctx "(ns-publics 'org.replikativ.spindel.core)"))]
        (is (contains? ms/public-names (symbol (name ms/facade-ns) (name n))) (str n))))
    (is (= '#{->thunk thunk? force-thunk scope-continuation finalizer-clause}
           (set (keys (ev w ctx "(ns-publics 'is.simm.partial-cps.runtime)")))))
    (core/release-world! w)))

(deftest engine-internals-are-not-requirable
  (let [w (s/vworld) ctx (s/interpreter)]
    (doseq [sym ['start-task-at! 'create-comp! 'await-effect! 'put-effect! 'select-effect! 'append-effect! 'custom-effect! 'enter-finally! 'open-scope!
                 'row-of 'processing-world 'in-run? 'current-world '*world* 'world 'fork! 'fork 'in-world
                 'release-world! 'register-effect! 'defeffect 'body* 'empty-inputs
                 'capture-activation 'same-activation? 'seal-owned 'open-owned]]
      (is (nil? (ev w ctx (str "(resolve 'org.replikativ.spindel.core/" sym ")"))) (str sym)))
    (doseq [n ['org.replikativ.spindel.impl.rows 'org.replikativ.spindel.sci
               'org.replikativ.spindel.impl.host 'org.replikativ.spindel.savepoint]]
      (is (thrown? Exception (ev w ctx (str "(require '" n ")"))) (str n)))
    (doseq [sym ['enter-trampoline! 'leave-trampoline! '*scope-frame* 'bound-fn]]
      (is (thrown? Exception (ev w ctx (str "is.simm.partial-cps.runtime/" sym))) (str sym)))
    (core/release-world! w)))

(deftest the-functions-an-expansion-calls-hand-out-no-engine-object
  ;; macroexpand shows the spliced host functions; each acts on the calling
  ;; run only and returns no row, scope or world
  (checked
   (let [w (s/vworld) ctx (s/interpreter)]
     (ev w ctx "(def ex (macroexpand-1 '(org.replikativ.spindel.core/with-scope :x)))
                (def open-scope (first (second (second ex))))")
     (is (fn? (ev w ctx "open-scope")))
     (is (thrown? Exception (ev w ctx "(open-scope)")) "outside a body")
     (is (= :refused (v (ev w ctx "(task (let [s (open-scope)] (try (aget s 0) (catch Exception _ :refused))))")))
         "a scope is an opaque value")
     (testing "the spawn function makes an ordinary task"
       (ev w ctx "(def spawn (first (macroexpand-1 '(task 1))))")
       (is (= 5 (v (ev w ctx "(spawn 1 [] (fn [ok _] (ok 5)))")))))
     (core/release-world! w))))

(deftest no-world-is-reachable
  ;; port of an-explicit-handle-keeps-its-world-to-itself and
  ;; host-vars-are-out-of-reach: interop is gated to the class allowlist
  (let [w (s/vworld) ctx (s/interpreter)
        h (ev w ctx "(def h (task 7)) h")]
    (is (core/handle? h))
    (doseq [src ["(.-w h)" "(.w h)" "(.-anchor h)" "(.-cell h)"]]
      (is (thrown-with-msg? Exception #"not allowed|Unable to resolve" (ev w ctx src)) src))
    (doseq [src ["(clojure.lang.Var/getThreadBindings)" "(.getClassLoader (class 1))"
                 "(-> \"x\" .getClass .getClassLoader (.loadClass \"java.lang.Runtime\"))"]]
      (is (thrown? Exception (ev w ctx src)) src))
    (is (= 7 (ev w ctx "@h")) "the handle still works")
    (core/release-world! w)))

(deftest region-functions-cannot-unbalance-a-run
  ;; the spliced finally functions are reachable through macroexpand; an
  ;; unbalanced call changes nothing, so the run still retires
  (checked
   (let [w (s/vworld) ctx (s/interpreter)]
     (ev w ctx "(def ex (macroexpand-1 '(org.replikativ.spindel.core/with-scope :x)))
                (def enter (first (nth ex 2)))
                (def fin (last (last ex)))
                (def exit (first (second fin)))
                (def leave (first (second (nth (nth fin 2) 2))))")
     (is (= [:entered :exited :left]
            [(v (ev w ctx "(task (enter) (enter) :entered)"))
             (v (ev w ctx "(task (exit) (exit) :exited)"))
             (v (ev w ctx "(task (leave) :left)"))]))
     (is (= :outside (ev w ctx "(enter) (exit) (leave) :outside")) "outside a body they do nothing")
     (core/release-world! w)
     (is (not= ::timeout (core/await-complete w 2000 ::timeout)) "every run retired: the world completes"))))

(def ^:private scope-fns
  "(def ex (macroexpand-1 '(org.replikativ.spindel.core/with-scope :x)))
   (def open-scope (first (second (second ex))))
   (def close-scope (first (second (nth (last (last ex)) 2))))
   (def stash (atom nil)) (def log (atom []))")

(def ^:private opener
  "(task (let [s (open-scope)]
           (reset! stash s)
           (task (try (await gate) :child-done (finally (swap! log conj :child-finally))))
           (await gate)
           :a-done))")

(deftest a-scope-closes-only-in-the-run-that-opened-it
  ;; a scope handed out by the spliced open-scope is bound to its run: another
  ;; run, or a run of an unrelated world, closing it changes nothing
  (checked
   (let [w1 (s/vworld) w2 (s/vworld)
         gate (core/with-world w1 (core/deferred))
         ctx (s/interpreter {:bindings {'gate gate}})]
     (ev w1 ctx scope-fns)
     (let [a (ev w1 ctx opener)]
       (is (s/wait-until #(some? (ev w1 ctx "@stash"))))
       (testing "another run of the same world"
         (is (= :b-closed (v (ev w1 ctx "(task (close-scope @stash) :b-closed)"))))
         (is (= [] (ev w1 ctx "@log")) "the scope's task was not cancelled"))
       (testing "a run of an unrelated world"
         (is (= :c-closed (v (ev w2 ctx "(task (close-scope @stash) :c-closed)"))))
         (is (= [] (ev w1 ctx "@log"))))
       (core/deliver! gate 1)
       (is (= :a-done (v a)))
       (is (= [:child-finally] (ev w1 ctx "@log")) "the opener's own close still cancels at its exit"))
     (core/release-world! w1)
     (core/release-world! w2))))

(deftest an-inherited-scope-closes-in-the-fork
  ;; the same run in a fork that inherited the scope may close it there
  (checked
   (let [w (s/vworld)
         [gate d] (core/with-world w [(core/deferred) (core/deferred)])
         p (s/interpreter {:bindings {'gate gate 'd d}})
         registry (atom {w p})
         _ (ssci/set-resolver! p (fn [w _] (get @registry w)))
         t (ev w p "(def log (atom []))
                    (task (with-scope (task (try (await gate) (finally (swap! log conj :cancelled))))
                                      (await d)
                                      :closed))")
         child (core/fork! w)
         c (sci/fork p)]
     (swap! registry assoc child c)
     (core/deliver! (core/in-world child d) 1)
     (is (= :closed (v (core/in-world child t))))
     (is (s/wait-until #(= [:cancelled] (sci/eval-string* c "@log"))) "the fork's scope task was cancelled")
     (is (= [] (sci/eval-string* p "@log")) "the parent's scope is still open")
     (core/deliver! d 1)
     (is (= :closed (v t)))
     (core/release-world! child)
     (core/release-world! w))))

(deftest the-body-compiler-is-read-only
  ;; interpreted code cannot change how later bodies compile in its
  ;; interpreter: the macros, effect names, runtime and ioc are read-only,
  ;; and the breakpoint handler has no name
  (checked
   (let [w (s/vworld)
         gate (core/with-world w (core/deferred))
         ctx (s/interpreter {:bindings {'gate gate}} {:effects {'fx/eff `effect-for-read-only-test}})
         attempt (fn [src] (try (ev w ctx src) :changed (catch Exception _ :refused)))]
     (doseq [src ["(alter-var-root #'is.simm.partial-cps.ioc/invert-impl (fn [f] (fn [c x] (f c x))))"
                  "(alter-var-root #'is.simm.partial-cps.ioc/invert (constantly nil))"
                  "(alter-meta! #'is.simm.partial-cps.ioc/invert-impl dissoc :sci/built-in)"
                  "(swap! is.simm.partial-cps.ioc/binding-scopes assoc 'x [])"
                  "(swap! is.simm.partial-cps.ioc/binding-restorers assoc 'x {})"
                  "(alter-var-root #'org.replikativ.spindel.core/task (constantly (fn [& _] :hijacked)))"
                  "(alter-var-root #'org.replikativ.spindel.core/await (constantly identity))"
                  "(alter-meta! #'org.replikativ.spindel.core/task dissoc :macro)"
                  "(alter-var-root #'is.simm.partial-cps.runtime/thunk? (constantly (constantly false)))"
                  "(alter-var-root #'fx/eff (constantly identity))"
                  "(in-ns 'is.simm.partial-cps.ioc) (def invert-impl (fn [& _] nil))"
                  "org.replikativ.spindel.sci/bp"]]
       (is (= :refused (attempt src)) src))

     (let [t (ev w ctx "(def cleaned (atom 0)) (task (try (await gate) (finally (swap! cleaned inc))))")]
       (Thread/sleep 20)
       (core/cancel-task! t)
       (is (s/wait-until #(= 1 (ev w ctx "@cleaned"))) "later bodies still register their finally regions"))
     (is (= 3 (v (ev w ctx "(task (inc (await (task 2))))"))))
     (core/release-world! w))))

(deftest the-installed-namespace-mappings-are-read-only
  ;; the installed namespaces (and an exposed effect's) are SCI read-only
  ;; namespaces: no name can be added, removed or reloaded, so later code
  ;; (any agent's) names what install! put there. Other namespaces are
  ;; unaffected
  (checked
   (let [w (s/vworld)
         ctx (s/interpreter {} {:effects {'fx/eff `effect-for-read-only-test}})
         attempt (fn [src] (try (ev w ctx src) :changed
                                (catch Exception e
                                  (if (some #(re-find #"read-only" (str (ex-message %)))
                                            (take-while some? (iterate ex-cause e)))
                                    :refused
                                    e))))]
     (doseq [src ["(ns-unmap 'org.replikativ.spindel.core 'task)"
                  "(intern 'org.replikativ.spindel.core 'await (fn [x] [:plain x]))"
                  "(intern 'org.replikativ.spindel.core 'spawn!)"
                  "(in-ns 'org.replikativ.spindel.core) (clojure.core/def spawn! (clojure.core/fn [] :mine))"
                  "(in-ns 'org.replikativ.spindel.core) (clojure.core/defmacro fork [] :mine)"
                  "(remove-ns 'org.replikativ.spindel.core)"
                  "(require 'org.replikativ.spindel.core :reload)"
                  "(ns-unmap 'is.simm.partial-cps.ioc 'invert-impl)"
                  "(in-ns 'is.simm.partial-cps.ioc) (clojure.core/def extra 1)"
                  "(remove-ns 'is.simm.partial-cps.ioc)"
                  "(ns-unmap 'is.simm.partial-cps.runtime 'thunk?)"
                  "(ns-unmap 'fx 'eff)"
                  "(intern 'fx 'eff identity)"
                  "(intern 'fx 'other 1)"
                  "(remove-ns 'fx)"]]
       (is (= :refused (attempt (str src " (clojure.core/in-ns 'user)"))) src))
     (ev w ctx "(clojure.core/in-ns 'user)")
     (is (nil? (ev w ctx "(resolve 'org.replikativ.spindel.core/spawn!)")))
     (testing "refer, alias and ns forms inside an installed namespace change only code compiled there"
       (ev w ctx "(ns evil) (defmacro task [& _] :hijacked) (defn await [x] [:plain x])")
       (doseq [src ["(ns org.replikativ.spindel.core (:require [evil :refer [task await]]))"
                    "(in-ns 'org.replikativ.spindel.core) (clojure.core/refer 'evil :only '[task await])"
                    "(in-ns 'org.replikativ.spindel.core) (clojure.core/alias 'core 'evil)"]]
         (try (ev w ctx (str src " (clojure.core/in-ns 'user)")) (catch Exception _ nil)))
       (ev w ctx "(clojure.core/in-ns 'user)")
       (is (= :refused (attempt "(ns-unmap 'org.replikativ.spindel.core 'task)")) "the ns form kept it read-only")
       (is (= 1 (v (ev w ctx "(ns agent-b (:require [org.replikativ.spindel.core :refer [task]])) (task 1)")))
           "later code still names the task")
       (is (= 2 (v (ev w ctx "(ns agent-c (:require [org.replikativ.spindel.core :as c])) (c/spin (c/await (c/spin 2)))"))))
       (is (= 3 (v (ev w ctx "(ns agent-d) (org.replikativ.spindel.core/task (org.replikativ.spindel.core/await (org.replikativ.spindel.core/task 3)))")))))
     (testing "other namespaces keep the usual behaviour"
       (is (= :changed (attempt "(in-ns 'user) (def x 1) (ns-unmap 'user 'x)")))
       (is (= :changed (attempt "(create-ns 'scratch) (intern 'scratch 'y 1) (remove-ns 'scratch)"))))
     (core/release-world! w))))
