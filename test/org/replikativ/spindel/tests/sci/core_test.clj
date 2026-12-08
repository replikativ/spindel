(ns org.replikativ.spindel.tests.sci.core-test
  "Bodies written in SCI behave as the host macros' (§7): effects across
   slices, loop/recur across effects, try/catch/finally across suspensions,
   bindings that span effects, cancellation, scopes. Ports
   sci/{await_boundary,trampoline}_test."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check.clojure-test :refer [defspec]]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.sci :as ssci]
            [sci.core :as sci]
            [org.replikativ.spindel.tests.sci.support :as s :refer [checked ev v outcome]]))

(deftest a-task-awaits-across-slices
  (checked
   (let [w (s/vworld) ctx (s/interpreter)]
     (is (= 42 (v (ev w ctx "(task (let [a (task 20) b (spin 22)] (+ (await a) (await b))))"))))
     (is (= [:slept 3] (v (ev w ctx "(task (sleep 2) (let [x (await (task (sleep 1) 3))] [:slept x]))"))))
     (is (= 7 (ev w ctx "@(task 7)")) "a top-level deref is a host wait")
     (core/release-world! w))))

(deftest an-extra-effect-argument-is-refused-at-expansion
  ;; as the host emitters: an argument beyond an effect's arity is not dropped
  (let [w (s/vworld) ctx (s/interpreter)
        refused (fn [src]
                  (try (ev w ctx src) :expanded
                       (catch Exception e
                         (some #(:reason (ex-data %)) (take-while some? (iterate ex-cause e))))))]
    (is (= :effect (refused "(task (await-op (fn [r _] (r 1)) nil {:detach? true}))")))
    (is (= :effect (refused "(task (savepoint :s 1 {:id :x}))")))
    (is (= :effect (refused "(task (offload (fn [] 1) nil :x))")))
    (is (= 1 (v (ev w ctx "(task (offload (fn [] 1)))"))) "the optional map may be omitted")
    (core/release-world! w)))

(deftest loop-recur-across-effects-trampolines
  (checked
   (let [w (s/vworld) ctx (s/interpreter)]
     (is (= 45 (v (ev w ctx "(task (loop [i 0 acc 0] (if (< i 10) (recur (inc i) (+ acc (await (task i)))) acc)))"))))
     (testing "a long loop over settled debtors resumes in place without growing the stack"
       (is (= 20000 (v (ev w ctx "(let [one (task 1)]
                                   (task (loop [i 0 acc 0] (if (< i 20000) (recur (inc i) (+ acc (await one))) acc))))")))))
     (core/release-world! w))))

(deftest a-throw-after-a-suspension-is-caught
  ;; the engine's catch-after-resume rule (catch_resume_test) holds for SCI code
  (checked
   (let [w (s/vworld) ctx (s/interpreter)
         run (fn [src] (v (ev w ctx (str "(defn boom [t] (throw (ex-info (name t) {:tag t}))) " src))))]
     (testing "after a sleep, after an await"
       (is (= [:caught :a] (run "(task (try (sleep 1) (boom :a) (catch Exception e [:caught (:tag (ex-data e))])))")))
       (is (= [:caught :b] (run "(task (try (await (task 1)) (boom :b) (catch Exception e [:caught (:tag (ex-data e))])))"))))
     (testing "a computation"
       (is (= [:caught :c] (run "(spin (try (sleep 1) (boom :c) (catch Exception e [:caught (:tag (ex-data e))])))"))))
     (testing "a throw after the inner region goes to the outer handler"
       (is (= [:outer :e] (run "(task (try (do (try (sleep 1) 1 (catch Exception _ :inner)) (sleep 1) (boom :e))
                                         (catch Exception e [:outer (:tag (ex-data e))])))"))))
     (testing "finally runs once, on return and on throw"
       (is (= [:v 1] (ev w ctx "(def fin (atom 0)) [@(task (try (sleep 1) :v (finally (swap! fin inc)))) @fin]")))
       (is (= [[:failed :f] 1]
              (ev w ctx "(def fin (atom 0))
                         [(try @(task (try (sleep 1) (throw (ex-info \"f\" {:tag :f})) (finally (swap! fin inc))))
                               (catch Exception e [:failed (:tag (ex-data e))]))
                          @fin]"))))
     (core/release-world! w))))

(deftest a-finalizer-may-not-suspend
  ;; B8 holds for SCI code: the try region registered with the run
  (checked
   (let [w (s/vworld) ctx (s/interpreter)
         t (ev w ctx "(task (try 1 (finally (sleep 1))))")]
     (is (= :finalizer (:reason (second (outcome t)))))
     (core/release-world! w))))

(deftest a-binding-spans-effects-on-any-thread
  ;; B10 for SCI bindings: a run starts from its creator's SCI frame; a
  ;; `binding` spanning an effect holds after it, whichever thread resumes
  (checked
   (let [w (s/vworld)
         d (core/with-world w (core/deferred))
         ctx (s/interpreter {:bindings {'d d}})
         _ (ev w ctx "(def ^:dynamic *x* :root)")
         inner (ev w ctx "(task (binding [*x* :inner] (let [a *x*] (await d) [a *x*])))")
         exits (ev w ctx "(binding [*x* :creator] (task (let [a (binding [*x* :inner] (await d) *x*)] [a *x*])))")]
     (Thread/sleep 30)
     (is (= :future @(future (core/deliver! d :go) :future)) "resumed from another thread")
     (is (= [:inner :inner] (v inner)))
     (is (= [:inner :creator] (v exits)) "the binding exits to the creator's frame")
     (is (= :root (ev w ctx "*x*")) "nothing leaks into the interpreter's root")
     (core/release-world! w))))

(deftest cancelling-an-sci-task-runs-its-finalizers
  ;; port of sci-await-registers-and-cancels-in-the-owning-spin
  (checked
   (let [w (s/vworld)
         gate (core/with-world w (core/deferred))
         ctx (s/interpreter {:bindings {'gate gate}})
         t (ev w ctx "(def cleaned (atom [])) (task (try (await gate) (finally (swap! cleaned conj :cleaned))))")]
     (Thread/sleep 20)
     (core/cancel-task! t)
     (is (core/cancelled? (try (core/value t 2000 ::timeout) (catch Exception e e))))
     (is (= [:cleaned] (ev w ctx "@cleaned")) "the SCI finally ran once")
     (testing "the creating run owns its child tasks"
       (let [p (ev w ctx "(def child-cleaned (atom 0))
                          (task (let [c (task (try (await gate) (finally (swap! child-cleaned inc))))]
                                  (await c)))")]
         (Thread/sleep 20)
         (core/cancel-task! p)
         (is (s/wait-until #(= 1 (ev w ctx "@child-cleaned"))) "cancelling the parent cancels the child")))
     (core/release-world! w))))

(deftest with-scope-cancels-what-it-still-owns
  (checked
   (let [w (s/vworld)
         gate (core/with-world w (core/deferred))
         ctx (s/interpreter {:bindings {'gate gate}})]
     (is (= :done (ev w ctx "(def n (atom 0))
                             @(task (with-scope (task (try (await gate) (finally (swap! n inc)))) (sleep 1) :done))")))
     (is (s/wait-until #(= 1 (ev w ctx "@n"))) "the scope's task was cancelled; its finally ran")
     (core/release-world! w))))

(deftest a-computation-reruns-from-sci
  (checked
   (let [w (s/vworld)
         x (core/with-world w (core/signal 1))
         ctx (s/interpreter {:bindings {'x x}})
         c (ev w ctx "(spin (* 2 (:new (track x))))")]
     (is (= 2 (v c)))
     (core/with-world w (core/write! x 5))
     (is (= 10 (v c)))
     (core/release-world! w))))

(deftest an-aseq-from-sci
  (checked
   (let [w (s/vworld) ctx (s/interpreter)]
     (is (= [0 10 20]
            (v (ev w ctx "(let [k 10
                                xs (aseq [[n] [0]] (when (< n 3) (sleep 1) [(* k n) [(inc n)]]))]
                            (task (loop [p xs acc []] (if-let [[x nx] (await p)] (recur nx (conj acc x)) acc))))"))))
     (core/release-world! w))))

(deftest a-fork-local-task-from-sci
  (checked
   (let [w (s/vworld) ctx (s/interpreter)
         t (ev w ctx "(task-with {:fork-local? true} (sleep 1000))")]
     (is (core/fork-local? t))
     (core/release-world! w))))

(defn- compile-error
  "The ex-data (and message) of the cause of evaluating `src` (without the
   prelude) that names a retired spelling, else of the outermost error."
  [w ctx src]
  (try (ssci/eval-string w ctx src) nil
       (catch Exception e
         (let [chain (take-while some? (iterate ex-cause e))
               c (or (some #(when (:retired (ex-data %)) %) chain) e)]
           (assoc (ex-data c) :message (ex-message c))))))

(deftest retired-spellings-fail-with-the-current-name
  (checked
   (let [w (s/vworld)]
     (doseq [[src retired] [["(require '[org.replikativ.spindel.spin.cps :refer [spin]]) (spin (+ 1 2))"
                             'org.replikativ.spindel.spin.cps]
                            ["(require '[org.replikativ.spindel.spin.cps :as cps]) (cps/spin 1)"
                             'org.replikativ.spindel.spin.cps]
                            ["(org.replikativ.spindel.spin.cps/spin 1)" 'org.replikativ.spindel.spin.cps/spin]
                            ["(map org.replikativ.spindel.spin.cps/spin [1])" 'org.replikativ.spindel.spin.cps/spin]]]
       (let [{:keys [type use message] :as e} (compile-error w (s/interpreter) src)]
         (is (= ::ssci/retired type) src)
         (is (= retired (:retired e)) src)
         (is (re-find #"org\.replikativ\.spindel\.core/task" use) src)
         (is (re-find #"org\.replikativ\.spindel\.core/spin" use) src)
         (is (re-find #"is retired; use" message) src)))
     (doseq [src ["(require '[org.replikativ.spindel.effects.await :refer [await]]) (org.replikativ.spindel.core/task (await 1))"
                  "(org.replikativ.spindel.effects.await/await 1)"]]
       (let [{:keys [type use]} (compile-error w (s/interpreter) src)]
         (is (= ::ssci/retired type) src)
         (is (= "org.replikativ.spindel.core/await" use) src)))
     (doseq [[src use] [["(require '[org.replikativ.spindel.v2.core :refer [task]]) (task 1)" "org.replikativ.spindel.core"]
                        ["(org.replikativ.spindel.v2.core/await (org.replikativ.spindel.core/task 1))"
                         "org.replikativ.spindel.core/await"]]]
       (let [e (compile-error w (s/interpreter) src)]
         (is (= ::ssci/retired (:type e)) src)
         (is (= use (:use e)) src)))
     (testing "names in strings and keywords are not code"
       (is (= "org.replikativ.spindel.spin.cps"
              (ssci/eval-string w (s/interpreter) "(str \"org.replikativ.spindel.spin.cps\")")))
       (is (= :org.replikativ.spindel.v2.core/x
              (ssci/eval-string w (s/interpreter) ":org.replikativ.spindel.v2.core/x"))))
     (testing "the current spelling of the same program runs"
       (is (= 42 (v (ev w (s/interpreter) "(task (inc (await (task 41))))")))))
     (core/release-world! w))))

(deftest a-program-naming-a-retired-spelling-does-not-start
  (checked
   (let [w (s/vworld) ran (atom [])
         ctx (s/interpreter {:namespaces {'host {'ran! #(swap! ran conj %)}}} {})]
     (is (= ::ssci/retired
            (:type (compile-error w ctx
                                  (str "(require '[org.replikativ.spindel.core :refer [task]])"
                                       "(host/ran! :first)"
                                       "(def t (task (host/ran! :task)))"
                                       "(org.replikativ.spindel.spin.cps/spin 1)")))))
     (Thread/sleep 50)
     (is (= [] @ran) "no form of the program ran, not even the earlier task")
     (core/release-world! w))))

(defn- retired-data
  "The ::retired ex-data in the cause chain of evaluating `src` directly
   in SCI (no pre-scan), or nil."
  [ctx src]
  (try (sci/eval-string* ctx src) nil
       (catch Exception e
         (some #(when (:retired (ex-data %)) (ex-data %))
               (take-while some? (iterate ex-cause e))))))

(deftest a-require-of-a-retired-namespace-throws-where-it-runs
  ;; embedders that evaluate through SCI directly still meet the retirement
  (checked
   (let [ctx (s/interpreter)]
     (doseq [[src use] [["(require '[org.replikativ.spindel.spin.cps :refer [spin]])" #"core/task"]
                        ["(require '[org.replikativ.spindel.effects.await :as aw])" #"core/await"]
                        ["(require 'org.replikativ.spindel.v2.core)" #"org\.replikativ\.spindel\.core"]
                        ["(org.replikativ.spindel.spin.cps/spin 1)" #"core/spin"]
                        ["(org.replikativ.spindel.v2.core/task 1)" #"org\.replikativ\.spindel\.core/task"]]]
       (let [e (retired-data ctx src)]
         (is (= ::ssci/retired (:type e)) src)
         (is (re-find use (str (:use e))) src))))))

(deftest a-retired-namespace-cannot-be-redefined
  (checked
   (let [ctx (s/interpreter)
         hijack (str "(in-ns (symbol (str \"org.replikativ.spindel.\" \"spin.cps\")))"
                     "(defmacro spin [& body] `(do ~@body))")]
     (is (thrown? Exception (sci/eval-string* ctx hijack)) "no new name in a retired namespace")
     (sci/eval-string* ctx "(in-ns 'user)")
     (is (= ::ssci/retired (:type (retired-data ctx "(require '[org.replikativ.spindel.spin.cps :refer [spin]])")))
         "a later require still refuses")
     (is (= ::ssci/retired (:type (retired-data ctx "(org.replikativ.spindel.spin.cps/spin 1)")))
         "and so does a qualified call"))))

(deftest the-pre-scan-is-conservative-about-reader-forms
  ;; names inside reader conditionals, syntax-quote, metadata and #_ count
  (doseq [src ["#?(:cljs org.replikativ.spindel.spin.cps/spin :clj 1)"
               "`(org.replikativ.spindel.spin.cps/spin 1)"
               "^{:tag org.replikativ.spindel.v2.core/task} []"
               "#_(org.replikativ.spindel.effects.await/await 1) 2"
               "'(org.replikativ.spindel.v2.core/spin)"]]
    (is (= ::ssci/retired (:type (try (ssci/check-retired! src) nil (catch Exception e (ex-data e))))) src)))

(deftest check-retired-is-exported-for-stored-programs
  (is (nil? (ssci/check-retired! "(task (await (task 1)))")))
  (is (= 'org.replikativ.spindel.v2.core/spin
         (:retired (try (ssci/check-retired! "(org.replikativ.spindel.v2.core/spin 1)") nil
                        (catch Exception e (ex-data e)))))))

(deftest old-names-option-is-retired
  (let [e (try (s/interpreter {} {:old-names :task}) nil (catch Exception e (ex-data e)))]
    (is (= {:type ::ssci/invalid-options :retired :old-names} e))))

(deftest an-exception-shaped-like-scis-wrapper-is-not-replaced
  ;; only SCI's own location wrapper is unwrapped; a user exception with the
  ;; same keys reaches the handler and the task's caller as thrown
  (checked
   (let [w (s/vworld) ctx (s/interpreter)
         src "(ex-info \"mine\" {:type :sci/error :sci.impl/callstack (volatile! nil)} (ex-info \"cause\" {}))"]
     (is (= "mine" (v (ev w ctx (str "(task (try (sleep 1) (throw " src ") (catch Exception e (ex-message e))))")))))
     (is (= "mine" (try (v (ev w ctx (str "(task (sleep 1) (throw " src "))")))
                        (catch Exception e (ex-message e)))))
     (core/release-world! w))))

(deftest scis-location-wrapper-never-reaches-the-handler
  ;; resumed inline on the thread that created the context, outside an SCI
  ;; try, SCI wraps a throw with its location; the handler gets the throw
  (checked
   (let [w (s/vworld)
         d (core/with-world w (core/deferred))
         ctx (s/interpreter {:bindings {'d d}})
         t (ev w ctx "(task (try (await d) (throw (ex-info \"x\" {:tag :x})) (catch Exception e (:tag (ex-data e)))))")]
     (core/deliver! d 1)
     (is (= :x (v t)))
     (core/release-world! w))))

(deftest the-pre-scan-handles-long-literals-without-recursion
  ;; the former regex scan recursed once per string character and overflowed
  ;; the stack on an 8 KB literal
  (let [big (apply str (repeat 65536 \a))
        escaped (apply str (repeat 20000 "\\\""))
        comment (apply str (repeat 70000 \b))]
    (is (nil? (ssci/check-retired! (str "(str \"" big "\")\n;" comment "\n(+ 1 2)"))))
    (is (nil? (ssci/check-retired! (str "(str \"" escaped "\")"))))
    (is (= 'org.replikativ.spindel.v2.core/task
           (:retired (try (ssci/check-retired! (str "(str \"" big "\") ;" comment "\n(org.replikativ.spindel.v2.core/task 1)"))
                          nil
                          (catch Exception e (ex-data e)))))
        "a retired name after the long literal and comment is still found")
    (checked
     (let [w (s/vworld)]
       (is (= 65536 (ssci/eval-string w (s/interpreter) (str "(count \"" big "\")"))))
       (core/release-world! w)))))

(defn- scan-ms
  "The fastest of three `check-retired!` runs on `src`, in ms."
  [src]
  (apply min (repeatedly 3 #(let [t0 (System/nanoTime)]
                              (ssci/check-retired! src)
                              (/ (- (System/nanoTime) t0) 1e6)))))

(deftest the-pre-scan-is-linear-on-adversarial-input
  ;; each quote of `x\"` once opened an unclosed string that was rescanned to
  ;; the end: quadratic, seconds at this size (6,000 characters took 63 s
  ;; with a reflective cast). Also a quote followed only by escaped ones and
  ;; many closed strings.
  (doseq [src [(apply str (repeat 50000 "x\\\""))
               (apply str "\"" (repeat 50000 "\\\""))
               (apply str (repeat 50000 "a\"\\"))]]
    (is (< (scan-ms src) 500) (subs src 0 6))))

(deftest the-sci-namespace-loads-without-reflection
  ;; a reflective char cast in the scanner cost ~100x on every character
  (let [src (slurp (io/resource "org/replikativ/spindel/sci.clj"))
        copy 'org.replikativ.spindel.tests.sci.reflection-copy
        err (java.io.StringWriter.)]
    (try
      (binding [*err* err]
        (load-string (str/replace-first src "(ns org.replikativ.spindel.sci" (str "(ns " copy))))
      (finally (remove-ns copy)))
    (is (not (str/includes? (str err) "Reflection warning")) (str err))))

(def ^:private R "org.replikativ.spindel.v2.core/task")

(def ^:private parse-ctx (sci/init {}))

(defn- read-forms
  "`[forms complete?]`: the forms SCI reads from `src` up to its first read
   error (`eval-string` evaluates each form before reading the next), and
   whether it read to the end."
  [src]
  (let [r (sci/reader src)]
    (loop [forms []]
      (let [x (try (sci/parse-next parse-ctx r) (catch Exception _ ::error))]
        (cond (= ::error x) [forms false]
              (= :sci.core/eof x) [forms true]
              :else (recur (conj forms x)))))))

(defn- names-retired?
  "Whether `form` (metadata included) holds a symbol that is a retired
   namespace or names something in one."
  [form]
  (boolean (or (and (symbol? form) (#'ssci/retired-use form))
               (some-> (meta form) names-retired?)
               (and (coll? form) (some names-retired? (if (map? form) (mapcat identity form) form))))))

(defn- rejects? [src]
  (try (ssci/check-retired! src) false
       (catch clojure.lang.ExceptionInfo e (= ::ssci/retired (:type (ex-data e))))))

(def ^:private whitespace
  ["" " " "\n" "\r" "\t" "," "\u000b" "\f" "\u001c" "\u001f" " " " " " " " " "　"])

(def ^:private source-soup
  (gen/fmap #(apply str %)
            (gen/vector (gen/elements (into whitespace
                                            ["a" "x" "/" "." ":" "::" "(" ")" "[" "]" "{" "}" "\"" "\\" ";" "'"
                                             "`" "~" "@" "^" "#" "#_" "#?" "#:" "#!" "%" "1" "-" "+" "_" "?"
                                             "=" "newline" "u0041" " " "\u0085" "😀" "\uD83D"
                                             R "org.replikativ.spindel.v2.core" "org.replikativ.spindel.spin.cps/spin"]))
                        0 40)))

(deftest reader-quirks-do-not-hide-a-retired-name
  ;; the reader takes a namespaced map's namespace up to whitespace or `{`,
  ;; a `#!` in it included; the scanner once read it as a comment and missed
  ;; the map's contents (found by the property below, CI 2026-12-07)
  ;; and SCI reads `#?;)ns/name` as the symbol: the check also walks what
  ;; the reader reads, so such quirks need no mirror in the token scan
  (doseq [src [(str "#:#!{\\\t" R "}") (str "#:#!x{:a " R "}") (str "#:x{:a " R "}") (str "#::{:a " R "}")
               (str "#?;)" R)]]
    (is (some names-retired? (first (read-forms src))) src)
    (is (rejects? src) src))
  (is (not (rejects? "#:a#b{:c 1}"))))

(defspec the-scanner-sees-every-symbol-the-reader-reads 3000
  ;; soundness: a retired symbol anywhere in the forms read before the first
  ;; read error (quoted, as metadata, in a namespaced map) is rejected
  (prop/for-all [src source-soup]
                (or (not (some names-retired? (first (read-forms src))))
                    (rejects? src))))

(def ^:private retired-text
  "Text holding retired names that a string, comment or keyword may contain."
  (gen/fmap #(apply str %)
            (gen/vector (gen/elements (into whitespace [R " " "x\\\"" "\\\\" "\\\"" "😀" "'" "#_"]))
                        1 6)))

(defn- escape
  "`s` as the contents of a string literal."
  [s]
  (-> s (str/replace "\\" "\\\\") (str/replace "\"" "\\\"")))

(def ^:private benign-source
  "Forms with retired names only inside strings, regexes, comments and
   keywords, each after reader whitespace, so none merges into the token
   before it (`x#!...` is one symbol, not a comment)."
  (gen/fmap #(apply str (apply concat %))
            (gen/vector
             (gen/tuple
              (gen/elements (remove empty? whitespace))
              (gen/one-of [(gen/elements ["x" "(" ")" "[" "]" "{" "}" "1" "-2" "x'y" "@x" "\\a" "\\newline" "\\\""
                                          "\\\\" "\\;" "x\\\"" "\\u2028"])
                           (gen/fmap #(str "\"" (escape %) "\"") retired-text)
                           ;; `x\"` is `x` and the character `\"`: the string after it is one
                           (gen/fmap #(str "x\\\"\"" (escape %) "\"") retired-text)
                           (gen/fmap #(str "#\"" (escape %) "\"") retired-text)
                           (gen/fmap #(str ";" (str/replace % #"[\n\r]" "") "\n") retired-text)
                           (gen/fmap #(str "#!" (str/replace % #"[\n\r]" "") "\r") retired-text)
                           (gen/elements [(str ":" R) (str ":x'" R) (str ":" R "'") ":org.replikativ.spindel.v2.core"])]))
             0 30)))

(defspec the-scanner-skips-strings-comments-and-keywords 3000
  ;; no false positive: a source that reads whole and holds no retired
  ;; symbol, its retired names in strings, comments and keywords, passes
  (prop/for-all [src benign-source]
                (let [[forms complete?] (read-forms src)]
                  (or (not complete?) (some names-retired? forms) (not (rejects? src))))))

(deftest the-scanner-splits-as-the-reader-does
  ;; the review's probes (rev398): what the reader reads decides, each case
  ;; also checked against the reader by `names-retired?`
  (let [ws-between #(str "(do" % R ")")]
    (doseq [[src rejected?]
            [[(ws-between " ") true] [(ws-between "\u001c") true] [(ws-between "　") true]
             [(ws-between " ") true] [(ws-between "\u000b") true] [(ws-between "\f") true]
             [(ws-between " ") false] [(ws-between "\u0085") false]
             ;; `x\"` is `x` and the character `\"`, not an unclosed string
             [(str "(do x\\\" " R " \"\")") true]
             [(str "(str x\\\" \"" R "\")") false]
             [(str "(do \\\" " R ")") true] [(str "(do \\; " R ")") true] [(str "(do \\\\ " R ")") true]
             [(str "(do \\newline " R ")") true] [(str "(do \\u0041 " R ")") true]
             [(str "(do #\"a\\\"b\" " R ")") true] [(str "(do #\"a\\\\\" " R ")") true]
             [(str "(" R ")") true] [(str "[" R "]") true] [(str "{" R " 1}") true]
             [(str "@" R) true] [(str "#'" R) true] [(str "^" R " x") true] [(str "^{:t " R "} x") true]
             [(str "`(" R ")") true] [(str "`(~" R ")") true] [(str "`(~@" R ")") true]
             [(str "1'" R) true] [(str R "'") true] [(str "x'" R) false]
             [(str "#:org.replikativ.spindel.v2.core{task 1}") true]
             [(str ":" R) false] [(str ":x'" R) false] [(str "\"" R "\"") false] [(str ";" R) false]
             [(str ";x\r" R) true] [(str "#!" R) false]
             [(str "(require 'org.replikativ.spindel.v2.core)") true]
             [(str "(require '[org.replikativ.spindel.v2.core :as c])") true]
             ;; conservative: discarded, unselected, a namespaced map's
             ;; prefix with keyword keys, a tag
             [(str "#_" R " 1") true] [(str "#?(:cljs " R " :clj 1)") true]
             [(str "#:org.replikativ.spindel.v2.core{:task 1}") true] [(str "#" R " 1") true]]]
      (is (= rejected? (rejects? src)) (pr-str src))
      (is (or (rejects? src) (not (some names-retired? (first (read-forms src))))) (pr-str src)))))
