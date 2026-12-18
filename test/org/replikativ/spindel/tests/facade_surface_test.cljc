(ns org.replikativ.spindel.tests.facade-surface-test
  "The exact public surface of `sp` on each host: the names that stay public,
   the macros, the JVM-only functions and the names hidden from the facade.
   A change to the surface changes this table."
  (:require #?(:clj  [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as sp]
            #?@(:clj [[org.replikativ.spindel.combinators]
                      [org.replikativ.spindel.impl.engine]
                      [org.replikativ.spindel.savepoint]])))

(def ^:private macros
  '#{with-world spin task task-with aseq for with-scope with-path with-key convey defeffect})

(def ^:private jvm-only
  "Defined on the JVM only, absent from the CLJS facade."
  '#{await-complete await-joined blocking-seq value without-inline-turns})

(def ^:private functions
  '#{;; worlds and lifecycle
     world world? world-id current-world set-default-world! processing-world in-run? fork! merge! seal!
     unseal! sealed? diff descendant? in-world world-ref ref? resolve-ref transfer!
     release-world! close-world! observe-close! world-close-failures idle? complete?
     released? on-complete await-complete host-call! send-world! without-inline-turns
     world-state swap-world! reset-world! get-in-world assoc-in-world! update-in-world!
     ;; sources and handles
     signal write! rerun! swap-deltas! swap-changed! mailbox post! semaphore release-permit!
     permits deferred deliver! atom stream append! offer! submit! on-receipt close! position subscribe unsubscribe! ready? position-id
     handle? value value-async observe! pin! unpin! release! cancel-task! fork-local?
     owned-task? detach! on-joined await-joined
     ;; errors
     cancelled?
     ;; effects
     await await-all await-any track take! put! select! acquire! sleep offload external await-op
     await-finalization fork savepoint on-cancel! can-register-cancel-hook? register-effect!
     ;; savepoint publications
     install-handlers! resume! abandon! instantiate consume! dispose! activate!
     ;; sequences
     from-coll blocking-seq map filter keep mapcat take drop take-while partition-all dedupe reductions
     concat merge latest take-latest reduce into sequence transduce comp cat
     remove drop-while take-nth interpose map-indexed keep-indexed distinct partition-by replace
     partition take-last drop-last interleave cycle first last count some every? group-by
     ;; combinators and pub/sub
     parallel race timer timeout never demand! blocking accumulate attempt absolve
     swap-await! pub sub})

(def ^:private hidden
  "Name -> the namespace that keeps it (^:no-doc there), or nil when removed."
  '{root-scope org.replikativ.spindel.impl.engine
    host! org.replikativ.spindel.impl.engine
    no-inline org.replikativ.spindel.impl.engine
    new-aseq org.replikativ.spindel.impl.engine
    cancelled-ex org.replikativ.spindel.impl.engine
    closed-ex org.replikativ.spindel.impl.engine
    cycle-ex org.replikativ.spindel.impl.engine
    released-ex org.replikativ.spindel.impl.engine
    sealed-ex org.replikativ.spindel.impl.engine
    unborn-ex org.replikativ.spindel.impl.engine
    forked-ex org.replikativ.spindel.impl.engine
    forked-local-ex org.replikativ.spindel.impl.engine
    cleanup-operation org.replikativ.spindel.impl.engine
    debounce org.replikativ.spindel.combinators
    throttle org.replikativ.spindel.combinators
    sample org.replikativ.spindel.combinators
    relieve org.replikativ.spindel.combinators
    discard! nil})

(def ^:private renamed
  "Old name -> [namespace new name]: the old name is gone, no alias."
  '{swap-changed? [org.replikativ.spindel.impl.engine swap-changed!]
    sem-release! [org.replikativ.spindel.impl.engine release-permit!]
    consume [org.replikativ.spindel.impl.engine consume!]
    fork [org.replikativ.spindel.savepoint fork!]
    copy [org.replikativ.spindel.savepoint copy!]
    resume [org.replikativ.spindel.savepoint resume!]
    abandon [org.replikativ.spindel.savepoint abandon!]
    dispose [org.replikativ.spindel.savepoint dispose!]
    close! [org.replikativ.spindel.savepoint close-op]})

(deftest the-table-counts
  (is (= 155 (count functions)))
  (is (= 11 (count macros)))
  (is (= 18 (count hidden)))
  (is (every? functions jvm-only)))

#?(:clj
   (deftest the-jvm-facade-is-exactly-the-table
     (let [publics (ns-publics 'org.replikativ.spindel.core)]
       (is (= 166 (count publics)))
       (is (= (into macros functions) (set (keys publics))))
       (is (= macros (set (keep (fn [[n v]] (when (:macro (meta v)) n)) publics)))))))

#?(:clj (def ^:private this-ns *ns*))

#?(:clj
   (deftest hidden-names-are-not-in-the-facade
     (doseq [[n home] hidden]
       (testing (str n)
         (is (nil? (ns-resolve this-ns (symbol "sp" (name n)))) "unresolvable as sp/x")
         (if home
           (let [v (ns-resolve home n)]
             (is (some? v) "still callable in its namespace")
             (is (:no-doc (meta v)) "^:no-doc on the var"))
           (is (empty? (keep #(ns-resolve % n) '[org.replikativ.spindel.impl.engine
                                                 org.replikativ.spindel.combinators]))
               "removed"))))))

#?(:clj
   (deftest renamed-names-have-no-alias
     (doseq [[old [home new]] renamed]
       (testing (str old " -> " new)
         (when (= 'org.replikativ.spindel.impl.engine home)
           (is (nil? (ns-resolve this-ns (symbol "sp" (name old)))) "unresolvable as sp/x"))
         (is (not (contains? (ns-interns home) old)) "not defined in its namespace")
         (is (some? (ns-resolve home new)) "the new name is")))))

#?(:clj
   (deftest detach-takes-the-task-only
     (is (= '([h]) (:arglists (meta #'sp/detach!))))
     (is (= '([h s]) (:arglists (meta #'org.replikativ.spindel.impl.engine/detach-to!))))
     (is (:no-doc (meta #'org.replikativ.spindel.impl.engine/detach-to!)))
     (is (nil? (ns-resolve this-ns 'sp/detach-to!)) "not in the facade")))

#?(:cljs
   (deftest the-cljs-facade-is-exactly-the-table
     (let [publics (set (keys (ns-publics 'org.replikativ.spindel.core)))]
       (is (= 150 (count publics)))
       (is (= (reduce disj functions jvm-only) publics))
       (is (not (contains? publics 'value)))
       (is (not-any? publics (keys hidden)))
       (is (not-any? publics '[swap-changed? sem-release! consume])))))
