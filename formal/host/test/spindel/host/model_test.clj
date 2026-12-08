(ns spindel.host.model-test
  "Exhaustive checks of the host-boundary model: every scenario is clean on
   the current design, and every reintroduced bug is found."
  (:require [clojure.test :refer [deftest is testing]]
            [spindel.host.explore :as x]))

;; r6: a user callback blocks on a reply from B; B's handoff is engine work
;; queued in the same after list behind it
(def sc-lane {:worlds {:A {:exec :V} :B {:exec :V}} :execs {:V :inf}
              :threads {:t1 [[:host :A :i1]]}
              :items {:i1 {:kind :seq :parts [{:kind :cb :script [[:wait [:reply :j]]]}
                                              {:kind :send :to :B :item :j}]}
                      :j {:kind :reply}}
              :budget 4})

;; one thread releases A, one awaits its completion, one registers on-complete
(def sc-complete {:worlds {:A {:exec :V}} :execs {:V :inf}
                  :threads {:t1 [[:release-world :A :r]]
                            :t2 [[:await-complete :A :ra :sa]]
                            :t3 [[:on-complete :A :rb]]}
                  :items {:r {:kind :release} :ra {:kind :reg-complete :sub :sa}
                          :rb {:kind :reg-complete :sub :sb}}
                  :subs {:sa {:kind :engine :script []} :sb {:kind :public :script []}}
                  :budget 4})

;; owner/child: whoever learns that the owner completed finds the child's
;; completion announced
(def sc-own {:worlds {:A {:exec :V :owned [:C] :kids 1} :C {:exec :V :owner :A}} :execs {:V :inf}
             :threads {:t1 [[:release-world :A :r]]
                       :t2 [[:await-complete :A :ra :sa] [:assert-announced :C]]}
             :items {:r {:kind :release} :ra {:kind :reg-complete :sub :sa}}
             :subs {:sa {:kind :engine :script []}}
             :budget 4})

;; callback contract: a blocking value call and another thread's callback
;; that waits for something the caller does after value returns (a contract
;; violation: it may run on the caller)
(def sc-value {:worlds {:A {:exec :V}} :execs {:V :inf}
               :threads {:t1 [[:value :A :v1] [:set-flag :f]]
                         :t2 [[:host :A :c1]]}
               :items {:v1 {:kind :reply} :c1 {:kind :cb :script [[:wait [:flag :f]]]}}
               :budget 4})

;; allowed: the callback waits for engine progress (a reply from B) while
;; t1 is inside a blocking value on A
(def sc-value-ok {:worlds {:A {:exec :V} :B {:exec :V}} :execs {:V :inf}
                  :threads {:t1 [[:value :A :v1]]
                            :t2 [[:host :A :c1]]}
                  :items {:v1 {:kind :reply}
                          :c1 {:kind :seq :parts [{:kind :cb :script [[:wait [:reply :j]]]}
                                                  {:kind :send :to :B :item :j}]}
                          :j {:kind :reply}}
                  :budget 4})

;; two-world items: t1 merges (lo A, hi B) while B's turn issues a host op
;; on A through the held path (a nested entry of A inside B)
(def sc-two {:worlds {:A {:exec :V} :B {:exec :V}} :execs {:V :inf}
             :threads {:t1 [[:two-call :A :m]] :t2 [[:host :B :h]]}
             :items {:m {:kind :two :hi :B :part {:kind :nop}}
                     :h {:kind :host-op :w :A :item :a2} :a2 {:kind :nop}}
             :budget 3})

(defn- kinds [sc] (set (map :kind (:violations (x/explore sc)))))

;; sc-two plus a third thread releasing A, budget 2: too large to exhaust on
;; two or unbounded workers, so it is checked by seeded random walks
(def sc-two-rel (-> sc-two
                    (assoc :budget 2)
                    (assoc-in [:threads :t3] [[:release-world :A :r]])
                    (assoc-in [:items :r] {:kind :release})))

(def ^:private walk-runs
  "Random walks per configuration; the release gate runs the default."
  (parse-long (System/getProperty "spindel.host.walk-runs" "100000")))

(deftest current-design-is-clean
  (doseq [[k sc] {:lane sc-lane :own sc-own :value-ok sc-value-ok :two sc-two
                  :value-no-inline (assoc sc-value :blocking-inline false)
                  :lane-1w (assoc sc-lane :execs {:V 1})}]
    (testing k (is (= #{} (kinds sc))))))

(deftest historical-bugs-are-found
  (testing "r6: one after-gate lane"
    (is (= #{[:deadlock]} (kinds (assoc sc-lane :bugs #{:single-lane})))))
  (testing "#444 as merged: owner acknowledged before the announcement"
    (is (contains? (kinds (assoc sc-own :bugs #{:ack-first})) [[:owner-announced-before-child :A]])))
  (testing "callback contract: a callback waiting for its runner's progress"
    (is (= #{[:deadlock]} (kinds sc-value))))
  (testing "two-world item run in a nested entry"
    (is (= #{[:deadlock]} (kinds (assoc sc-two :bugs #{:no-requeue}))))))

(deftest ^:slow completion
  (is (= #{} (kinds sc-complete)))
  (testing "r10: await-complete's fast path on the complete mark"
    (is (contains? (kinds (assoc sc-complete :bugs #{:fast-on-mark})) [[:completion-seen-before-published :A]])))
  (testing "r12: announcement apart from taking the list"
    (is (= #{[:deadlock]} (kinds (assoc sc-complete :bugs #{:split-announce}))))))

(deftest ^:slow two-world-release-random-walks
  (doseq [n [2 :inf]]
    (testing (str "workers " n)
      (is (= {:runs walk-runs :violations []}
             (x/simulate (assoc sc-two-rel :execs {:V n}) :runs walk-runs :seed 7))))))
