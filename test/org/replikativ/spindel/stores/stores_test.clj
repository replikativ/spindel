(ns org.replikativ.spindel.stores.stores-test
  "World stores (docs/engine-spec.md §9) on a store in memory: the random programs, the
   mistakes they have to find, and by name what they reach only by chance."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.core :as sp :refer [task world]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.stores :as stores]
            [org.replikativ.spindel.stores.fake-store :as fake]
            [org.replikativ.spindel.stores.mistakes :as mistakes]
            [org.replikativ.spindel.stores.programs :as programs]
            [org.replikativ.spindel.stores.store :as store]))

(use-fixtures :each programs/closing)

(deftest random-programs
  (let [start (rand-int 1000000000)
        {:keys [counts] :as result} (programs/run-programs (concat (range 700) (range start (+ start 700))) 40)]
    (is (nil? (:violation result)) (pr-str (dissoc result :counts)))
    (testing "the programs did something"
      (doseq [k [:written :viewed :forked :registered :refreshed :closed [:threw ::sp/forked] [:threw ::stores/closed]]]
        (is (< 50 (get counts k 0)) (str k))))))

(deftest every-mistake-is-found
  (doseq [k (sort (keys mistakes/mistakes))]
    (is (:violation (mistakes/find-mistake k (range 1000) 40)) (str k))))

;; ---------------------------------------------------------------------------

(defn- value [h] (sp/value h 5000 ::timeout))
(defn- on "The value or the error's type of a task with `body` in `w`." [w body]
  (try (value (sp/with-world w (body))) (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))
(defn- put [x] (fn [h] (swap! h conj x)))
(defn- error-type [f] (try (f) nil (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))

(defn- fixture
  "A root world with the store `s` registered as \"a\"; `at` is called at the store's points."
  ([] (fixture (fn [_])))
  ([at] (fixture at {}))
  ([at options] (let [s (fake/fake-store "a" at) root (world options)] (stores/register! root "a" s) {:s s :root root})))
(defn- seen [w] (stores/view-in w "a" identity))
(defn- as-host "Calls `(f)` on another thread: code that the store runs may not call the layer." [f]
  (let [p (promise)] (doto (Thread. #(deliver p (f))) (.start)) (deref p 5000 ::timeout)))
(defn- until [f] (loop [n 0] (or (f) (when (< n 5000) (Thread/sleep 1) (recur (inc n))))))
(defn- closed? [k] (= {:status :deleted} (stores/await-closed k 5000)))

(deftest a-fork-is-a-value
  (testing "V2: no access to a store, and what one world does the others do not see"
    (let [calls (atom 0) {:keys [s root]} (fixture (fn [_] (swap! calls inc)))
          f (stores/fork! root)
          _ (on f #(task (stores/write "a" (put 1))))
          before @calls
          g (sp/fork! f) h (stores/fork! f)]
      (is (= before @calls))
      (on g #(task (stores/write "a" (put 2))))
      (on h #(task (stores/write "a" (put 3))))
      (is (= [#{} #{1} #{1 2} #{1 3}] (map seen [root f g h])))
      (is (= (stores/versions root) {"a" (get-in @(:state s) [:branches "main"])}) "the canonical branch is as before")
      (let [k (stores/holder root)] (stores/close! root) (is (closed? k)))
      (is (empty? (fake/private-branches s))))))

(deftest one-registration-for-a-sid-and-for-a-branch
  (let [{:keys [s root]} (fixture) other (fake/fake-store "b")]
    (is (= ::stores/taken (error-type #(stores/register! root "a" other))))
    (is (= ::stores/taken (error-type #(stores/register! root "b" s))))
    (stores/register! root "b" other)
    (is (= #{"a" "b"} (set (keys (stores/versions root)))))
    (testing "a branch without a version"
      (let [empty-store (fake/fake-store "c")]
        (swap! (:state empty-store) assoc :branches {})
        (is (= ::stores/no-version (error-type #(stores/register! root "c" empty-store))))))))

(deftest a-missing-version-is-an-error
  (let [{:keys [s root]} (fixture) f (stores/fork! root)]
    (swap! (:state s) assoc :content {})
    (is (= ::stores/version-gone (error-type #(seen f))))
    (is (= ::stores/version-gone (on f #(task (stores/view "a" identity)))))
    (is (= ::stores/version-gone (on f #(task (stores/write "a" (put 1))))))))

(deftest a-write-that-loses-runs-again
  (testing "V4: as often as it may, on the version of the winner"
    (let [{:keys [root]} (fixture) f (stores/fork! root) attempts (atom []) rivals (atom 0)
          rival! #(on f (fn [] (task (stores/write "a" (put [:rival (swap! rivals inc)])))))
          lose (fn [n] (fn [h] (swap! attempts conj @h) (when (<= (count @attempts) n)
                                                          (as-host rival!))
                         (swap! h conj :mine) (count @attempts)))]
      (is (= 3 (on f #(task (stores/write "a" (lose 2) {:contentions 2})))) "the result of the attempt that happened")
      (is (= [#{} #{[:rival 1]} #{[:rival 1] [:rival 2]}] @attempts))
      (is (= #{[:rival 1] [:rival 2] :mine} (seen f)))
      (reset! attempts [])
      (is (= ::stores/contention (on f #(task (stores/write "a" (lose 9) {:contentions 2})))))
      (is (= 3 (count @attempts))))))

(deftest errors-of-the-function
  (let [{:keys [root]} (fixture) f (stores/fork! root)]
    (doseq [type [::mine ::sp/forked]]
      (let [calls (atom 0) fail! (fn [h] (swap! h conj :lost) (swap! calls inc) (throw (ex-info "mine" {:type type})))]
        (is (= type (on f #(task (stores/write "a" fail!)))))
        (is (= type (on f #(task (stores/view "a" (fn [_] (swap! calls inc) (throw (ex-info "mine" {:type type}))))))))
        (is (= 2 @calls) "V5: once each")))
    (is (= #{} (seen f)))
    (testing "V6: calls of the layer inside"
      (doseq [[name call] {:holder #(stores/holder f) :versions #(stores/versions f) :view-in #(stores/view-in f "a" identity)
                           :fork! #(stores/fork! f) :close! #(stores/close! f) :retry! #(stores/retry!) :status #(stores/status)
                           :refresh! #(stores/refresh! root) :register! #(stores/register! root "b" (fake/fake-store "b"))}]
        (is (= ::stores/reentrant (on f #(task (stores/write "a" (fn [_] (call)))))) (str name))
        (is (= ::stores/reentrant (error-type #(stores/view-in f "a" (fn [_] (call))))) (str name))
        (is (= ::stores/host-only (on f #(task (call)))) (str name))))))

(deftest where-stores-can-be-used
  (let [{:keys [root]} (fixture) f (stores/fork! root)]
    (is (= ::stores/root (on root #(task (stores/write "a" (put 1))))))
    (is (= ::stores/task-only (on f #(sp/spin (stores/view "a" identity)))))
    (is (= ::stores/unknown-store (on f #(task (stores/view "z" identity)))))
    (is (= ::stores/not-a-root (error-type #(stores/refresh! f))))
    (is (= ::stores/not-an-anchor (error-type #(stores/close! (sp/fork! f)))))))

(deftest a-fork-during-a-write
  (testing "V5: each world writes for itself"
    (let [started (promise) go (promise) {:keys [s root]} (fixture)
          f (stores/fork! root)
          h (sp/with-world f (task (stores/write "a" (fn [h] (deliver started true) @go (swap! h conj :x) @h))))
          _ (deref started 5000 nil)
          g (sp/fork! f)
          in-g (sp/with-world g (task (let [r (sp/await h)] [r (stores/view "a" identity)])))]
      (deliver go true)
      (is (= #{:x} (value h)))
      (is (= [#{:x} #{:x}] (value in-g)))
      (is (not= (stores/versions f) (stores/versions g)))
      (is (= 2 (count (fake/private-branches s)))))))

(deftest a-cancelled-write-holds-the-deletion
  (testing "V9: until it has ended"
    (let [started (promise) go (promise) {:keys [s root]} (fixture)
          f (stores/fork! root) k (stores/holder f)
          h (sp/with-world f (task (stores/write "a" (fn [h] (deliver started true) @go (swap! h conj 1)))))]
      (deref started 5000 nil)
      (sp/cancel-task! h)
      ;; the world goes on without it
      (is (= (stores/versions root) (stores/versions f)))
      (stores/close! f)
      (is (= {:status :closing :branches 1 :operations [[:write "a"]]} (dissoc (stores/await-closed k 50) :anchor)))
      (is (= 1 (count (fake/private-branches s))))
      (deliver go true)
      (is (closed? k))
      (is (empty? (fake/private-branches s))))))

(deftest what-fails-is-owed
  (testing "V10: actions and removals run once, and again after they failed"
    (let [failing (atom #{:before :remove :after}) done (atom [])
          step (fn [k] (if (@failing k) (do (swap! failing disj k) (throw (ex-info "not now" {}))) (swap! done conj k)))
          {:keys [s root]} (fixture #(when (= :remove %) (step :remove)))
          f (stores/fork! root {:before #(step :before) :after #(step :after)}) k (stores/holder f)]
      (on f #(task (stores/write "a" (put 1))))
      (stores/close! f)
      (doseq [step [:before :remove :after]]
        (is (until #(not= :closing (:status (stores/status k)))))
        (is (= [:failed step] ((juxt :status (comp :step :failure)) (stores/status k))))
        (stores/close! k))
      (is (closed? k))
      (is (= [:before :remove :after] @done))
      (is (empty? (fake/private-branches s))))))

(deftest a-fork-whose-caller-is-interrupted
  (testing "V9: before it is begun it is not made; after that it is, and closed"
    (doseq [begun? [false true]]
      (let [entered (promise) go (promise) busy (promise) free (promise) made (atom false)
            ;; without :inline? the caller never makes the fork on its own thread
            {:keys [root]} (fixture (fn [_]) {:inline? false})
            k (stores/holder root)
            caller (Thread. #(try (stores/fork! root {:init-state (fn [state _] (deliver entered true) @go (reset! made true) state)})
                                  (catch Throwable _)))
            ;; another thread has the world, so it makes the fork, and the caller only waits
            other (future (sp/host-call! root #(do (deliver busy true) @free)))]
        (deref busy 5000 nil)
        (.start caller)
        (is (until #(= Thread$State/WAITING (.getState caller))))
        (when begun? (deliver free true) (is (true? (deref entered 5000 ::timeout))))
        (.interrupt caller) (.join caller 5000)
        (when begun? (is (= 1 (count (:children (stores/status k)))) "known until it is decided"))
        (deliver free true) (deliver go true) @other
        (is (until #(nil? (:children (stores/status k)))) "nothing of it is left")
        (is (= begun? @made))))))

(deftest a-registration-whose-caller-is-interrupted
  (testing "V1, V9: it happened with a holder that is open, or not at all"
    (let [root (world {:inline? false}) busy (promise) free (promise)
          other (atom nil)
          s (fake/fake-store "a" #(when (and (= :head %) (nil? @other))
                                    ;; the world is taken before the commit
                                    (reset! other (as-host (fn [] (future (sp/host-call! root (fn [] (deliver busy true) @free))))))
                                    (deref busy 5000 nil)))
          caller (doto (Thread. #(try (stores/register! root "a" s) (catch Throwable _))) (.start))]
      (is (until #(and (realized? busy) (= Thread$State/WAITING (.getState caller)))))
      (Thread/sleep 20)
      (.interrupt caller) (.join caller 5000)
      (deliver free true) @@other
      (when (empty? (stores/versions root)) (stores/register! root "a" s))
      (is (= #{} (seen root)))
      (is (= 1 (on (stores/fork! root) #(task (stores/write "a" (fn [h] (swap! h conj 1) 1)))))))))

;; What the reviews of 2026-12-29 found (docs/history/world-stores-plan.md)

(defn- owed "The holders below the session's that are not open, by status." []
  (frequencies (remove #{:open} (map :status (vals (:children (stores/status)))))))

(deftest a-first-registration-beside-a-fork
  (testing "V9: a fork that has entries has their holder above it"
    (dotimes [_ 100]
      (let [root (world) s (fake/fake-store "a") start (promise)
            fork (future @start (stores/fork! root)) registration (future @start (stores/register! root "a" s))]
        (deliver start true) @registration
        (when (seq (stores/versions @fork))
          (is (= #{} (seen @fork)))
          (is (= (stores/holder root) (:parent (stores/holder @fork)))))
        (stores/close! root) (sp/release-world! @fork)))))

(deftest an-anchor-that-nobody-keeps
  (testing "V9: it and its branches are known until it is closed"
    (let [root (world) s (fake/fake-store "a") collected (java.lang.ref.WeakReference. (Object.))
          id (let [f (stores/fork! root)]
               (stores/register! f "a" s)
               (on (sp/fork! f) #(task (stores/write "a" (put 1))))
               (:id (stores/holder f)))]
      (is (until #(do (System/gc) (nil? (.get collected)))))
      (is (= {:status :open :branches 1} (dissoc (get-in (stores/status) [:children id]) :anchor)))
      (sp/release-world! root)
      (is (until #(empty? (fake/private-branches s)))))))

(deftest a-failed-construction-is-tried-again
  (testing "V10: nobody has its holder, but the session does"
    (let [root (world) times (atom 0)
          before #(when (= 1 (swap! times inc)) (throw (ex-info "not now" {})))]
      (is (= ::mine (error-type #(stores/fork! root {:before before :init-state (fn [_ _] (throw (ex-info "no" {:type ::mine})))}))))
      (is (until #(= {:failed 1} (owed))))
      (stores/retry!)
      (is (until #(= {} (owed))))
      (is (= 2 @times)))))

(deftest a-fork-that-a-closed-holder-refuses
  (testing "V9: has no holder, and no action runs"
    (let [{:keys [root]} (fixture) f (stores/fork! root) k (stores/holder f) survivor (sp/fork! f {:owner root}) actions (atom 0)]
      (stores/close! f)
      (is (closed? k))
      (is (= ::stores/closed (error-type #(stores/fork! survivor {:before (fn [] (swap! actions inc))}))))
      (is (= ::stores/closed (error-type #(seen survivor))))
      (is (zero? @actions))
      (is (nil? (:children (stores/status (stores/holder root))))))))

(deftest a-fork-whose-caller-fails
  (testing "V9: for whatever reason it stops waiting, the fork is closed"
    (let [{:keys [root]} (fixture) forks (atom []) host-call! engine/host-call!]
      (with-redefs [engine/host-call! (fn [w f] (swap! forks conj (host-call! w f)) (throw (ex-info "no answer" {:type ::mine})))]
        (is (= ::mine (error-type #(stores/fork! root)))))
      (is (= 1 (count @forks)))
      (is (until #(nil? (:children (stores/status (stores/holder root)))))))))

(deftest a-registration-that-commits-after-the-deletion
  (testing "V10: a deleted holder gets no store again"
    (let [{:keys [root]} (fixture) f (stores/fork! root) k (stores/holder f) survivor (sp/fork! f {:owner root})
          reading (promise) read? (promise) busy (promise) free (promise)
          other (fake/fake-store "b" (fn [p] (when (= :head p) (deliver reading true) (deref read? 5000 nil))))
          registration (future (error-type #(stores/register! survivor "b" other)))]
      (is (true? (deref reading 5000 nil)))
      (let [item (future (sp/host-call! survivor #(do (deliver busy true) (deref free 5000 nil))))]
        (is (true? (deref busy 5000 nil)))
        (stores/close! f)
        (deliver read? true)
        (is (closed? k))
        (deliver free true) @item @registration)
      (is (= {} (:stores @(:state k)))))))

(deftest a-refused-registration-changes-nothing
  (testing "V1: also not the store through which an entry is read"
    (let [{:keys [s root]} (fixture) f (stores/fork! root)
          broken (reify store/Store (-identity [_] (store/-identity s)) (-head [_] (store/-head s)) (-view [_ _ _] (throw (ex-info "closed" {:type ::broken}))))]
      (is (= ::stores/taken (error-type #(stores/register! f "a" broken))))
      (is (= ::stores/taken (error-type #(stores/register! f "b" broken))))
      (is (= #{} (seen f))))))

(deftest an-exception-that-names-a-child
  (testing "V9: only the engine's says that there is a fork"
    (let [{:keys [root]} (fixture) other (sp/fork! root)]
      (is (= ::mine (error-type #(stores/fork! root {:init-state (fn [_ _] (throw (ex-info "no" {:type ::mine :child other})))}))))
      (is (until #(nil? (:children (stores/status (stores/holder root)))))))))

(deftest a-start-that-is-refused-with-the-engines-type
  (testing "V5: is not the engine's"
    (let [starts (atom 0) refuse? (atom false) pool (java.util.concurrent.Executors/newCachedThreadPool)
          executor (reify java.util.concurrent.Executor
                     (execute [_ r] (when @refuse? (swap! starts inc) (throw (ex-info "refused" {:type ::sp/forked}))) (.execute pool r)))
          root (world {:executor executor}) _ (stores/register! root "a" (fake/fake-store "a")) f (stores/fork! root)]
      (reset! refuse? true)
      (let [h (sp/with-world f (task (try (stores/write "a" (put 1)) (catch Throwable t (:type (ex-data t))))))]
        (until #(pos? @starts))
        (reset! refuse? false)
        (is (= ::sp/forked (value h)))
        (is (= #{} (seen f))))
      (.shutdown pool))))

(deftest closing-does-not-wait-for-the-world
  (testing "V10: and a world that has completed can still be named"
    (let [{:keys [root]} (fixture) f (stores/fork! root) busy (promise) free (promise)
          other (future (sp/host-call! f #(do (deliver busy true) @free)))]
      (deref busy 5000 nil)
      (let [k (as-host #(stores/close! f))]
        (is (not= ::timeout k))
        (is (= :closing (:status (stores/status k))))
        (deliver free true) @other
        (is (closed? k))
        (is (= k (stores/close! f))))))
  (testing "nor for what the host does when the world has completed"
    (let [{:keys [root]} (fixture) f (stores/fork! root) free (promise)]
      (sp/on-complete f #(deref free 5000 nil))
      (let [k (as-host #(stores/close! f))]
        (is (not= ::timeout k))
        (deliver free true)
        (is (closed? k))))))

(deftest a-refresh-without-a-head
  (testing "V14: changes nothing"
    (let [{:keys [s root]} (fixture) before (stores/versions root)]
      (swap! (:state s) update :branches dissoc "main")
      (is (= ::stores/no-version (error-type #(stores/refresh! root))))
      (is (= before (stores/versions root))))))

(deftest init-state-does-not-reach-the-stores
  (let [{:keys [root]} (fixture) f (stores/fork! root {:init-state (fn [_ _] {:mine 1})})]
    (is (= 1 (sp/get-in-world f [:mine])))
    (is (= (stores/versions root) (stores/versions f)))
    (is (= ::mine (error-type #(stores/fork! root {:init-state (fn [_ _] (throw (ex-info "no" {:type ::mine})))}))))
    (is (until #(= 1 (count (:children (stores/status (stores/holder root)))))))))

(deftest a-refresh-follows-the-canonical-branch
  (let [{:keys [s root]} (fixture) origin (get (stores/versions root) "a")
        entry #(get-in (sp/get-in-world root [::stores/stores]) [:map "a"]) old (entry) f (stores/fork! root)]
    (stores/refresh! root)
    (is (= old (entry)) "V14: nothing new, the same entry")
    (is (= #{} (seen root)))
    ;; another refresh sees more and is faster
    ;; another refresh sees more and is faster than one that has read its head
    (fake/app-write! s 1)
    (let [stale (atom true)
          slow (reify store/Store
                 (-head [_] (let [v (store/-head s)]
                              (when (compare-and-set! stale true false) (as-host #(do (fake/app-write! s 2) (stores/refresh! root))))
                              v)))]
      (with-redefs-fn {#'stores/store-of (fn [_ _] (if @stale slow s))} #(stores/refresh! root)))
    (is (= [#{1 2} #{}] [(seen root) (seen f)]))
    (is (= origin (get-in (entry) [:reg :origin])) "V1")))

(deftest what-a-crash-leaves
  (let [{:keys [s root]} (fixture) f (stores/fork! root) ended (apply str (repeat 32 "a"))]
    (on f #(task (stores/write "a" (put 1))))
    (swap! (:state s) update :branches assoc (str "spindel-" ended "-7") 0 "spindel-notes" 0)
    (is (= #{stores/session ended} (set (keys (stores/leftovers s)))))
    (is (= ::stores/own-session (error-type #(stores/remove-session! s stores/session))))
    (stores/remove-session! s ended)
    (is (= #{stores/session} (set (keys (stores/leftovers s)))))
    (is (contains? (fake/private-branches s) "spindel-notes") "the host's own branch")
    (is (= #{1} (seen f)))))

(deftest fast-store-results-wait-for-physical-join
  ;; Return a result on the start thread, then hold that start open.
  ;; The store continuation may immediately publish a consumable savepoint.
  (let [{:keys [root]} (fixture)
        child (stores/fork! root)]
    (try
      (doseq [kind [:write :view]]
        (let [settled (promise) finish (promise) resumed (promise)]
          (with-redefs-fn
            {#'stores/run-on! (fn [_ run]
                                (run)
                                (deliver settled true)
                                (deref finish 5000 nil))}
            (fn []
              (let [t (sp/with-world child
                        (task
                         (if (= kind :view) (stores/view "a" identity) (stores/write "a" (put 1)))
                         (deliver resumed true)
                         :done))]
                (try
                  (is (true? (deref settled 2000 nil)))
                  (is (nil? (deref resumed 50 nil)))
                  (finally (deliver finish true)))
                (is (= :done (value t))))))))
      (finally
        (is (closed? (stores/close! child)))
        (is (closed? (stores/close! root)))))))
