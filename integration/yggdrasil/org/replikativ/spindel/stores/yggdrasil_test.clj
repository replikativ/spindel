(ns org.replikativ.spindel.stores.yggdrasil-test
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [datahike.api :as d]
            [geschichte.repo :as repo]
            [org.replikativ.spindel.core :as sp :refer [task]]
            [org.replikativ.spindel.stores :as stores]
            [org.replikativ.spindel.stores.store :as store]
            [org.replikativ.spindel.stores.yggdrasil :as y]
            [yggdrasil.adapters.datahike :as dh]
            [yggdrasil.adapters.geschichte :as gs]
            [yggdrasil.adapters.git :as git]
            [yggdrasil.convergent.gset :as g]
            [yggdrasil.convergent.lwwr :as reg]
            [yggdrasil.kbridge :as kb]
            [yggdrasil.protocols :as p]
            [yggdrasil.test-support.checkpoints :as fixtures]))

(defn- close! [world]
  (is (= :deleted (:status (stores/await-closed (stores/close! world) 10000)))))

(defn- write-on [world f]
  (sp/value (sp/with-world world (task (stores/write "kb" f))) 10000 ::timeout))

(defn- completed [op]
  (deref op 30000 ::timeout))

(defn- exercise-fixture [{:keys [system opts read-value put expected]}]
  ;; One provider per schedule. Reconfiguring an ephemeral system would
  ;; observe an unrelated history, even with the same native value.
  (let [s (y/world-store system opts)
        root (sp/world)
        publish? (= expected :publish)
        head #(store/-view s (store/-head s) read-value)]
    (try
      (let [base (stores/register! root :records s)
            ref (stores/store-ref root :records)
            report (sp/with-world root (sp/spin (stores/query ref read-value)))
            query #(sp/value (sp/in-world % report) 10000 ::timeout)
            author (stores/fork! root)
            sibling (stores/fork! root)]
        (is (= publish? (boolean (store/-can-publish? s))))
        (is (= "base" (query author) (query sibling)))
        (is (empty? (store/-branches s)))
        (is (= :done (sp/value (sp/with-world author
                                 (task (stores/write ref (fn [w] (put w "edit") :done))))
                               30000 ::timeout)))
        (is (= "edit" (query author)))
        (is (= "base" (query sibling) (query root) (head)))
        (let [child (stores/fork! author)]
          (try (is (= "edit" (query child)))
               (finally (close! child))))
        (let [{:keys [status holder changes]} (completed (stores/retain! (stores/changes author)))]
          (is (= :retained status))
          (try
            (close! author)
            (is (= "edit" (stores/view-change changes :records :after read-value)))
            (is (= :landed (:status (completed (stores/land-in-fork! sibling changes)))))
            (is (= "edit" (query sibling)))
            (is (= "base" (query root) (head)))
            (is (= base (store/-head s)))
            (let [prepared (:records (stores/versions sibling))
                  plan (stores/publication-plan changes [:records])
                  outcome (completed (stores/publish! root changes plan))]
              (if publish?
                (do (is (= :landed (:status outcome)))
                    (is (= [:records] (:published outcome)))
                    (is (= prepared (store/-head s)))
                    (is (= "edit" (head) (stores/view-in root ref read-value))))
                (do (is (= :failed (:status outcome)))
                    (is (= ::stores/unsupported (:type (ex-data (:error outcome)))))
                    (is (= base (store/-head s)))
                    (is (= "base" (head) (stores/view-in root ref read-value))))))
            (finally
              (when holder (close! holder))
              (close! sibling)))))
      (finally (close! root)))
    (is (empty? (store/-branches s)))))

(deftest shared-checkpoint-contract
  (let [profile (if (Boolean/getBoolean "spindel.test.guarded-writer") :guarded :private)]
    (fixtures/exercise profile (fn [{:keys [id] :as fixture}]
                                 (testing (name id) (exercise-fixture fixture))))))

(deftest a-register-is-a-reactive-input-in-every-fork
  (let [root (sp/world)
        mem (y/register! root "kb" (reg/lwwr "reactive" {:init :base}) {:ephemeral true})
        q (sp/with-world root (sp/spin (stores/query mem reg/value)))
        read-value (fn [w] (sp/value (sp/in-world w q) 5000 ::timeout))
        set-value (fn [x] (fn [a] (swap! a reg/set-register x) x))]
    (try
      (is (= :base (read-value root)))
      (let [a (sp/fork! root) b (stores/fork! root)]
        (is (= :a (sp/value (sp/with-world a (task (stores/write mem (set-value :a)))) 5000 ::timeout)))
        (is (= :b (write-on b (set-value :b))))
        (is (= [:base :a :b] (mapv read-value [root a b])))
        (is (= :a (stores/view-in a mem reg/value))))
      (finally (close! root)))))

(deftest nested-cuts
  (let [system (reg/lwwr "register" {:init :base})
        store (y/world-store system {:ephemeral true})
        root (sp/world)
        read-value #(stores/view-in % "kb" reg/value)
        put (fn [x] (fn [a] (swap! a reg/set-register x) x))]
    (stores/register! root "kb" store)
    (try
      (let [parent (stores/fork! root)]
        (is (empty? (stores/leftovers store)))
        (is (= :a (write-on parent (put :a))))
        (let [child (stores/fork! parent)]
          (is (= :b (write-on parent (put :b))))
          (is (= [:base :b :a] (mapv read-value [root parent child])))
          (is (= :c (write-on child (put :c))))
          (is (= [:base :b :c] (mapv read-value [root parent child])))
          (close! child))
        (close! parent))
      (is (empty? (stores/leftovers store)))
      (finally (close! root)))))

(deftest physical-identity-and-collision
  (let [cfg {:store {:backend :memory :id (random-uuid)} :schema-flexibility :read}
        _ (d/create-database cfg)
        conn (d/connect cfg)]
    (try
      (d/transact conn [{:n 1}])
      (let [system (dh/create conn)
            store (y/world-store system)
            native (p/with-checkpoints system)
            root (sp/world)
            base (stores/register! root "kb" store)
            child (stores/fork! root)]
        (try
          (is (= ::stores/taken
                 (try (stores/register! root "same" (y/world-store (gs/create conn)))
                      (catch Exception e (:type (ex-data e))))))
          (p/retain! native "foreign" base)
          (with-redefs-fn {#'stores/branch-name (constantly "foreign")}
            #(is (= ::store/root-exists
                    (try (write-on child (fn [_] (is false "foreign callback ran")))
                         (catch Exception e (:type (ex-data e)))))))
          (is (= :ok (write-on child (fn [c] (d/transact c [{:n 2}]) :ok))))
          (is (= #{1 2} (stores/view-in child "kb" #(set (d/q '[:find [?n ...] :where [_ :n ?n]] %)))))
          (is (= #{1} (set (d/q '[:find [?n ...] :where [_ :n ?n]] @conn))))
          (close! child)
          (is (= #{"foreign"} (p/root-names native)))
          (finally (close! root) (p/release! native ["foreign"]))))
      (finally (d/release conn true) (d/delete-database cfg)))))

(defn- register-store [id]
  (y/world-store (reg/lwwr id {:init :base}) {:ephemeral true}))

(defn- put! [world sid x]
  (let [put (fn [a] (swap! a reg/set-register x) x)]
    (is (= x (sp/value (sp/with-world world (task (stores/write sid put))) 10000 ::timeout)))))

(defn- values-of [world]
  (mapv #(stores/view-in world % reg/value) ["a" "b"]))

(defn- decision [target reviewed]
  (deref (stores/land-in-fork! target reviewed) 10000 ::timeout))

(deftest reviewed-versions-only
  (let [root (sp/world)
        a (register-store "a")
        b (register-store "b")]
    (stores/register! root "a" a)
    (stores/register! root "b" b)
    (let [source (stores/fork! root)
          target (stores/fork! root)
          stale (stores/fork! root)]
      (try
        (put! source "a" :first)
        (let [review (stores/changes source ["b"])]
          (put! source "b" :second)
          (let [all (stores/changes source)]
            (put! source "a" :later)
            (put! stale "b" :local)
            (is (= :conflict (:status (decision stale all))))
            (is (= :conflict (:status (decision stale (stores/select-changes review ["a"])))))
            (is (= [:base :local] (values-of stale)))
            (is (= :landed (:status (decision target all))))
            (is (= :conflict (:status (decision target all))))
            (is (= @all @(stores/changes target)))
            (is (= [:later :second] (values-of source)))
            (close! source)
            (is (= :failed (:status (decision target all))))
            (is (= [:first :second] (values-of target)))
            (is (= [:base :base] (values-of root)))
            (is (= ::stores/root (try (stores/land-in-fork! root all)
                                      (catch Exception e (:type (ex-data e))))))))
        (finally (doseq [w [source target stale root]] (close! w)))))
    (is (every? empty? (map stores/leftovers [a b])))))

(defn- intercept-retention [s before after]
  (reify store/Store
    (-identity [_] (store/-identity s))
    (-head [_] (store/-head s))
    (-view [_ version f] (store/-view s version f))
    (-attempt! [_ root base f] (store/-attempt! s root base f))
    (-remove! [_ roots] (store/-remove! s roots))
    (-branches [_] (store/-branches s))
    store/Retainable
    (-retain! [_ root version]
      (before)
      (let [result (store/-retain! s root version)]
        (after)
        result))))

(deftest landing-races
  (doseq [mode [:close-source :close-target :write-target :fail-after-reservation]]
    (let [root (sp/world)
          entered (promise)
          resume (promise)
          before (fn [] (deliver entered true)
                   (when-not (deref resume 15000 false) (throw (ex-info "Timed out" {}))))
          after #(when (= mode :fail-after-reservation) (throw (ex-info "Injected" {:type ::injected})))
          a (intercept-retention (register-store "a") before after)
          b (register-store "b")]
      (stores/register! root "a" a)
      (stores/register! root "b" b)
      (let [source (stores/fork! root)
            target (stores/fork! root)]
        (try
          (put! source "a" :first)
          (put! source "b" :second)
          (let [outcome (stores/land-in-fork! target (stores/changes source))]
            (is (true? (deref entered 10000 false)))
            (is (= ::waiting (deref outcome 1 ::waiting)))
            (is (= :closing (:status (stores/status (stores/close! source)))))
            (when (= mode :close-target)
              ;; A requested release can still race a commit. Wait for actual
              ;; world completion, while the native operation holds deletion.
              (is (= :closing (:status (stores/status (stores/close! target)))))
              (is (true? (sp/await-complete target 10000 ::timeout))))
            (when (= mode :write-target) (put! target "b" :local))
            (deliver resume true)
            (let [{:keys [status error]} (deref outcome 10000 {})]
              (close! source)
              (case mode
                :close-source (do (is (= :landed status))
                                  (is (= [:first :second] (values-of target))))
                :close-target (do (is (= :failed status))
                                  (is (some? error)))
                :write-target (do (is (= :conflict status))
                                  (is (= [:base :local] (values-of target))))
                :fail-after-reservation (do (is (= :failed status))
                                            (is (= ::injected (:type (ex-data error))))
                                            (is (= [:base :base] (values-of target)))))))
          (finally
            (deliver resume true)
            (doseq [w [source target root]] (close! w)))))
      (is (every? empty? (map stores/leftovers [a b]))))))

(deftest retained-review-has-its-own-lifetime
  (let [root (sp/world)
        a (register-store "a")
        b (register-store "b")]
    (stores/register! root "a" a)
    (stores/register! root "b" b)
    (let [parent (stores/fork! root)]
      (put! parent "a" :inherited)
      (let [source (stores/fork! parent)
            target (stores/fork! parent)]
        (try
          (put! source "a" :chosen)
          (let [borrowed (stores/changes source ["b"])
                pending (stores/retain! borrowed)]
            (stores/close! source)
            (let [{:keys [status changes holder]} (deref pending 10000 {})]
              (is (= :retained status))
              (try
                (close! source)
                (is (= @borrowed @changes))
                (is (= 2 (:branches (stores/status holder))) "the guard is protected too")
                (is (= :inherited (stores/view-change changes "a" :before reg/value)))
                (is (= :chosen (stores/view-change changes "a" :after reg/value)))
                (is (= :landed (:status (decision target changes))))
                (is (= [:chosen :base] (values-of target)))
                (close! target)
                (close! parent)
                (close! root)
                (is (= :inherited (stores/view-change changes "a" :before reg/value)))
                (is (= :chosen (stores/view-change changes "a" :after reg/value)))
                (finally (when holder (close! holder))))
              (is (= ::stores/closed
                     (try (stores/view-change changes "a" :after reg/value)
                          (catch Exception e (:type (ex-data e))))))))
          (finally (doseq [w [source target parent root]] (close! w))))))
    (is (every? empty? (map stores/leftovers [a b])))))

(deftest git-and-geschichte-land-together
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "spindel-landing" (make-array java.nio.file.attribute.FileAttribute 0)))
        cfg {:store {:backend :file :path (str dir "/db") :id (random-uuid)}
             :schema-flexibility :read :commit-graph? true}
        _ (d/create-database cfg)
        conn (d/connect cfg)
        root (sp/world)]
    (try
      (let [system (git/init! (str dir "/git") {:worktrees-dir (str dir "/trees")})
            commit (fn [path text]
                     (spit (io/file path "file") text)
                     (git/checkpoint-git path "add" "file")
                     (git/checkpoint-git path "commit" "-q" "-m" text)
                     :ok)
            put (fn [c text] (repo/write! c "file" (.getBytes ^String text "UTF-8")) :ok)
            _ (git/checkpoint-git (:repo-path system) "config" "gc.auto" "0")
            _ (commit (:repo-path system) "base")
            _ (repo/init! conn)
            _ (put conn "dirty")
            code (y/world-store system)
            files (y/world-store (gs/create conn))
            read-both (fn [w]
                        [(stores/view-in w "kb" (fn [{:keys [dir commit]}] (git/checkpoint-git dir "show" (str commit ":file"))))
                         (stores/view-in w "files" #(String. ^bytes (repo/read (atom %) "file") "UTF-8"))])]
        (stores/register! root "kb" code)
        (stores/register! root "files" files)
        (let [source (stores/fork! root)
              target (stores/fork! root)]
          (try
            (is (= :ok (write-on source #(commit % "committed"))))
            (let [edit #(put % "edited")]
              (is (= :ok (sp/value (sp/with-world source (task (stores/write "files" edit))) 10000 ::timeout))))
            (let [{:keys [status changes holder]} (deref (stores/retain! (stores/changes source)) 10000 {})]
              (is (= :retained status))
              (try
                (close! source)
                (is (= :landed (:status (decision target changes))))
                (finally (when holder (close! holder)))))
            (is (= ["committed" "edited"] (read-both target)))
            (is (= ["base" "dirty"] (read-both root)))
            (is (= "base" (slurp (io/file (:repo-path system) "file"))))
            (finally (close! source) (close! target))))
        (is (every? empty? (map stores/leftovers [code files]))))
      (finally (close! root)
               (d/release conn true)
               (run! io/delete-file (reverse (file-seq dir)))))))

(deftest untouched-forks-never-enter-the-store
  (let [calls (atom [])
        record! #(swap! calls conj %)
        root (sp/world)
        s (register-store "a")
        observed (reify store/Store
                   (-identity [_] (record! :identity) (store/-identity s))
                   (-head [_] (record! :head) (store/-head s))
                   (-view [_ v f] (record! :view) (store/-view s v f))
                   (-attempt! [_ r v f] (record! :write) (store/-attempt! s r v f))
                   (-remove! [_ rs] (record! :release) (store/-remove! s rs))
                   (-branches [_] (record! :inventory) (store/-branches s))
                   store/Retainable
                   (-retain! [_ r v] (record! :retain) (store/-retain! s r v)))]
    (stores/register! root "a" observed)
    (try
      (is (= [:identity :head] @calls))
      (reset! calls [])
      (let [parent (stores/fork! root)]
        (try
          (dotimes [_ 100]
            (let [child (stores/fork! parent)]
              (is (= (stores/versions root) (stores/versions child)))
              (close! child)))
          (finally (close! parent))))
      (is (empty? @calls))
      (finally (close! root)))))

(deftest same-version-does-not-mean-same-entry
  (let [root (sp/world)]
    (stores/register! root "kb" (register-store "kb"))
    (let [a (stores/fork! root)
          b (stores/fork! root)]
      (try
        (is (= :ok (write-on a (constantly :ok))))
        (is (= :ok (write-on b (constantly :ok))))
        (is (= (stores/versions root) (stores/versions a) (stores/versions b)))
        (is (= :conflict (:status (decision b (stores/changes a)))))
        (finally (doseq [w [a b root]] (close! w)))))))

(deftest untouched-durable-forks-do-no-store-io
  (let [root (sp/world)
        store (y/world-store (g/gset "untouched") {:exclusive? true})
        calls (atom [])
        track (fn [op f] (fn [& args] (swap! calls conj op) (apply f args)))]
    (stores/register! root "kb" store)
    (try
      (with-redefs [kb/k-get (track :read kb/k-get)
                    kb/k-assoc (track :write kb/k-assoc)
                    kb/k-update (track :update kb/k-update)
                    kb/k-dissoc (track :delete kb/k-dissoc)]
        (let [parent (stores/fork! root)
              children (vec (repeatedly 32 #(stores/fork! parent)))]
          (is (empty? @calls))
          (run! close! children)
          (is (empty? @calls))
          (is (= #{} (stores/view-in parent "kb" g/elements)))
          (is (= #{:read} (set @calls)))
          (close! parent)))
      (finally (close! root)))))
