(ns org.replikativ.spindel.testing.modes
  "Runs a test namespace's tests in verify mode (`:verify? true`: registry,
   commit log, hook) and in production mode (no registry, no log, no hook):
   behaviour that only verify mode's registry found once (T21's wind-down
   enumerating it) must hold without it. Worlds made by `core/world`,
   directly or through the savepoint layer, get the mode; forks and
   instances inherit it. Assertions on the log, the registry or a hook run
   under `(verify?)` only."
  (:require [clojure.test :refer [testing]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.impl.engine :as engine]))

(def ^:private mode (atom nil))

(defn verify?
  "False while the production pass of `both-modes` runs."
  []
  (not= :production @mode))

(defn- opts [m o]
  (if (= :production m)
    (dissoc o :verify? :verify-rows? :hook)
    (assoc o :verify? true)))

(defn both-modes
  "An :each fixture: the test once in verify mode, once in production mode."
  [f]
  (let [world core/world]
    (doseq [m [:verify :production]]
      (reset! mode m)
      (try
        ;; the facade's var for the tests' calls, the engine's for the library's
        (with-redefs [core/world (fn ([] (world (opts m {}))) ([o] (world (opts m o))))
                      engine/world (fn ([] (world (opts m {}))) ([o] (world (opts m o))))]
          (testing (str "(" (name m) " mode)") (f)))
        (finally (reset! mode nil))))))
