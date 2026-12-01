;; Readoption in a fork (Z#29, §8.1): oracle log sample 80.
;;
;; 80  root, child: the root's computation tracks a signal and awaits a child computation `a`. A host fork; the
;;     child observes its copy and writes the signal: its rerun readopts the inherited `a`. The copy has no handle
;;     object in the child (handles are per world), so the child's readoption makes one, which takes over the
;;     inherited count: `a` keeps one handle and no `[:handle-new]` item. The child then writes a value at which
;;     the computation no longer creates `a`: T12 releases it, and once the child's handle is collected
;;     (`[:handle-drop a]`) it is removed in the child. The root keeps its own `a`.
;;
;; From the repository root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -Sdeps '{:paths ["src" "test"]}' -M -i formal/test/spindel/core/oracle/gen/samples-fork-readopt.clj
;; Generated logs are registered in oracle_test.clj (`sample-80-fork-readoption`).
(ns samples-fork-readopt
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [spin track await]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [clojure.pprint]))

(def dir "formal/test/spindel/core/oracle/")
(defn dump! [path l]
  (spit path (with-out-str (clojure.pprint/pprint l)))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))

;; 80
(let [acc (atom []) w (vworld acc)
      [s c] (binding [core/*world* w]
              (let [s (core/signal 0)]
                [s (spin (let [v (iv/get-new (track s))]
                           (if (< v 2) (+ v (await (spin 1))) v)))]))]
  (core/observe! c (fn [_ _]))
  (assert (= 1 (core/value c 2000 :timeout)))
  (let [child (core/fork! w)
        cc (core/in-world child c)]
    (core/observe! cc (fn [_ _]))
    (core/write! (core/in-world child s) 1)
    (assert (= 2 (core/value cc 2000 :timeout)))
    (core/write! (core/in-world child s) 2)
    (assert (= 2 (core/value cc 2000 :timeout)))
    (verify/gc-settle! child)
    (core/release-world! child)
    (assert (true? (core/await-complete child 2000 :timeout)) "the child completes")
    (core/release-world! w)
    (assert (true? (core/await-complete w 2000 :timeout)) "the world completes")
    (prn (dump! (str dir "log-sample-80-root.edn") (verify/log w)))
    (prn (dump! (str dir "log-sample-80-child.edn") (verify/log child)))
    (prn :sample 80 :divergences @acc)))
