;; Readoption in a fork (Z#29, §8.1): oracle log sample 80.
;;
;; 80  root, child: the root's computation tracks a signal and awaits a child computation `a`. A host fork; the
;;     child observes its copy and writes the signal: its rerun readopts the inherited `a`. Fork = snapshot: `a`
;;     was inherited at the cut, so the child holds it by the cut (its count projected as 0) and no handle item is
;;     logged for it. The child then writes a value at which the computation no longer creates `a`: Rule R demotes
;;     it to idle and keeps it until the child's T21 (`[:release-world]`), which ends the cut. The root keeps its own `a`.
;;
;; From the repository root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -Sdeps '{:paths ["src" "test"]}' -M -i formal/test/spindel/oracle/gen/samples-fork-readopt.clj
;; Generated logs are registered in oracle_test.clj (`sample-80-fork-readoption`).
(ns samples-fork-readopt
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [spin track await]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l]
  (spit path (verify/recording-edn l))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))

;; 80
(let [acc (atom []) w (vworld acc)
      [s c] (core/with-world w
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
    (gs/expect-item! (verify/log w) :fork-host "80: a host fork of the root")
    (gs/expect! (= 2 (count (gs/entries (verify/log child) :write true))) "80: the child writes the signal twice")
    (gs/expect-item! (verify/log child) :release-world "80: the child is released")
    (gs/expect-agrees! acc "80")
    (prn (dump! (str dir "log-sample-80-root.edn") (verify/log w)))
    (prn (dump! (str dir "log-sample-80-child.edn") (verify/log child)))
    (prn :sample 80 :divergences @acc)))
