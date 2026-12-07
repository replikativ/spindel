(ns spindel.ci
  "Entry points for the formal checks, split across parallel CI jobs (.circleci/config.yml).
  With formal-replay (kernel-replay-test, run by cognitect.test-runner with no cache: it loads
  only the model) they check what `clojure -M:test` checks in one JVM.

  - `proofs N`: kernel-checks proof shard N (1 or 2) of the namespaces under src/ and proof/
    (`spindel.sources`: every source file there is one, the aggregator spindel.proof.all
    included). Shard 1 is `shard-1`, shard 2 every other one, so each namespace is in exactly
    one shard. A shard loads the namespaces its own ones require first, from the proof cache
    when one is set, then its own with no cache, so every tactic script runs in exactly one
    shard. An own namespace loaded before its turn, or one that hits the cache, fails it.
  - `tests ARGS`: loads spindel.proof.all from the proof cache, then runs cognitect.test-runner
    with ARGS and no cache, so the tests' own theorems are proved as written.

  The proof cache (`ansatz.proof-cache`, set by `ANSATZ_PROOF_CACHE`) holds proof terms built
  by earlier runs. The kernel checks a cached term against its statement as it elaborates now,
  so the cache can never admit a theorem the kernel rejects. A stale entry is a miss, and the
  tactics run."
  (:require [ansatz.proof-cache :as pc]
            [cognitect.test-runner :as runner]
            [spindel.sources :as sources]))

(def shard-1
  "The namespaces of proof shard 1, balanced by measured load time (2026-12-07): each shard
   checks about half of the tactic work, plus what its namespaces require, from the cache."
  '[spindel.proof.cleanup spindel.proof.completion.drained spindel.proof.completion.quiet
    spindel.proof.completion.released spindel.proof.completion.savepoint-owner
    spindel.proof.completion.stable spindel.proof.inv.acyclic spindel.proof.inv.comp-facts
    spindel.proof.inv.i1-owners spindel.proof.inv.i1-scopes spindel.proof.inv.i10
    spindel.proof.inv.i10-task spindel.proof.inv.i11 spindel.proof.inv.i15
    spindel.proof.inv.i15-witness spindel.proof.inv.i8 spindel.proof.inv.i9-res
    spindel.proof.inv.members.await-fill spindel.proof.inv.members.await-wire
    spindel.proof.inv.members.cascade spindel.proof.inv.members.complete
    spindel.proof.inv.members.react spindel.proof.inv.members.step
    spindel.proof.inv.members.track-take spindel.proof.inv.rank spindel.proof.layer2.fork-signal
    spindel.proof.layer2.fork-write spindel.proof.layer2.mvcc spindel.proof.layer2.mvcc-refinement
    spindel.proof.layer2.settlement spindel.proof.layer2.top spindel.proof.progress.casc
    spindel.proof.progress.measures spindel.proof.reach spindel.proof.retain spindel.proof.skip])

(defn- graph
  "Namespace -> the namespaces it requires, for every namespace under src/ and proof/ (the
   aggregator spindel.proof.all included). Throws for a source file that is not a namespace."
  []
  (update-vals (sources/namespaces ["src" "proof"]) :requires))

(defn- load-order
  "The namespaces of `g` that `roots` reach, each after the ones it requires."
  [g roots]
  (let [seen (volatile! #{}) out (volatile! [])]
    (letfn [(visit [n]
              (when (and (contains? g n) (not (@seen n)))
                (vswap! seen conj n)
                (run! visit (sort (g n)))
                (vswap! out conj n)))]
      (run! visit (sort roots)))
    @out))

(defn- proofs [shard]
  (let [g (graph)
        missing (remove g shard-1)
        _ (when (seq missing) (throw (ex-info "shard-1 names namespaces that do not exist" {:missing missing})))
        own (case shard
              "1" (set shard-1)
              "2" (set (remove (set shard-1) (keys g))))
        cache pc/*dir*
        t0 (System/nanoTime)]
    (println "Proof shard" shard ":" (count own) "of" (count g) "namespaces; proof cache:" (or cache "none"))
    (doseq [n (load-order g own)]
      (if (own n)
        (let [hits (:hit @pc/stats 0)]
          ;; loaded before its turn: something the parsed graph misses pulled it in, maybe
          ;; from the cache
          (when (contains? (loaded-libs) n)
            (throw (ex-info "a namespace of this shard was loaded before its turn" {:ns n})))
          (binding [pc/*dir* nil] (require n))
          (when (not= hits (:hit @pc/stats 0))
            (throw (ex-info "a namespace of this shard used the proof cache" {:ns n}))))
        (require n)))
    (println "Proof shard" shard "checked in" (format "%.0f s;" (/ (- (System/nanoTime) t0) 1e9))
             "proof cache" @pc/stats)))

(defn- tests [args]
  (let [t0 (System/nanoTime)]
    (require 'spindel.proof.all)
    (println "Proofs loaded in" (format "%.0f s;" (/ (- (System/nanoTime) t0) 1e9)) "proof cache" @pc/stats))
  (binding [pc/*dir* nil] (apply runner/-main args)))

(defn -main [cmd & args]
  (try
    (case cmd
      "proofs" (proofs (first args))
      "tests" (tests args))
    (finally (shutdown-agents))))
