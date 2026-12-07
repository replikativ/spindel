# Savepoints

A savepoint lets a task publish its continuation for a handler to resume, abandon, or replay in another world. The effect evaluates to the value the handler supplies. With no matching handler, it evaluates to its payload.

## Sessions

The `org.replikativ.spindel.savepoint` namespace manages one task and the worlds that continue it. Open a session on a world you own, install site handlers, then start the task. A handler receives a map with `:savepoint/site`, `:savepoint/payload`, `:savepoint/address`, `:savepoint/seq`, and `:savepoint/world`. Handlers run as host code after publication.

This JVM example forks a savepoint, continues the child with a different value, and resumes the original with its payload.

```clojure
(require '[org.replikativ.spindel.core :as sp]
         '[org.replikativ.spindel.savepoint :as savepoint])

(let [w (sp/world)
      published (promise)
      session (savepoint/open! w {:handlers {:choose #(deliver published %)}})]
  (try
    (let [t (savepoint/start! session
                       #(sp/task (+ 100 (savepoint/savepoint :choose 1 {:id :choice}))))
          p (or (deref published 2000 nil)
                (throw (ex-info "Savepoint publication timed out" {})))
          branch (savepoint/fork! p)]
      (try
        (savepoint/resume! branch 9)
        (savepoint/resume! p (:savepoint/payload p))
        [(sp/value t 2000 :timed-out)
         (sp/value (sp/in-world (:savepoint/world branch) t) 2000 :timed-out)]
        (finally (savepoint/dispose! p))))
    (finally
      (try
        (let [closed (promise)]
          ((savepoint/close-op session) #(deliver closed [:ok %]) #(deliver closed [:error %]))
          (let [[status error] (deref closed 2000 [:timeout])]
            (case status
              :ok nil
              :error (throw error)
              :timeout (throw (ex-info "Session close timed out" {})))))
        (finally (sp/release-world! w))))))
;; => [101 109] (JVM)
```

- `savepoint/fork!` creates a pending savepoint in an independent world. A resumed publication remains an anchor until disposed.
- `savepoint/copy!` takes a pending publication and makes a fixed number of instances. Its original computation does no further work.
- `savepoint/resume!` continues the selected publication or instance once. `savepoint/abandon!` cancels the suspended computation or discards an instance that has yet to run.
- `savepoint/dispose!` drops an anchor and abandons it first if still pending.
- `savepoint/next-seed!` (`[s w key]`) returns `(derive-seed (seed w) key n)` with `n` counting 0, 1, 2, … per world and key, or nil without consuming an index while `w` has no seed. `w` must belong to the session's family. `key` is plain data: keywords, symbols, strings, booleans, nil and immutable numbers (not NaN) in Clojure's vectors, lists, maps and sets. It is stored without metadata, so it never keeps a world alive; anything else is refused with `:reason :seed-key`. The counts are separate from the seeds the session derives for `fork!` and `copy!`, and go when `w` is collected. The session itself is opaque.
- `savepoint/close-op` returns a partial-cps operation; making it has no effect. Invoking it closes admission and resolves after all session-owned child worlds complete, including children already being released. The caller still owns the root.

Handlers can subscribe to `savepoint/result-site`, `savepoint/error-site`, and `savepoint/abandoned-site` for terminal events. The payload is the result, error, or cancellation, respectively.

## Addresses and traces

`(savepoint/savepoint site payload {:id address})` supplies an explicit address. The default uses the engine's frame and occurrence key. `sp/with-path` prefixes the address with its path. Explicit addresses are useful when a trace must identify the same program point after code moves. Use unique addresses within each trace.

`org.replikativ.spindel.trace/run` executes a session under a policy and records its site decisions. Supply `:anchor?` to choose which sites to retain or `:until` to stop at a pending site. `trace/replay` starts an independent execution from a retained anchor and applies a policy from there. Both return partial-cps operations. `trace/release!` gives back retained worlds and anchors, with an optional retained trace for anchors shared with another result. `trace/anchor-id` names an anchor by an opaque value compared with `=`; it holds neither the anchor's publication nor its world.

## Infer a latent value with Foerster

Foerster uses savepoint sites to implement sequential Monte Carlo. A model specifies the prior with `sample` and scores the measured value with `observe`. At an observation barrier the SMC driver can copy more promising particle worlds from their saved continuations, then continue each copy independently. The model defines these sites and their addresses while the driver manages the session and its worlds. [Pinned Foerster source](https://github.com/replikativ/foerster/tree/0fd30b7ee2bed0afa803ed47d8300e7ee3798eff)

This JVM recipe estimates an unknown location with a normal prior and one noisy reading of 2. It needs a compatible pair of revisions. The pinned Foerster `0fd30b7` predates the 0.2 API cut: it uses the session names this revision renamed and the `select` namespace it removed. Until a Foerster migrated to the 0.2 API is pinned, run the recipe with Foerster `0fd30b7` against Spindel `5619bee3`, the last `engine-v2` revision before the cut. Run `clojure` from `dev/scripts/weekly-perf/foerster` in a Spindel checkout of that revision. Its dependency file pins Foerster and uses that local checkout. [Benchmark dependencies](../dev/scripts/weekly-perf/foerster/deps.edn)

```clojure
(require '[org.replikativ.foerster.dist :as dist]
         '[org.replikativ.foerster.effects :refer [observe sample]]
         '[org.replikativ.foerster.inference.smc :as smc]
         '[org.replikativ.foerster.measure :as measure]
         '[org.replikativ.foerster.random :as random]
         '[org.replikativ.spindel.core :as sp])

(defn location-model []
  (sp/task
    (let [location (sample (dist/normal 0 1) :id :location)]
      (observe (dist/normal location 1) 2.0 :id :reading)
      location)))

(random/set-seed! 22)
(let [w (sp/world)
      result (promise)]
  (try
    (sp/with-world w
      ((smc/smc location-model 32 {:resample-threshold 1.0
                                  :resampling :systematic})
       #(deliver result [:ok %])
       #(deliver result [:error %])))
    (let [[status value] (deref result 10000 [:timeout])]
      (case status
        :ok {:particles (count (measure/get-particles value))
             :resampled? (boolean (some :resampled? (:history value)))
             :posterior-mean (:mean (measure/measure-stats value measure/get-value))}
        :error (throw value)
        :timeout (throw (ex-info "Foerster SMC timed out" {}))))
    (finally (sp/release-world! w))))
```

With this seed the run returns 32 particles and resamples at the observation. The estimated posterior mean is about 1.11 with 32 particles. The analytic posterior mean is 1. The small particle population makes this a demonstration of branching and resampling.

## Engine publications and limits

For direct management, `sp/install-handlers!` installs handlers for `(sp/savepoint site payload)`. A handler receives a publication, an opaque value whose lookup answers `:site`, `:payload`, `:address` and `:world` only. Use `sp/resume!` or `sp/abandon!` on the original, `sp/instantiate` (options `:owner`, `:init-state`) or `sp/consume!` (options `:owner`, `:init-of`) and `sp/activate!` on a branch, and `sp/dispose!` when finished. The session wrapper adds addresses, terminal events, and ownership of its child worlds.

Handled savepoints suspend task bodies. The engine refuses publishing from a reactive computation, a nested slice, or a finalizer. An anchor retains an in-process world basis and continuation. For storage-backed subsystem history and its separate capture boundary, see [Historical worlds](historical-workspaces.md). For the runtime contract, see [Engine specification](engine-spec.md).
