# Savepoints

A savepoint stops a task at a named point and hands "the rest of the task" to
a handler. The handler can resume it once with a value, or copy it into new
worlds and resume each copy with a different value. Inference uses this to
branch a particle at a random choice; a search uses it to try alternatives
from the same state; an agent uses it to retry a step. With no handler for its
site, a savepoint simply evaluates to its payload.

## Set up

```clojure
(ns savepoints
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world release-world! in-world task value]]
            [org.replikativ.spindel.savepoint :as savepoint]))

(defn close-session!
  "Closes a session's admission and waits until its child worlds completed."
  [session]
  (let [closed (promise)]
    ((savepoint/close-op session) #(deliver closed [:ok %]) #(deliver closed [:error %]))
    (let [[status error] (deref closed 2000 [:timeout])]
      (case status
        :ok nil
        :error (throw error)
        :timeout (throw (ex-info "session close timed out" {}))))))
```

## Sessions

The `org.replikativ.spindel.savepoint` namespace manages one task and the
worlds that continue it. Open a session on a world you own, give it handlers
by site, then start the task. A handler receives a map with
`:savepoint/site`, `:savepoint/payload`, `:savepoint/address`,
`:savepoint/seq` and `:savepoint/world`; it runs as host code after the task
has published.

This example branches the task at `:choose`, continues the branch with `9`
and the original with its payload `1`:

```clojure
(let [w         (world)
      published (promise)
      session   (savepoint/open! w {:handlers {:choose #(deliver published %)}})]
  (try
    (let [t      (savepoint/start! session
                                   #(task (+ 100 (savepoint/savepoint :choose 1 {:id :choice}))))
          p      (or (deref published 2000 nil) (throw (ex-info "no publication" {})))
          branch (savepoint/fork! p)]
      (try
        (savepoint/resume! branch 9)
        (savepoint/resume! p (:savepoint/payload p))
        [(value t 2000 :timed-out)
         (value (in-world (:savepoint/world branch) t) 2000 :timed-out)]
        (finally (savepoint/dispose! p))))
    (finally
      (try (close-session! session)
           (finally (release-world! w))))))
;; => [101 109]
```

What you can do with a publication:
- `savepoint/fork!` makes a pending copy in a new world. A resumed
  publication stays usable as an anchor until disposed.
- `savepoint/copy!` turns a pending publication into a fixed number of
  instances; the original then does no further work.
- `savepoint/resume!` continues a publication or instance once.
  `savepoint/abandon!` cancels the suspended task, or discards an instance
  that has not run.
- `savepoint/dispose!` drops an anchor, abandoning it first if still pending.
- `savepoint/next-seed!` (`[s w key]`) returns `(derive-seed (seed w) key n)`,
  counting `n` from 0 per world and key, or nil without counting while `w` has
  no seed. `w` must belong to the session's family. `key` is plain data
  (keywords, symbols, strings, booleans, nil, numbers other than NaN, in
  vectors, lists, maps and sets); anything else is refused with
  `:reason :seed-key`. The counts are separate from the seeds the session
  derives for `fork!` and `copy!`, and go when `w` is collected.
- `savepoint/close-op` returns an operation; calling it closes admission and
  resolves once every child world of the session has completed. The caller
  still owns the root world.

Handlers can also subscribe to `savepoint/result-site`,
`savepoint/error-site` and `savepoint/abandoned-site` for the task's result,
error or cancellation.

## Addresses and traces

`(savepoint/savepoint site payload {:id address})` gives the point an
explicit address; the default combines the engine's frame and occurrence key,
prefixed by any `sp/with-path`. Explicit addresses help a trace recognize the
same point after the code moved. Keep them unique within a trace.

`org.replikativ.spindel.trace/run` runs a session under a policy and records
its decisions at each site: `:anchor?` chooses which sites to keep, `:until`
stops at a pending site. `trace/replay` starts an independent run from a kept
anchor and applies a policy from there. Both return operations.
`trace/release!` gives back the kept worlds and anchors; it takes an
optional retained trace for anchors shared with another result. `trace/anchor-id` names an anchor by an opaque value compared
with `=`, holding neither its publication nor its world.

## Inference with Foerster

[Foerster](https://github.com/replikativ/foerster/tree/7bd6cc7622fb5f3aa246bc7897c7c0dae924fd97)
implements sequential Monte Carlo on savepoints. A model draws from a prior
with `sample` and scores a measurement with `observe`. At an observation the
driver copies the more promising particles from their saved continuations
and continues each copy on its own.

This recipe estimates an unknown location from a normal prior and one noisy
reading of 2. Run `clojure` from `dev/scripts/weekly-perf/foerster` in a
Spindel checkout; its [dependency file](../dev/scripts/weekly-perf/foerster/deps.edn)
pins Foerster `7bd6cc7`.

```clojure
(require '[org.replikativ.foerster.dist :as dist]
         '[org.replikativ.foerster.effects :refer [observe sample]]
         '[org.replikativ.foerster.inference.smc :as smc]
         '[org.replikativ.foerster.measure :as measure]
         '[org.replikativ.foerster.random :as random]
         '[org.replikativ.spindel.core :as sp :refer [world with-world release-world! task]])

(defn location-model []
  (task
    (let [location (sample (dist/normal 0 1) :id :location)]
      (observe (dist/normal location 1) 2.0 :id :reading)
      location)))

(random/set-seed! 22)
(let [w (world)
      result (promise)]
  (try
    (with-world w
      ((smc/smc location-model 32 {:resample-threshold 1.0
                                  :resampling :systematic})
       #(deliver result [:ok %])
       #(deliver result [:error %])))
    (let [[status v] (deref result 10000 [:timeout])]
      (case status
        :ok {:particles (count (measure/get-particles v))
             :resampled? (boolean (some :resampled? (:history v)))
             :posterior-mean (:mean (measure/measure-stats v measure/get-value))}
        :error (throw v)
        :timeout (throw (ex-info "SMC timed out" {}))))
    (finally (release-world! w))))
```

With this seed the run returns 32 particles and resamples at the observation.
The estimated posterior mean is about 1.11; the exact one is 1. With only 32
particles, this demonstrates branching and resampling rather than accuracy.

## Engine publications and limits

Without the session layer, `sp/install-handlers!` installs handlers for
`(sp/savepoint site payload)`. A handler receives a publication, an opaque
value whose lookup answers `:site`, `:payload`, `:address` and `:world`.
Continue the original with `sp/resume!` or `sp/abandon!`; branch with
`sp/instantiate` (options `:owner`, `:init-state`) or `sp/consume!` (options
`:owner`, `:init-of`) and `sp/activate!`; finish with `sp/dispose!`. The session
adds addresses, terminal events and ownership of its child worlds.

Savepoints suspend task bodies only. Publishing from a spin, a nested slice
or a `finally` is refused. An anchor keeps an in-process copy of the world and
the continuation. For storage-backed history see
[Historical workspaces](historical-workspaces.md); for the exact rules, the
[engine specification](engine-spec.md).
