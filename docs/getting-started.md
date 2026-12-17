# Getting started

You'll create a counter, watch a computation follow it, and then fork the
world to change the counter in two branches independently. For one example
that runs unchanged on the JVM and Node, see
[Writing portable spins](portable-spins.md).

Start a JVM REPL with `clojure -M` from a checkout of Spindel and evaluate
the examples in order.

## Set up

```clojure
(ns getting-started
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world! fork! in-world
                     signal spin track observe!]]))

(def parent (world))
(set-default-world! parent)
```

A world holds signals, computations and tasks. Your program has one, so make
it the default: everything you create at top level lands in it. `await` is
Spindel's, so the namespace leaves out `clojure.core/await`.

## A signal and a spin

A signal holds an input. A spin computes a value from inputs and caches it:

```clojure
(def counter (signal 3))
(def doubled (spin (* 2 (:new (track counter)))))

@doubled
;; => 6
```

`track` reads the signal and records that `doubled` depends on it. It
returns an interval: the old and the new value, plus the edits between them
when they are known. `:new` selects the current value. At the JVM REPL,
`@doubled` waits for the result like dereferencing a future. Inside a task
or spin use `(await doubled)` so the computation can suspend.

The handles `counter` and `doubled` remember their world, so you can use them
anywhere afterwards.

## Keep the result under observation

`@doubled` asks once. `observe!` keeps asking: the spin stays live, and the
callback receives each new result.

```clojure
(let [results (atom [])
      both    (promise)
      stop!   (observe! doubled
                        (fn [v error?]
                          (let [rs (swap! results conj (if error? [:error v] v))]
                            (when (= 2 (count rs)) (deliver both rs)))))]
  (try
    (reset! counter 4)
    (deref both 5000 :timeout)
    (finally (stop!))))
;; => [6 8]
```

The first callback gets the current result. The write invalidates the cached
result; because the observation keeps the spin in demand, it recomputes and
the callback receives `8`. When writes come faster than delivery, an
observer gets the newest result rather than every intermediate one.

Use `reset!` on a signal to set its value, or `swap!` to update it from its
current value. `reset!` returns the supplied value, even when the write is
queued. Use `sp/write!` when you need the [command status](api-reference.md#computation-and-synchronization).

`stop!` ends the observation. The `doubled` handle stays valid, and the next
`@doubled` asks again.

## Fork the world

A fork is a copy of the world that continues on its own. `in-world` gives you
the child's copy of a handle:

```clojure
(let [child (fork! parent)]
  (try
    (let [child-counter (in-world child counter)
          child-doubled (in-world child doubled)]
      (reset! counter 5)
      (let [at-fork @child-doubled]
        (reset! child-counter 7)
        [@doubled at-fork @child-doubled]))
    (finally (release-world! child))))
;; => [10 8 14]
```

The child starts from the counter's value at the fork, `4`. Its first read of
`child-doubled` sees that value even though the parent has already written
`5`. Writing `7` in the child changes only the child's result. Releasing the
child ends everything it still runs.

When you are done, release the parent too:

```clojure
(release-world! parent)
(set-default-world! nil)
```

`on-complete` tells you when a world's shutdown and cleanup have finished.

## In ClojureScript

ClojureScript cannot block on `@doubled`. Ask for a result with `value-async`.
Its callback takes the value and an error flag, like `observe!`'s:

```clojure
(ns counter-demo
  (:require [org.replikativ.spindel.core
             :refer [world set-default-world! release-world!
                     signal spin track value-async]]))

(def w (world))
(set-default-world! w)

(let [counter (signal 3)
      doubled (spin (* 2 (:new (track counter))))]
  (value-async doubled
               (fn [v error?]
                 (if error? (js/console.error v) (println v))
                 (release-world! w))))
;; prints 6
```

Call the function returned by `value-async` to withdraw the request. For continuing
updates, `observe!` works the same way on both hosts.

## Compile with Clojurific

[Clojurific](https://github.com/WhimsicalCode/clojurific) compiles
ClojureScript to native ES modules. It replaces the ClojureScript compiler,
so select it with an alias that overrides `org.clojure/clojurescript`:

```clojure
;; no-check: deps.edn alias
:clojurific {:extra-deps {com.whimsical/clojurific {:mvn/version "0.12.16"}}
             :override-deps {org.clojure/clojurescript
                             {:git/url "https://github.com/WhimsicalCode/clojurific"
                              :git/sha "74aa340e084ea4ef2cdca543277d7ac74970bbbc"
                              :deps/root "no-clojurescript"}}
             :jvm-opts ["-Xss32m"]}
```

Build an entry namespace and run the module it writes:

```sh
clojure -M:clojurific -m cljf.esm build '{:main app.main :output-dir "out"}'
node out/app/main.js
```

Spindel's ClojureScript test suite passes under Clojurific 0.12.16 on
Node.js 24, as it does with shadow-cljs.

A ClojureScript `^:async` function, such as the body of a `cljs.test/async`
test, does not suspend at the same points under both compilers. The standard
compiler wraps some expressions in `await`ed functions, so such a body can
continue in a later microtask, after the world callback that started it has
returned. Clojurific runs it to its first explicit `await`. Code that depends
on which world is being processed (`render!` from a world callback, for
example) must not rely on either.

## Try the fork on Jolt

[Jolt](https://github.com/jolt-lang/jolt) runs Clojure on Chez Scheme.
Spindel's port runs the [README example](../README.md) without
a JVM. We tested [Jolt revision d2951b28a](https://github.com/jolt-lang/jolt/commit/d2951b28a)
on Linux with Jolt's patched Chez Scheme 10.4.1. Jolt v0.8.34 predates the
required binding frame and garbage collector fixes.

In a recursive checkout of that Jolt revision, run `make seed` to provision
the patched Chez and build the bootstrap seed. Put that checkout's `bin`
directory on your `PATH`. Then run this from the Spindel repository root.
The `:jolt-test` alias supplies the time and crypto providers.

```sh
jolt -Srepro -A:jolt-test - <<'CLJ'
(ns example
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core
             :refer [world with-world release-world! fork! in-world
                     deferred deliver! task await]]))

(let [w (world)]
  (try
    (with-world w
      (let [input  (deferred)
            result (task (* 2 (await input)))
            child  (fork! w)]
        (try
          (deliver! input 21)
          (deliver! (in-world child input) 10)
          (prn [@result @(in-world child result)])
          (finally (release-world! child)))))
    (finally (release-world! w))))
CLJ
```

Both worlds inherit the waiting task. The two deliveries print `[42 20]`.
See [the port's verification notes](https://github.com/replikativ/spindel/pull/489)
for the test batches and limits of JVM interop.

## Where to go next

- [Concepts](concepts.md) follows the counter through the dependency graph.
- [Effects](effects.md) introduces tasks, `await` and streams.
- [Forking](forking.md) covers fork ownership, merging and savepoints.
- [API reference](api-reference.md) lists every operation.
