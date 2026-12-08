# Dependency edges when untracked input changes a restarted prefix

**Decided 2026-11-29 for current completion.** A body restart retains prefix dep edges as candidates. A read at the same effect index on the same debtor revisits its edge. T12 unlinks skipped candidates before settling.

**Prior behavior.** A computation reads one of two signals chosen by a host boolean, then reads a trigger. Both reads occur in an open finalizer region, so firing the trigger restarts the body. Change the boolean before writing the trigger. This needs no keys or child creation.

The engine log first records reads of A and the trigger with edges 10 and 11. On restart it creates edge 14 for B and edge 15 for the trigger. In `site-edge!`, the mismatch at the first cursor position unlinks all later input edges, including 11. The model's `site-edge` searches by creditor, effect index and debtor. It creates the edge for B, keeps the edge for A, and can reuse 11 at the second read. The old and new approaches also yield different old values for the trigger interval.

T11 specifies the initial cut and T6/T7 specify reuse when the same debtor appears at the same site. The spec does not say when to remove an *unrevisited* prefix edge or whether its old continuation may enter a later run. That question matters if the old source changes while the restarted body is parked.

One possible rule is to retain prefix edges as candidates, match each read by effect index and debtor, and drop unrevisited candidates at current completion. Until completion, a write to an unrevisited candidate may restart the body but cannot resume through its predecessor's continuation. This needs per-run revisit state, handling for a second interruption and fork, and model checks for I5, I12 and I15. A test should write each of A, B and the trigger both before and after completion.

Keeping the current model would preserve extra dependencies and re-entry points. Specifying the engine's immediate suffix deletion would discard later baselines even if those sites are revisited. Either decision should explicitly describe the old-source write and interval delivered at a later matching site.

The reproducer below runs with a projecting verify hook and a bound world. Vars are from `org.replikativ.spindel.core`. Replaying the resulting log from the empty model world compares both the initial cut and the subsequent reads.

```clojure
(let [a (signal :a) b (signal :b) trigger (signal 0)
      use-a (clojure.core/atom true)
      c (spin (try (track (if (deref use-a) a b))
                   (:new (track trigger))
                   (finally nil)))
      stop (observe! c (fn [_ _]))]
  (try
    (reset! use-a false)
    (write! trigger 1)
    (assert (= 1 (value c 2000 :timeout)))
    (finally (stop))))
```

Strict replay checked all 25 commits with no skips or resynchronizations. Eight commits diverged, starting at commit 17, the first restarted read. Both sides accepted it. Only the model still had edges 10 and 11. At commit 18 the engine allocated edge 15 for the trigger, while the model updated 11. The final value assertion passes on the engine.
