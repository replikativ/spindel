# Vanished keys on a restart from the body

**Decided 2026-11-29 for current completion.** A body restart releases every surviving prefix creation it did not successfully re-create at T12, before settling. This includes positional creations. Z#83 still transfers a rejected predecessor to adoption.

**Prior behavior.** T11 keeps creations at or before the fired site's effect index in the computation's basis. On a restart from the body, a matching keyed creation can readopt that row. If untracked input causes the body to skip the key, T12 leaves its row in the basis. A rejected predecessor follows T29 and leaves the basis at completion.

Rule R follows a live computation's basis. Each retained row therefore keeps its ordinary engine lifetime, which can include a running task. The kept-key index adds no retention reference of its own. A later cut that moves the row into adoption can release it. On demotion or disposal the computation releases its basis. Cancellation and retirement then follow the usual ownership and cleanup rules.

The number retained can grow without bound for a long-lived observed computation. One creation before a restarting track is sufficient. Give it a new untracked key on every run and keep the trigger at the same site. After N distinct keys the basis holds N rows even though each body creates only one. Revisiting the same key with equal captures reuses its row. The regression test counts the basis through sixteen key changes and again after withdrawing observation.

| Option | Spec and model impact |
| --- | --- |
| Keep existing behavior | T11 and T12 already describe it. A returning key can recover its identity and an absent task can continue running. |
| Release unvisited prefix keys at current completion | Define a per-run set of unvisited prefix creations. Remove readopted identities from it and release its remainder at T12. Specify interrupted runs and fork copies, then change the model and add oracle samples covering release, readoption and task cleanup. |
| Apply the completion rule to positional creations too | The same accounting can cover all kept prefix creations. State explicitly that a skipped positional identity can also cease to exist. |

The measurement is in `distinct-vanished-prefix-keys-release-at-each-completion` in `test/org/replikativ/spindel/tests/keyed_creation_test.clj`.
