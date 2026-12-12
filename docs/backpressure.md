# Backpressure

A producer can outrun its consumers. Where should it wait? For a queue of
jobs, count messages waiting for a worker. For a shared stream, count elements beyond
the furthest reader by default or the [slowest subscriber](#let-the-slowest-subscriber-set-the-pace) by request. For a limit that includes jobs already
running, use a [worker](effects.md#bound-work-at-ingress).

| | Mailbox | Push stream |
|---|---|---|
| Who sees a value? | One receiver | Anyone holding the position |
| Write from a task | `(sp/put! m v)` | `(sp/append! s v)` |
| Read in a task | `(sp/take! m)` | `(sp/await p)` |
| What makes room? | Taking a buffered message | Advancing the read prefix for the selected policy |
| `:capacity` | Nonnegative integer, default 0 (rendezvous) | Positive integer, default 32 |

A plain `(sp/mailbox)` needs a matching receiver. A plain `(sp/stream)`
makes each element available immediately and lets 32 unread elements
accumulate. A reader can receive the first element as soon as it arrives.
Use `{:capacity :unbounded}` on either constructor to opt out explicitly.
As with other options, `nil` selects the default.

A waiting producer suspends its task, freeing
the thread. A bounded source can still have many suspended producers.
To slow a loop down, send directly in the loop. Starting a fresh task for
each send lets the loop keep allocating tasks.

## Try it

Run the examples in order in a JVM REPL from the checkout.

```clojure
(require '[org.replikativ.spindel.core :as sp])
(def w (sp/world))
(sp/set-default-world! w)
```

### Give a job to one worker

```clojure
(let [jobs   (sp/mailbox {:capacity 1})
      writer (sp/task
               (sp/put! jobs :a)
               (sp/put! jobs :b))
      reader (sp/task [(sp/take! jobs) (sp/take! jobs)])]
  [@reader @writer])
;; => [[:a :b] true]
```

The second put waits until a take makes room. Waiting senders get their
turn in FIFO order. With `:capacity 0` each put meets a take directly.
A successful put means the mailbox accepted the job. The worker may still
have all its processing ahead of it.

### Choose one mailbox operation

```clojure
(let [in  (sp/mailbox {:capacity 1})
      out (sp/mailbox {:capacity 1})]
  (sp/post! in :job)
  [@(sp/task (sp/select! [[:take in] [:put out :idle]]))
   (sp/offer! out :still-empty)])
;; => [[0 :job] :accepted]
```

Both arms were ready. The first won, so the put never happened.
`select!` returns `[zero-based-index result]`. A take returns its message
(including `nil` or `false`). A put returns a boolean. If no arm is ready,
the task waits. The winning operation and withdrawal of the other arms
are atomic. Input order breaks already-ready ties, so a busy first arm
can starve later arms.

Closing a mailbox refuses pending puts with `false`. Buffered messages
can still be taken. A take from a closed, empty mailbox throws
`::sp/closed`. In a selection, the exception data includes `:arm-index`.
Cancelling a waiting task withdraws its pending operations.

Use `await-any` for competing reads of stream positions. Reading a position
leaves it available to others. Mailbox takes consume messages, so use
`select!` for those, including when mixing puts and takes.

### Let several readers share a stream

```clojure
(let [s      (sp/stream {:capacity 2})
      head   (sp/position s)
      writer (sp/task
               (sp/append! s :a)
               (sp/append! s :b)
               (sp/append! s :c)
               (sp/close! s))
      reader (sp/task (sp/await head))
      [a p]  @reader]
  @writer
  [a @(sp/into [] p) @(sp/into [] head)])
;; => [:a [:b :c] [:a :b :c]]
```

Take the starting position **before** appending. `(sp/position s)` names
the current tail. Waiting on an open tail suspends until a value or close
arrives. A read gives `[value next-position]`, so `[nil next-position]`
is data and `nil` alone means the end.

```mermaid
sequenceDiagram
    participant P as Producer
    participant S as Stream (capacity 2)
    participant R as Reader
    participant L as Later reader
    P->>S: Append A and B
    P->>S: Try to append C
    Note over P,S: Producer suspended
    R->>S: Read head
    S-->>R: A and next position
    S-->>P: C accepted
    L->>S: Read the same head
    S-->>L: A and next position
    Note over S,L: B and C still count
```

By default, the **backlog** is the number of appended elements minus the length of
the prefix reached by the furthest successful read in this world.

| After | Read prefix length | Unread suffix | Producer |
|---|---:|---|---|
| Append A and B | 0 | A B | Buffer full |
| Attempt C | 0 | A B | Waiting |
| Read A and admit C | 1 | B C | Resumed |
| Read A again | 1 | B C | No additional room |
| Read B | 2 | C | One free slot |

There is no separate acknowledgement. Reading a later position counts
everything through that element. Merely obtaining a position changes
nothing. A fork inherits the progress at its cut and advances independently.

A read counts when the engine fills an await slot or queues a host delivery.
The consumer can still be waiting to run. For `await-any` only the winning
slot counts. For `await-all` each filled slot counts immediately, even if
another slot later fails. A derived sequence can itself read ahead, for
example while filtering out elements.

A task's `append!` returns `true` on acceptance or `false` if the stream
closes first. Closing preserves the readable prefix. At its end readers
get `nil` for a normal close or the supplied error for an error close.

### Let the slowest subscriber set the pace

Use `:backpressure :subscribers` when several independent consumers must
keep up. Choose how each reader joins at the current tail.

| Start with | Effect on the producer |
|---|---|
| `(sp/position s)` | A passive reader can fall behind or catch up without changing the pace set by active subscribers. |
| `(sp/subscribe s)` | This reader counts toward the limit until it leaves. Its successor positions share the same subscription. |

```clojure
(let [s (sp/stream {:capacity 1 :backpressure :subscribers})
      preview (sp/position s)
      alice (sp/subscribe s)
      bob (sp/subscribe s)
      first-write (sp/task (sp/append! s :a))
      _ @first-write
      second-write (sp/task (sp/append! s :b))]
  (first @alice)                ; :a, still waiting for Bob
  (sp/unsubscribe! bob)         ; frees the slot
  [@second-write (first @preview) (first @bob)])
;; => [true :a :a]
```

A subscription starts at the tail, skipping any earlier backlog. With no
subscribers the default `:any` rule applies. Joining a full stream can
therefore unblock a writer. Create each subscription before starting the
producer if everyone needs the first element. Sharing one subscription
between tasks counts them as one reader.

A task's enclosing scope retires its subscriptions automatically. From the
host, call `unsubscribe!` on any position in the subscription when finished.
It returns `true` on the first removal and `false` thereafter. Already
published values remain readable up to the point of departure. Closing
the stream ends all subscriptions. Forks inherit membership and progress,
then update each independently.

## Writing from outside a task

With a default mailbox and no waiting taker, `offer!` reports `:full`
when decided immediately. A host `post!` decided in the same situation
returns `false`. Starting the reader later cannot recover that message.
Use a task with `put!` to wait or choose a buffer for the expected burst.

Choose based on what the caller must know. These examples assume a live
world and a valid handle.

| Call | What the caller learns |
|---|---|
| `(sp/offer! target v)` | `:accepted`, `:full`, `:closed` or another refusal. `:busy` means no decision was possible immediately and nothing was queued. |
| `(sp/submit! target v)` | A receipt for **one** attempt when the world processes it. The attempt can still return `:full`. |
| `(sp/post! m v)` or host `(sp/append! s v)` | `true` committed, `false` refused, `nil` submitted with no decision yet. Retrying on `nil` risks duplicates. |

```clojure
(let [m (sp/mailbox {:capacity 1})
      r (sp/submit! m :job)]
  (sp/on-receipt r (fn [outcome failed?]
                     (println (if failed? :error :status) outcome)))
  @r)
```

Dereferencing a receipt **polls** on either host. It returns `:pending`
until decided, then the status, or throws an unexpected error.
`on-receipt` delivers the outcome once. A full mailbox is an ordinary
status with `failed?` false. The receipt follows the original world only.

To wait for space, put the write directly in a `task` body. A call to
`append!` hidden in an ordinary helper function uses the host command
contract, even when the helper was called from a task.

## What stays in memory?

Like holding the head of a lazy sequence, keeping an old position can
retain the entire suffix. A slower reader, a closure capturing the head
or a live fork can keep that history reachable. Capacity limits how far
ahead a producer runs. It imposes no byte limit and does not wait for
every reader to finish.

`sp/reduce`, `sp/transduce` and `sp/into` start consuming on demand.
A running fold can move past consumed input as it advances. Its accumulator,
the reducing function and any other references still matter. Summing a
stream can use a small accumulator, while `(sp/into [] head)` deliberately
keeps every element. Start demand before waiting for a bounded producer
to finish, or each side may end up waiting for the other.

```clojure
(sp/release-world! w)
(sp/set-default-world! nil)
```

See the [source rules](engine-spec.md#bounded-communication) for the exact
commit points and [pub/sub](pubsub.md) for sharing a stream by topic.
