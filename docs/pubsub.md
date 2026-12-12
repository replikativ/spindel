# Pub/sub

A Spindel stream is a chain of positions. A position is a value: reading it
gives `[element next-position]`, and reading it again gives the same answer.
So broadcasting needs no fan-out machinery: hand the same position to every
reader, and each reads the whole stream from there at its own pace, without
advancing anyone else's position.

By default a stream allows 32 elements beyond the furthest reader.
Change the limit with `(stream {:capacity n})`. Earlier positions remain readable and can retain history. See
[Backpressure](backpressure.md) for how this differs from a mailbox.

## Set up

```clojure
(ns pubsub
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world!
                     task await stream position append! close! pub sub]]))

(def w (world))
(set-default-world! w)
```

## Broadcast a stream

`(stream)` makes a stream and `(position s)` its current tail. Producers call
`append!`; `(close! s)` ends it, `(close! s error)` ends it with an error. A
stream also ends when the scope that owns it closes.

```clojure
(let [s     (stream)
      start (position s)
      a     (sp/into [] start)
      b     (sp/into [] start)]
  (append! s :one)
  (append! s nil)
  (close! s)
  [@a @b])
;; => [[:one nil] [:one nil]]
```

A nil element is fine: the end of the stream is a nil *read*, not a nil
element.

## Positions are values

Because a position does not move, you can step through it by hand, keep an
old one to read again, or pass it to another body:

```clojure
(let [s     (stream)
      start (position s)]
  (append! s 1)
  (append! s 2)
  (close! s)
  @(task
    (let [[x more] (await start)
          [y _]    (await more)
          [x-again _] (await start)]
      [x y x-again])))
;; => [1 2 1]
```

Two handles of the same position are `=` and hash alike, so positions work as
map keys or in sets.

A position keeps the rest of the chain alive. A reader should hold only its
current position and let older ones go. Appending does not wait for readers
and there is no buffer limit: a reader that falls behind keeps the chain from
its position onward in memory.

In a [fork](forking.md), positions are copied with the world: the parent and
the child read the same elements up to the fork, and each continues with its
own appends.

## Route by topic

`(pub src topic-fn)` starts a router over a source position. It calls
`topic-fn` once per element and appends the element to that topic's stream,
if anyone subscribed to the topic. With `{:multi? true}`, `topic-fn` returns a
collection of topics.

`(sub router topic)` returns a deferred of the topic's tail position. Wait for
it before producing elements the subscriber must see: a subscription starts
when the router handles it and has no earlier history.

```clojure
(let [input  (stream)
      router (pub (position input) :topic)
      errors @(sub router :error)]
  (append! input {:topic :info :message "Started"})
  (append! input {:topic :error :message "Failed"})
  (close! input)
  @(sp/into [] errors))
;; => [{:topic :error, :message "Failed"}]
```

Topic streams end when the source ends or when the router's owner closes. A
subscription is just a position and whatever consumes it: to unsubscribe,
stop the consumer and drop the position.

```clojure
(release-world! w)
(set-default-world! nil)
```

See [Effects](effects.md#async-sequences) for pipelines over positions and
pull sequences.
