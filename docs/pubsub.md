# Pub/sub

Spindel streams broadcast through shared positions. Each reader holding a position sees every subsequent element from that position. Reading a position returns a value and the next position without advancing any other reader.

## Broadcast a stream

Create a stream with `s/stream`, capture its current tail with `s/position`, and pass that position to each reader. Producers call `s/append!`. Call `s/close!` to end the stream, or to end it with an error by supplying the error as the second argument. A stream also ends when its owning scope closes.

```clojure
(require '[org.replikativ.spindel.core :as s]
         '[org.replikativ.spindel.seq :as sq])

(let [w (s/world)]
  (try
    (binding [s/*world* w]
      (let [stream (s/stream)
            start (s/position stream)
            a (sq/into [] start)
            b (sq/into [] start)]
        (s/append! stream :one)
        (s/append! stream nil)
        (s/close! stream)
        [(s/value a) (s/value b)]))
    (finally (s/release-world! w))))
;; => [[:one nil] [:one nil]] (JVM)
```

Positions hold the remainder of the chain. Keep a reader's current position and let older positions go when the reader has advanced. Appends do not wait for readers or enforce a buffer size.

## Route by topic

`(pub src topic-fn)` starts an eager router for the source position. It evaluates `topic-fn` once per element and appends the element to the corresponding topic stream if that topic has been subscribed to. With `{:multi true}` the function returns a collection of topic keys.

`(sub router topic)` returns a deferred of the topic's tail position. Await it before producing any values that must reach the new subscriber. The subscription starts when the router handles the request. The position is a reader's starting point and carries no earlier history.

```clojure
(require '[org.replikativ.spindel.pubsub :as ps])

(let [w (s/world)]
  (try
    (binding [s/*world* w]
      (let [input (s/stream)
            router (ps/pub (s/position input) :topic)
            errors (s/value (ps/sub router :error))]
        (s/append! input {:topic :info :message "Started"})
        (s/append! input {:topic :error :message "Failed"})
        (s/close! input)
        (s/value (sq/into [] errors))))
    (finally (s/release-world! w))))
;; => [{:topic :error :message "Failed"}] (JVM)
```

Topic streams end when the source ends or when the router's owner closes. A subscription is a position and any task consuming it. To unsubscribe, stop the consumer and release its position references.

See [Effects](effects.md#async-sequences) for awaiting positions and building pull sequences.
