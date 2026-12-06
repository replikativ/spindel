# Pub/sub

Spindel streams broadcast through shared positions. Each reader holding a position sees every subsequent element from that position. Reading a position returns a value and the next position without advancing any other reader.

## Broadcast a stream

Create a stream with `sp/stream`, capture its current tail with `sp/position`, and pass that position to each reader. Producers call `sp/append!`. Call `sp/close!` to end the stream, or to end it with an error by supplying the error as the second argument. A stream also ends when its owning scope closes.

```clojure
(require '[org.replikativ.spindel.core :as sp])

(let [w (sp/world)]
  (try
    (sp/with-world w
      (let [stream (sp/stream)
            start (sp/position stream)
            a (sp/into [] start)
            b (sp/into [] start)]
        (sp/append! stream :one)
        (sp/append! stream nil)
        (sp/close! stream)
        [(sp/value a) (sp/value b)]))
    (finally (sp/release-world! w))))
;; => [[:one nil] [:one nil]] (JVM)
```

Positions hold the remainder of the chain. Keep a reader's current position and let older positions go when the reader has advanced. Appends do not wait for readers or enforce a buffer size.

## Route by topic

`(pub src topic-fn)` starts an eager router for the source position. It evaluates `topic-fn` once per element and appends the element to the corresponding topic stream if that topic has been subscribed to. With `{:multi? true}` the function returns a collection of topic keys.

`(sub router topic)` returns a deferred of the topic's tail position. Await it before producing any values that must reach the new subscriber. The subscription starts when the router handles the request. The position is a reader's starting point and carries no earlier history.

```clojure
(let [w (sp/world)]
  (try
    (sp/with-world w
      (let [input (sp/stream)
            router (sp/pub (sp/position input) :topic)
            errors (sp/value (sp/sub router :error))]
        (sp/append! input {:topic :info :message "Started"})
        (sp/append! input {:topic :error :message "Failed"})
        (sp/close! input)
        (sp/value (sp/into [] errors))))
    (finally (sp/release-world! w))))
;; => [{:topic :error :message "Failed"}] (JVM)
```

Topic streams end when the source ends or when the router's owner closes. A subscription is a position and any task consuming it. To unsubscribe, stop the consumer and release its position references.

See [Effects](effects.md#async-sequences) for awaiting positions and building pull sequences.
