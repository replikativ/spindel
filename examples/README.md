# Spindel Examples

The [portable cart](../docs/portable-spins.md) runs one `.cljc` namespace in a JVM or Node REPL.

Five browser demos that exercise Spindel's incremental DOM rendering
end-to-end. Each demo has an HTML page in `public/` and a ClojureScript
namespace in `src/examples/`.

| Demo | What it shows |
| --- | --- |
| `todo_demo` | TODO MVC. A signal holds a vector of todos. `ic/ifilter` selects visible rows and `ifor-each` preserves their keyed identity. |
| `block_editor_demo` | Hierarchical block editor. `:focused` / `:collapsed` / `:hidden` live on each block, so every interaction emits per-block `:update` deltas. `:ref` registers the live DOM element of each row and the commit hook restores keyboard focus. |
| `infinite_scroll_demo` | 10 000-item virtual list with `islice`. Overlapping windows reuse the DOM nodes of rows that stay visible. |
| `tiptap_demo` | TipTap (ProseMirror) integration via `foreign-node`. Spindel manages the parent, TipTap owns the editor subtree; signal feedback loops keep a live HTML preview in sync. |
| `versioned_editor_demo` | Branching document with diff overlay. A single model snapshot drives the keyed document and commit history. |

The `examples.shared.logging-discharge` namespace wraps the real
`browser/make-dom-discharge` and logs every `PDischarge` call into an
atom; the todo and infinite-scroll demos use it to show DOM ops in a
side panel.

## Running

```bash
cd examples
npm install
npx shadow-cljs watch examples
# open http://localhost:8080/
```

`shadow-cljs.edn` defines both a combined `:examples` build and one
per-demo build for standalone use.

## How the demos mount

Each page creates a world, passes its source signals to a root `spin`,
and mounts it with `render/render!`. Browser callbacks update signals
with `reset!` or `swap!`. The root reads signal intervals with `track`
and `iv/get-new`. The versioned editor publishes one snapshot after each
action so the document and history render together.

Use `ifor-each` for rows with stable keys. The versioned editor places
its keyed commit rows alongside a static panel heading. Use `:ref` to
register an element and return its cleanup. The block editor restores focus
in `:on-commit`, after the refs are available. TipTap owns the children
of a `foreign-node` and destroys its editor in `:on-unmount`.

The demos' reload hooks remove host listeners and watches, unmount the
render controller, and release the world before initializing again.

## Multiverse Bench

The timed-gate maze uses the same seeded schedule generator and shortest-path
solver in the browser and JVM. Each future takes a snapshot of the parent
world, edits its own gate signals, and finds a shortest route for that
schedule. A wait costs one turn, and you may enter a gate only at its open
phase. The browser shows a sample of candidate routes and keeps one winner
open for publication.

From `examples/`, compile and serve the demo:

```sh
clojure -M:dev -m shadow.cljs.devtools.cli compile multiverse
python3 -m http.server 8080 --directory public
```

Open [the maze with seed 42](http://localhost:8080/multiverse.html?seed=42).
Click **Try 1,024 futures**, then **Change Gate B** while candidates run.
The candidates keep their snapshot. **Adopt winner** publishes the winner's
signal edits or shows a conflict if the parent also changed an edited gate.
The live count uses world completion callbacks.

For the JVM workload, metrics, and reproduction commands, see [Multiverse Bench](../bench/multiverse/README.md).
