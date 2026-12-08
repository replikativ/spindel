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
| `tiptap_demo` | TipTap (ProseMirror) integration via `foreign-node`, an internal demonstration (see below). Spindel manages the parent, TipTap owns the editor subtree; signal feedback loops keep a live HTML preview in sync. |
| `versioned_editor_demo` | Branching document with diff overlay. A single model snapshot drives the keyed document and commit history. |

The `examples.shared.logging-discharge` namespace wraps the real
`browser/make-dom-discharge` and logs every `PDischarge` call into an
atom; the todo and infinite-scroll demos use it to show DOM ops in a
side panel.

**Internal demonstrations.** `foreign-node` (`dom.foreign`) and the
`PDischarge` protocol (`dom.discharge`) are not API: their namespaces are
undocumented and may change without notice. The TipTap demo and the logging
discharge use them to show how the renderer works inside. In an application,
attach a third-party widget to an element with the element `:ref` hook: it
receives the live DOM element once the commit has landed and returns the
cleanup that runs when the element goes away.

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
in `:on-commit`, after the refs are available. In the internal TipTap
demonstration, TipTap owns the children of a `foreign-node` and destroys its
editor in `:on-unmount`.

The demos' reload hooks remove host listeners and watches, unmount the
render controller, and release the world before initializing again.
