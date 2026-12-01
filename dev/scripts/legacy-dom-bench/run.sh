#!/usr/bin/env bash
# Legacy DOM benchmark, pinned to the last tree that still has the legacy
# renderer. The legacy runtime is deleted after this SHA, so the benchmark
# never compiles against the working tree: it extracts the pinned tree with
# `git archive`, compiles src/legacy_dom_bench/paired.cljs (the P11 paired
# harness: toggle 1 of 100 rows, reverse 1,000 keyed rows) against it with
# :simple optimization, and runs each trial in its own Node process under
# jsdom. The bundle exports both arms of that tree: v1 (legacy renderer) and
# v2 (the world renderer as of the same SHA).
#
#   dev/scripts/legacy-dom-bench/run.sh [--case toggle|reverse]... [--arm v1|v2]...
#                                       [--runs N] [--profile] [--out DIR]
#
# Defaults: both cases, arm v1, 2 runs, plain timing, results in
# .internal/legacy-dom-bench/results/<timestamp>. Each trial records 4 warmup
# and 14 measured mutation-to-observed-commit samples and checks row order,
# text, classes and node identity after every mutation (trial.cjs). The
# results directory also records the SHA, harness hash and the Node and jsdom
# versions (env.txt). Set JVM_WRAP to prefix the one compile JVM (e.g. a slot
# wrapper).
#
# The pinned commit stays reachable on origin as branch archive/legacy-runtime;
# it is fetched when the object is missing locally.
#
# Baselines at the pinned SHA (this script, 2026-11-30, Node v24.15.0, jsdom
# 27.0.1, a loaded workstation): v1 toggle p50 13.39 ms, reverse p50 564.53 ms;
# v2 toggle p50 8.27 ms, reverse p50 504.85 ms. The campaign's earlier P11
# figures (v1 toggle p50 20.47 ms, reverse p50 675.65 ms) were measured with
# the same harness on a different tree (integration/v2-runtime-hardening) and
# are not comparable run for run.
set -euo pipefail

SHA=4b3e7a7ad70716aa62974b5034f56936ff3741d3
ARCHIVE_BRANCH=archive/legacy-runtime
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
cases=() arms=() runs=2 mode=plain out=""
while [ $# -gt 0 ]; do
  case "$1" in
    --case) cases+=("$2"); shift 2 ;;
    --arm) arms+=("$2"); shift 2 ;;
    --runs) runs="$2"; shift 2 ;;
    --profile) mode=profile; shift ;;
    --out) out="$2"; shift 2 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done
[ ${#cases[@]} -gt 0 ] || cases=(toggle reverse)
[ ${#arms[@]} -gt 0 ] || arms=(v1)
out=${out:-$root/.internal/legacy-dom-bench/results/$(date +%Y%m%dT%H%M%S)}

if ! git -C "$root" cat-file -e "$SHA^{commit}" 2>/dev/null; then
  git -C "$root" fetch --quiet origin "$ARCHIVE_BRANCH" || true
  if ! git -C "$root" cat-file -e "$SHA^{commit}" 2>/dev/null; then
    echo "legacy-dom-bench: commit $SHA is not available locally and could not be" >&2
    echo "fetched from origin/$ARCHIVE_BRANCH; fetch that branch and retry." >&2
    exit 1
  fi
fi

harness=$(cat "$here"/src/legacy_dom_bench/*.cljs | sha256sum | cut -c1-16)
tree=$root/.internal/legacy-dom-bench/$SHA
bundle=$tree/target/legacy-dom-bench-$harness/bench.js
if [ ! -f "$tree/.extracted" ]; then
  rm -rf "$tree"
  mkdir -p "$tree"
  # From the repository top level: run in a subdirectory, git archive would
  # archive only that subdirectory.
  git -C "$(git -C "$root" rev-parse --show-toplevel)" archive "$SHA" | tar -x -C "$tree"
  [ -f "$tree/deps.edn" ] || { echo "legacy-dom-bench: extraction of $SHA failed" >&2; exit 1; }
  touch "$tree/.extracted"
fi
if [ ! -f "$bundle" ]; then
  (cd "$tree" && ${JVM_WRAP:-} clojure -J-Xmx1g \
     -Sdeps "{:paths [\"src\" \"$here/src\"]}" \
     -M -m cljs.main -t node -O simple \
     -d "target/legacy-dom-bench-$harness/out" -o "$bundle" -c legacy-dom-bench.paired)
fi

mkdir -p "$out"
export NODE_PATH="$root/node_modules"
{
  echo "sha $SHA"
  echo "harness $harness"
  echo "node $(node --version)"
  echo "jsdom $(node -p 'require("jsdom/package.json").version')"
} > "$out/env.txt"
results=()
for run in $(seq 1 "$runs"); do
  for load in "${cases[@]}"; do
    order=("${arms[@]}")
    if [ $((run % 2)) -eq 0 ]; then
      order=(); for ((i=${#arms[@]}-1; i>=0; i--)); do order+=("${arms[$i]}"); done
    fi
    for arm in "${order[@]}"; do
      f="$out/$run-$arm-$load-$mode.json"
      node "$here/trial.cjs" "$bundle" "$arm" "$load" "$mode" > "$f" 2> "${f%.json}.log"
      results+=("$f")
    done
  done
done

node - "$out" "${results[@]}" <<'EOF'
const fs = require('node:fs'), path = require('node:path')
const [dir, ...files] = process.argv.slice(2), groups = {}
for (const f of files) {
  const r = JSON.parse(fs.readFileSync(f))
  ;(groups[`${r.workload} ${r.version} ${r.profile}`] ||= []).push(r.samples.map(s => s.ms))
}
const median = xs => { const s = [...xs].sort((a, b) => a - b), m = s.length >> 1
  return s.length % 2 ? s[m] : (s[m - 1] + s[m]) / 2 }
const lines = Object.entries(groups).map(([k, runs]) => {
  const all = runs.flat().sort((a, b) => a - b)
  return `${k} n ${all.length} p50 ${median(all).toFixed(2)} p95 ${all[Math.ceil(.95 * all.length) - 1].toFixed(2)}` +
    ` run medians [${runs.map(r => median(r).toFixed(2)).join(', ')}]`
})
fs.writeFileSync(path.join(dir, 'summary.txt'), lines.join('\n') + '\n')
console.log(lines.join('\n'))
EOF
echo "results: $out (pinned $SHA)"
