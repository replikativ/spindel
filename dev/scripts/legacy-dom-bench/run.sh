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
# text, classes and node identity after every mutation (trial.cjs).
# Set JVM_WRAP to prefix the one compile JVM (e.g. a slot wrapper).
#
# Baselines: the pre-cut legacy (v1) measurements are the campaign's P11
# results (toggle p50 20.47 ms, reverse p50 675.65 ms; P11 perf
# timings.txt, recorded with this harness on the runtime-hardening tree) and a
# run of this script at the pinned SHA, kept with the step-6 cut evidence
# under .internal/cut/legacy-dom-bench/ of the cut worktree.
set -euo pipefail

SHA=4b3e7a7ad70716aa62974b5034f56936ff3741d3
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

sha=$(git -C "$root" rev-parse --verify "$SHA^{commit}")
tree=$root/.internal/legacy-dom-bench/$sha
bundle=$tree/target/legacy-dom-bench/bench.js
if [ ! -f "$tree/deps.edn" ]; then
  mkdir -p "$tree"
  git -C "$root" archive "$sha" | tar -x -C "$tree"
fi
if [ ! -f "$bundle" ]; then
  (cd "$tree" && ${JVM_WRAP:-} clojure -J-Xmx1g \
     -Sdeps "{:paths [\"src\" \"$here/src\"]}" \
     -M -m cljs.main -t node -O simple \
     -d target/legacy-dom-bench/out -o "$bundle" -c legacy-dom-bench.paired)
fi

mkdir -p "$out"
export NODE_PATH="$root/node_modules"
for run in $(seq 1 "$runs"); do
  for load in "${cases[@]}"; do
    order=("${arms[@]}")
    if [ $((run % 2)) -eq 0 ]; then
      order=(); for ((i=${#arms[@]}-1; i>=0; i--)); do order+=("${arms[$i]}"); done
    fi
    for arm in "${order[@]}"; do
      node "$here/trial.cjs" "$bundle" "$arm" "$load" "$mode" \
        > "$out/$run-$arm-$load-$mode.json" 2> "$out/$run-$arm-$load-$mode.log"
    done
  done
done

node - "$out" <<'EOF'
const fs = require('node:fs'), path = require('node:path')
const dir = process.argv[2], groups = {}
for (const f of fs.readdirSync(dir).filter(f => f.endsWith('.json')).sort()) {
  const r = JSON.parse(fs.readFileSync(path.join(dir, f)))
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
echo "results: $out (pinned $sha)"
