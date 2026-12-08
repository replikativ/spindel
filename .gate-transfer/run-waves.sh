#!/usr/bin/env bash
# Waves 1-2 of the release gate (runbook "Parallel plan"). Usage: run-waves.sh <sha> <dvergr-rev> <foerster-rev>
set -uo pipefail
G=$(cd "$(dirname "$0")" && pwd); SHA=$1; DV=$2; FO=$3
LOG=$G/runs/waves-${SHA:0:8}; mkdir -p "$LOG"
declare -A pids
start() { local name=$1; shift; "$@" > "$LOG/$name.out" 2>&1 & pids[$name]=$!; echo "$(date -Is) start $name pid $!"; }
start a "$G/lane-a-jvm.sh" "$SHA"
start c "$G/lane-c-formal.sh" "$SHA"
for s in "default 0/2" "default 1/2" "cycle 0/2" "cycle 1/2" "router 0/2" "router 1/2" "families 0/2" "families 1/2" "savepoint" "default-det" "cycle-det"; do
  n="d-${s// /-}"; n=${n//\//of}
  start "$n" "$G/lane-d-oracle.sh" "$SHA" $s
done
running_d() { local c=0; for n in "${!pids[@]}"; do [[ $n == d-* ]] && kill -0 "${pids[$n]}" 2>/dev/null && c=$((c+1)); done; echo $c; }
while kill -0 "${pids[a]}" 2>/dev/null || kill -0 "${pids[c]}" 2>/dev/null || [ "$(running_d)" -gt 3 ]; do sleep 120; done
echo "$(date -Is) wave 2 (oracle sub-lanes running: $(running_d))"
start e "$G/lane-e-explore.sh" "$SHA"
start b "$G/lane-b-cljs.sh" "$SHA"
start f "$G/lane-f-downstream.sh" "$SHA" "$DV" "$FO"
for n in "${!pids[@]}"; do wait "${pids[$n]}"; echo "$(date -Is) done $n exit $?"; done
echo "$(date -Is) waves 1-2 finished"
