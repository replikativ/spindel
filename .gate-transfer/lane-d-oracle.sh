#!/usr/bin/env bash
# Lane (d): generated-oracle programs (formal -M:oracle, spindel.oracle.generated):
# 10,000 each for the default pool, the cycle pool and the determinism check on
# each (row 6); 2,000 each for the :router and :savepoint pools and :families?
# (surfaces new this campaign). Seed 20261129, offset 0, size 4 (the defaults).
# Each configuration is a sub-lane with its own JVM and worktree, so they can
# run in parallel:
#   lane-d-oracle.sh <sha> [default|default-det|cycle|cycle-det|router|savepoint|families|all] [k/N]
# k/N (0-based) runs shard k of N: :offset k*T/N, :count T/N (T = 10,000 or 2,000),
# same seed, so N shards together check exactly the programs of one run.
# :seconds is a budget inside the run (`:time-budget` is a failure), 12 h, far
# above the expected time; the hard timeout (12.5 h) sits above it.
# Failures are written to formal/test/spindel/oracle/failures/ in the lane's
# worktree (never commit them).
# Rates seen locally: default pool 0.64-0.89 programs/s (10k = 3-4.5 h in one JVM),
# determinism 3-7.4 programs/s (25-55 min).
# Usage: [SMOKE=1] lane-d-oracle.sh <sha> [config] [k/N]
source "$(dirname "$0")/lib.sh"
cfg=${2:-all}
if [ "$cfg" = all ]; then
  rc=0
  for c in default default-det cycle cycle-det router savepoint families; do "$0" "$1" "$c" || rc=1; done
  exit $rc
fi
case "$cfg" in
  default)     opts='';                               total=10000 ;;
  default-det) opts=':determinism? true';             total=10000 ;;
  cycle)       opts=':pool :cycle';                   total=10000 ;;
  cycle-det)   opts=':pool :cycle :determinism? true'; total=10000 ;;
  router)      opts=':pool :router';                  total=2000 ;;
  savepoint)   opts=':pool :savepoint';               total=2000 ;;
  families)    opts=':families? true';                total=2000 ;;
  *) die "unknown config $cfg" ;;
esac
shard=${3:-0/1}; k=${shard%/*}; N=${shard#*/}
[[ "$k" =~ ^[0-9]+$ && "$N" =~ ^[1-9][0-9]*$ && "$k" -lt "$N" && $((total % N)) = 0 ]] || die "bad shard $shard (N must divide $total)"
per=$((total / N)); off=$((k * per))
name="d-oracle-$cfg"; [ "$N" = 1 ] || name="$name-$k-of-$N"
lane_init "$name" "${1:-}"
cd "$WT/formal"
if [ "$MODE" = smoke ]; then
  step oracle 1800 clojure -J-Xmx1g -J-Xss16m -M:oracle "{$opts :count 10 :seconds 1200 :progress 5}"
else
  step oracle 45000 clojure -J-Xmx1g -J-Xss16m -M:oracle "{$opts :offset $off :count $per :seconds 43200 :progress 250}"
fi
grep -h ":status" "$RUN/oracle.log" | grep -v ":running" | tail -1 | cut -c1-300 | tee -a "$RUN/summary.txt"
lane_done
