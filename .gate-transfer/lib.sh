# Shared helpers for the release-gate lanes. Sourced by lane-*.sh.
#
# Every lane:
#   - takes the release SHA as its first argument (full or abbreviated; resolved
#     to the full commit and refused if it does not exist after a fetch),
#   - runs in a detached worktree of its own at that SHA (wt/<sha8>-<lane>),
#     refused if that worktree's HEAD differs or it has tracked changes,
#   - runs every JVM through slot.sh (memory-budget admission) with
#     JAVA_CMD = OpenJDK 25.0.5 and a hard `timeout -k 60`,
#   - writes runs/<sha8>-<mode>/<lane>/<step>.{log,status,time} and
#     <lane>/lane.status (0 only if every step passed).
# SMOKE=1 runs the lane's trivial subset instead (mode "smoke").
set -uo pipefail

GATE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
SLOT=$HOME/Development/spindel-work/bin/slot.sh
JDK=/usr/lib/jvm/java-25-openjdk-amd64
export JAVA_CMD=$JDK/bin/java
# shadow-cljs and other tools that call `java` from PATH get the same JDK
export PATH=$JDK/bin:$PATH
SPINDEL_REPO=$HOME/Development/spindel-gate   # any worktree of the spindel repository
MODE=full
[ "${SMOKE:-0}" = 1 ] && MODE=smoke

die() { echo "gate: $*" >&2; exit 2; }

# resolve_sha REPO REV -> full sha (fetches origin first)
resolve_sha() {
  git -C "$1" fetch -q origin 2>/dev/null || true
  git -C "$1" rev-parse --verify --quiet "$2^{commit}" || die "no commit $2 in $1"
}

# worktree REPO SHA DIR: a detached worktree at SHA, created or verified
worktree() {
  local repo=$1 sha=$2 dir=$3
  if [ -d "$dir" ]; then
    local head; head=$(git -C "$dir" rev-parse HEAD)
    [ "$head" = "$sha" ] || die "$dir is at $head, not $sha"
    [ -z "$(git -C "$dir" status --porcelain --untracked-files=no)" ] || die "$dir has tracked changes"
  else
    mkdir -p "$(dirname "$dir")"
    git -C "$repo" worktree add -q --detach "$dir" "$sha" || die "worktree add $dir failed"
  fi
}

# lane_init LANE SHA-ARG: sets SHA, SHA8, LANE, RUN, WT (this lane's spindel worktree)
lane_init() {
  LANE=$1
  [ -n "${2:-}" ] || die "usage: [SMOKE=1] $0 <sha> ..."
  SHA=$(resolve_sha "$SPINDEL_REPO" "$2")
  SHA8=${SHA:0:8}
  RUN=$GATE/runs/$SHA8-$MODE/$LANE
  mkdir -p "$RUN"
  rm -f "$RUN"/*.status; : > "$RUN/summary.txt"
  WT=$GATE/wt/$SHA8-$LANE
  worktree "$SPINDEL_REPO" "$SHA" "$WT"
  FAILED=0
  echo "lane $LANE mode $MODE sha $SHA run $RUN"
  { echo "sha=$SHA"; echo "mode=$MODE"; echo "start=$(date -Is)"; "$JAVA_CMD" -version 2>&1 | head -1; } > "$RUN/lane.info"
}

# step NAME TIMEOUT-SECONDS CMD...: runs CMD in the current directory through
# slot.sh (heap read from -J-Xmx/-Xmx in CMD, else JAVA_TOOL_OPTIONS, else 1 GB)
# under a hard timeout; records the log, the exit status and GNU time's report
# (peak RSS of the largest process).
step() {
  local name=$1 t=$2; shift 2
  local log=$RUN/$name.log
  { echo "== $LANE/$name sha=$SHA mode=$MODE start=$(date -Is) load=$(cut -d' ' -f1-3 /proc/loadavg)"
    echo "== cwd: $PWD"
    echo "== cmd: $*"; } > "$log"
  "$SLOT" "gate-$LANE-$name" /usr/bin/time -v -o "$RUN/$name.time" timeout -k 60 "$t" "$@" >> "$log" 2>&1
  local rc=$?
  echo "$rc" > "$RUN/$name.status"
  local rss; rss=$(awk -F': ' '/Maximum resident/{print int($2/1024)}' "$RUN/$name.time" 2>/dev/null)
  local wall; wall=$(awk -F': ' '/Elapsed \(wall clock\)/{print $2}' "$RUN/$name.time" 2>/dev/null)
  echo "== end=$(date -Is) rc=$rc wall=$wall peak_rss_mb=$rss" >> "$log"
  printf '%-28s rc=%-4s wall=%-10s peak_rss_mb=%s\n' "$name" "$rc" "$wall" "$rss" | tee -a "$RUN/summary.txt"
  [ "$rc" = 0 ] || FAILED=1
  return 0
}

# plain_step NAME TIMEOUT CMD...: a non-JVM step (npm, node, git), no slot
plain_step() {
  local name=$1 t=$2; shift 2
  local log=$RUN/$name.log
  { echo "== $LANE/$name sha=$SHA start=$(date -Is)"; echo "== cwd: $PWD"; echo "== cmd: $*"; } > "$log"
  timeout -k 30 "$t" "$@" >> "$log" 2>&1
  local rc=$?
  echo "$rc" > "$RUN/$name.status"
  echo "== end=$(date -Is) rc=$rc" >> "$log"
  printf '%-28s rc=%s\n' "$name" "$rc" | tee -a "$RUN/summary.txt"
  [ "$rc" = 0 ] || FAILED=1
  return 0
}

lane_done() {
  echo "$FAILED" > "$RUN/lane.status"
  echo "end=$(date -Is)" >> "$RUN/lane.info"
  echo "lane $LANE $([ "$FAILED" = 0 ] && echo PASS || echo FAIL) ($RUN/lane.status=$FAILED)"
  exit "$FAILED"
}
