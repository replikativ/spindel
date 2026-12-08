#!/usr/bin/env bash
# JVM admission by memory budget (shared machine, /tmp/claude-1000). Replaces "exclusive = everything".
#
#   jvm-budget.sh run <label> [--heap MB] -- CMD...   wait for admission, run CMD, release on exit
#   jvm-budget.sh status                              show running/waiting tickets and legacy holders
#
# Every JVM registers a ticket /tmp/claude-1000/jvm-budget/<epoch-ns>-<pid> holding its declared heap
# (from --heap, else the first -Xmx/-J-Xmx in CMD, else 1024 MB). A ticket starts when
#   - running tickets, each at max(declared heap, current RSS of its process tree) (+ legacy
#     jvm.lock/slot holders), plus its own heap fit the budget (JVM_BUDGET_MB, default 16384), and
#   - MemAvailable, minus the growth still ahead of running tickets (declared heap - RSS), is
#     >= max(4096, heap + 1536) MB (the shared 4 GB floor), and
#   - it is the oldest waiting ticket, or the oldest has waited < 15 min (small jobs may backfill
#     while a big one waits; after 15 min admission is strict FIFO so the big one cannot starve).
# Tickets of dead processes (pid gone or pid reused: start time differs) are ignored; anyone may
# delete them. Decisions are serialized with flock. Legacy holders of jvm.lock / jvm-slots (older
# scripts) are counted: a jvm.lock holder at the -Xmx of its java descendants (default 8192 MB), a
# slot not belonging to it at 1024 MB. A live legacy exclusive queue entry counts as a waiting
# 8192 MB ticket in FIFO order.
set -euo pipefail

ROOT=${JVM_SLOT_ROOT:-/tmp/claude-1000}
DIR=$ROOT/jvm-budget
LOCKF=$ROOT/jvm-budget.flock
BUDGET=${JVM_BUDGET_MB:-16384}
FLOOR=4096
MARGIN=1536
AGING_NS=$((15 * 60 * 1000000000))
mkdir -p "$DIR"

starttime() { awk '{print $22}' "/proc/$1/stat" 2>/dev/null || true; }
mem_avail_mb() { awk '/MemAvailable:/ {print int($2/1024)}' /proc/meminfo; }

to_mb() { # 8g / 512m / 1024k / bytes -> MB
  local v=${1,,}
  case "$v" in
    *g) echo $(( ${v%g} * 1024 ));; *m) echo "${v%m}";; *k) echo $(( ${v%k} / 1024 ));;
    *) echo $(( v / 1048576 ));;
  esac
}

heap_of_args() {
  for a in "$@"; do
    case "$a" in -J-Xmx*) to_mb "${a#-J-Xmx}"; return;; -Xmx*) to_mb "${a#-Xmx}"; return;; esac
  done
  # heap set through the environment (e.g. JAVA_TOOL_OPTIONS=-Xmx3g)
  for a in ${JDK_JAVA_OPTIONS:-} ${JAVA_TOOL_OPTIONS:-} ${_JAVA_OPTIONS:-}; do
    case "$a" in -Xmx*) to_mb "${a#-Xmx}"; return;; esac
  done
  echo 1024
}

# heap of the java processes below pid $1 (legacy holders), default $2
tree_heap() {
  local total=0 p
  for p in $(pgrep -P "$1" 2>/dev/null) ; do
    local x; x=$(tr '\0' '\n' < "/proc/$p/cmdline" 2>/dev/null | grep -m1 '^-Xmx' || true)
    if [ -n "$x" ]; then total=$(( total + $(to_mb "${x#-Xmx}") )); else
      local sub; sub=$(tree_heap "$p" 0); total=$(( total + sub )); fi
  done
  if [ "$total" -eq 0 ]; then echo "$2"; else echo "$total"; fi
}

# resident MB of pid $1 and all its descendants (one ps snapshot; no forks per process, so a
# caller inside the tree, e.g. `status` run from a ticketed command, cannot recurse into itself)
tree_rss() {
  ps -e -o pid=,ppid=,rss= | awk -v root="$1" '
    { par[$1] = $2; rss[$1] = $3 }
    END { for (p in par) { q = p; for (i = 0; i < 64 && q != "" && q != 0; i++) {
            if (q == root) { kb += rss[p]; break } ; q = par[q] } }
          print int(kb / 1024) }'
}

# live tickets: "<name> <heap> <state> <label>" (oldest first)
live_tickets() {
  local f
  for f in $(ls "$DIR" 2>/dev/null | sort -n); do
    local pid=${f#*-} line
    line=$(cat "$DIR/$f" 2>/dev/null) || continue
    read -r heap state st label <<<"$line"
    [ -n "${st:-}" ] && [ "$(starttime "$pid")" = "$st" ] || continue
    echo "$f $heap $state $label"
  done
}

# legacy running heap (jvm.lock holder + slots not owned by it)
legacy_running() {
  local total=0 lpid=''
  if [ -d "$ROOT/jvm.lock" ]; then
    lpid=$(grep -o 'pid [0-9]*' "$ROOT/jvm.lock/owner" 2>/dev/null | head -1 | cut -d' ' -f2 || true)
    if [ -n "$lpid" ] && kill -0 "$lpid" 2>/dev/null; then
      total=$(tree_heap "$lpid" 8192); local r; r=$(tree_rss "$lpid"); [ "$r" -gt "$total" ] && total=$r
    elif [ -z "$lpid" ]; then total=8192; fi
  fi
  local s
  for s in "$ROOT"/jvm-slots/slot-*; do
    [ -d "$s" ] || continue
    if [ -n "$lpid" ] && grep -q "pid $lpid" "$s/owner" 2>/dev/null; then continue; fi
    local spid; spid=$(cat "$s/pid" 2>/dev/null || true)
    if [ -n "$spid" ] && ! kill -0 "$spid" 2>/dev/null; then continue; fi
    total=$(( total + 1024 ))
  done
  echo "$total"
}

# live legacy exclusive queue entries as "<epoch-ns>-<pid> 8192 legacy-queued"
legacy_queue() {
  local d
  for d in $(ls "$ROOT/jvm-exclusive-queue" 2>/dev/null | sort -n); do
    kill -0 "${d#*-}" 2>/dev/null && echo "$d 8192 waiting legacy-exclusive"
  done
  return 0
}

status() {
  echo "budget ${BUDGET} MB, MemAvailable $(mem_avail_mb) MB, legacy running $(legacy_running) MB"
  { live_tickets; legacy_queue; } | sort -n | while read -r n h s l; do
    local rss=''; [ "$s" = running ] && rss=" rss $(tree_rss "${n#*-}")MB"
    echo "  $s ${h}MB$rss $l (ticket $n, age $(( ( $(date +%s%N) - ${n%%-*} ) / 1000000000 ))s)"
  done
}

# under flock: may ticket $1 (heap $2) start now?
admissible() {
  local me=$1 heap=$2 used head head_ns now avail
  used=$(legacy_running)
  local growth=0
  while read -r n h s _; do
    if [ "$s" = running ]; then
      local r; r=$(tree_rss "${n#*-}")
      # a young JVM still grows into its heap: reserve that growth out of MemAvailable
      if [ "$r" -gt "$h" ]; then h=$r; else growth=$(( growth + h - r )); fi
      used=$(( used + h ))
    fi
  done < <(live_tickets)
  avail=$(( $(mem_avail_mb) - growth ))
  local need=$(( heap + MARGIN )); [ "$need" -lt "$FLOOR" ] && need=$FLOOR
  [ $(( used + heap )) -le "$BUDGET" ] && [ "$avail" -ge "$need" ] || return 1
  head=$({ live_tickets; legacy_queue; } | awk '$3=="waiting"' | sort -n | head -1 | cut -d' ' -f1)
  [ "$head" = "$me" ] && return 0
  head_ns=${head%%-*}; now=$(date +%s%N)
  [ $(( now - head_ns )) -lt "$AGING_NS" ]
}

run() {
  local label=$1; shift
  local heap=''
  if [ "${1:-}" = "--heap" ]; then heap=$2; shift 2; fi
  [ "${1:-}" = "--" ] && shift
  [ -n "$heap" ] || heap=$(heap_of_args "$@")
  if [ "$heap" -gt "$BUDGET" ]; then echo "jvm-budget: heap ${heap} MB exceeds the budget ${BUDGET} MB" >&2; exit 2; fi
  me="$(date +%s%N)-$$"            # global: the EXIT trap runs after this function returns
  local st; st=$(starttime $$)
  child=''
  trap 'rm -f "$DIR/$me"' EXIT
  stop() { if [ -n "$child" ]; then kill -TERM "$child" 2>/dev/null || true; wait "$child" 2>/dev/null || true; fi; exit "$1"; }
  trap 'stop 130' INT
  trap 'stop 143' TERM
  echo "$heap waiting $st $label(in:$PWD)" > "$DIR/$me"
  while :; do
    if ( flock 9
         if admissible "$me" "$heap"; then echo "$heap running $st $label(in:$PWD)" > "$DIR/$me"; exit 0; fi
         exit 1 ) 9>"$LOCKF"; then break; fi
    sleep 5
  done
  "$@" &
  child=$!
  wait "$child"
}

cmd=${1:-status}; shift || true
case "$cmd" in
  status) status ;;
  run) run "$@" ;;
  *) echo "usage: jvm-budget.sh {status | run <label> [--heap MB] -- CMD...}" >&2; exit 2 ;;
esac
