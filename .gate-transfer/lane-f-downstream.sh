#!/usr/bin/env bash
# Lane (f): the dvergr and foerster suites with spindel pinned to the release SHA.
# Both repos pin spindel by :git/sha in deps.edn (dvergr engine-v2: 8ec4f007 with
# :exclusions [org.replikativ/yggdrasil]; foerster engine-v2: 1a41ce5a). The gate
# leaves their deps.edn untouched and replaces the coordinate with an alias
# (:override-deps, which applies to top-level deps too) pointing at this lane's
# spindel worktree at the SHA (:local/root, so the SHA need not be pushed).
# dvergr's foerster dependency keeps dvergr's own pin (it excludes spindel).
# A classpath check refuses the run unless spindel comes from that worktree.
# Each repo runs in a detached worktree of its own (dvergr/foerster origin/engine-v2
# by default), never in ~/Development/dvergr or ~/Development/foerster.
# Usage: [SMOKE=1] lane-f-downstream.sh <sha> [dvergr-rev] [foerster-rev]
source "$(dirname "$0")/lib.sh"
lane_init f-downstream "${1:-}"
DV=$(resolve_sha "$HOME/Development/dvergr" "${2:-origin/engine-v2}")
FO=$(resolve_sha "$HOME/Development/foerster" "${3:-origin/engine-v2}")
DWT=$GATE/wt/$SHA8-dvergr-${DV:0:8}
FWT=$GATE/wt/$SHA8-foerster-${FO:0:8}
worktree "$HOME/Development/dvergr" "$DV" "$DWT"
worktree "$HOME/Development/foerster" "$FO" "$FWT"
{ echo "dvergr=$DV"; echo "foerster=$FO"; } >> "$RUN/lane.info"

pin() { # alias :gate replacing spindel's coordinate; $1 = extra keys for the coordinate
  printf '{:aliases {:gate {:override-deps {org.replikativ/spindel {:local/root "%s" %s}}}}}' "$WT" "$1"
}
check_cp() { # the resolved classpath takes spindel from $WT/src and from no gitlib or jar
  local cp; cp=$(clojure -Sdeps "$2" -Spath -A:test:gate 2>>"$RUN/$1-cp.log") || return 1
  echo "$cp" | tr ':' '\n' > "$RUN/$1-classpath.txt"
  grep -qx "$WT/src" "$RUN/$1-classpath.txt" || { echo "$1: $WT/src not on the classpath"; return 1; }
  if grep -E 'gitlibs/libs/org.replikativ/spindel/|/org/replikativ/spindel/[0-9]' "$RUN/$1-classpath.txt"; then
    echo "$1: another spindel on the classpath"; return 1; fi
}

cd "$DWT"
DSDEPS=$(pin ':exclusions [org.replikativ/yggdrasil]')
if check_cp dvergr "$DSDEPS"; then
  if [ "$MODE" = smoke ]; then
    step dvergr 1800 clojure -Sdeps "$DSDEPS" -J-Xmx3200m -M:test:gate --focus dvergr.resource.world-test
  else
    step dvergr 10800 clojure -Sdeps "$DSDEPS" -J-Xmx3200m -M:test:gate
  fi
else echo "dvergr: classpath check failed" | tee -a "$RUN/summary.txt"; FAILED=1; fi

cd "$FWT"
FSDEPS=$(pin '')
if check_cp foerster "$FSDEPS"; then
  if [ "$MODE" = smoke ]; then
    step foerster 1800 clojure -Sdeps "$FSDEPS" -J-Xmx3g -M:test:gate -n org.replikativ.foerster.dist-test
  else
    step foerster 5400 clojure -Sdeps "$FSDEPS" -J-Xmx3g -M:test:gate
  fi
else echo "foerster: classpath check failed" | tee -a "$RUN/summary.txt"; FAILED=1; fi
lane_done
