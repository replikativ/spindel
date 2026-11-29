#!/usr/bin/env bash
set -eu
exec 3<&0
export JAVA_CMD=/usr/lib/jvm/java-25-openjdk-amd64/bin/java
cd "$(dirname "$0")/../../formal"
exec timeout 3h "$HOME/Development/spindel-work/bin/slot.sh" v2-proofs bash -c '
  until awk '"'"'/MemAvailable:/ {exit !($2 >= 6291456)}'"'"' /proc/meminfo; do sleep 5; done
  exec clojure -J-Xmx1g "$@" <&3
' bash "$@"
