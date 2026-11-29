#!/usr/bin/env bash
set -eu
export JAVA_CMD=/usr/lib/jvm/java-25-openjdk-amd64/bin/java
i15_dir=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$i15_dir/jvm-tmp"
export JAVA_TOOL_OPTIONS="-Xmx1g -Djava.io.tmpdir=$i15_dir/jvm-tmp"
exec timeout 65m ~/Development/spindel-work/bin/slot.sh i15 bash -c '
  until awk "/MemAvailable:/ {exit !(\$2 >= 6291456)}" /proc/meminfo; do sleep 5; done
  exec timeout 50m "$@"
' _ "$@"
