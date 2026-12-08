#!/usr/bin/env bash
# Usage: slot.sh <label> CMD...   (e.g. slot.sh test clojure -J-Xmx1g -M:test)
# Since 2026-11-30: admission by memory budget (jvm-budget.sh); the heap is read from -J-Xmx/-Xmx.
exec "$(dirname "$0")/jvm-budget.sh" run "$1" -- "${@:2}"
