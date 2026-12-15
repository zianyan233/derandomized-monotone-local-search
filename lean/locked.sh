#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LOCKDIR="/tmp/math-sprint-lean-build.lock"
while ! mkdir "$LOCKDIR" 2>/dev/null; do sleep 5; done
trap 'rmdir "$LOCKDIR" 2>/dev/null || true' EXIT
if [ "$#" -eq 0 ]; then
  lake build 2>&1 | tee build.log
else
  lake "$@"
fi
rmdir "$LOCKDIR" 2>/dev/null || true
trap - EXIT
