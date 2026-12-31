#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash verify.sh final
L="${LEAN_BIN:-lean}"
export LEAN_PATH="$(mktemp -d "${TMPDIR:-/tmp}/uf-extra.XXXXXXXX")"
for f in RangeBounds Planes Queries Dual; do
  "$L" -DwarningAsError=true -o "$LEAN_PATH/$f.olean" "$f.lean" 2>&1 | tee "$LEAN_PATH/$f.log"
  if grep -Eq 'sorryAx|admit|native_decide' "$LEAN_PATH/$f.log"; then exit 1; fi
done
