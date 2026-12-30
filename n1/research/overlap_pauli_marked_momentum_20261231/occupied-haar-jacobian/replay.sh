#!/bin/bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
sha256sum -c DEPENDENCY_LOCKS.txt
./prepare-mathlib.sh "${1:-}"
while read -r m; do
  avail=$(df -Pk "$HERE"|tail -1|awk '{print $4}')
  [[ "$avail" -ge 900000 ]] || { echo "disk guard $avail" >&2; exit 1; }
  echo "REPLAY $m.lean"
  [[ ! -L "$HERE/$m.olean" ]] || { echo "Refuse overwrite symlink"; exit 1; }
  if [[ -f "$HERE/$m.olean" ]]; then rm "$HERE/$m.olean"; fi
  ./lean-here.sh -j1 --trust=0 -DwarningAsError=true -R "$HERE" -o "$HERE/$m.olean" "$HERE/$m.lean"
done < MODULE_ORDER.txt
echo "REPLAY AuditPauliHaarJacobian.lean"
./lean-here.sh -j1 --trust=0 -DwarningAsError=true -R "$HERE" "$HERE/AuditPauliHaarJacobian.lean"
echo EXIT=0
