#!/bin/bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
sha256sum -c DEPENDENCY_LOCKS.txt
avail=$(df -Pk "$HERE"|tail -1|awk '{print $4}')
[[ "$avail" -ge 900000 ]] || { echo "disk guard $avail" >&2; exit 1; }
[[ ! -L "$HERE/ActualPauliSourceIntegral.olean" ]] || { echo "Refuse symlink"; exit 1; }
if [[ -f "$HERE/ActualPauliSourceIntegral.olean" ]]; then rm "$HERE/ActualPauliSourceIntegral.olean"; fi
./lean-here.sh -j1 --trust=0 -DwarningAsError=true -R "$HERE" -o "$HERE/ActualPauliSourceIntegral.olean" "$HERE/ActualPauliSourceIntegral.lean"
./lean-here.sh -j1 --trust=0 -DwarningAsError=true -R "$HERE" "$HERE/AuditPauliSourceIntegral.lean"
echo EXIT=0
