#!/bin/bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
M=$(cd "$HERE/../../step16-prep/owner/project/.lake/packages/mathlib" && pwd)
cd "$HERE"
while read -r m; do
  avail=$(df -Pk "$HERE"|tail -1|awk '{print $4}')
  [[ "$avail" -ge 900000 ]] || { echo "disk guard $avail" >&2; exit 1; }
  f=${m//./\/}
  o="$HERE/lib/$f.olean"
  if [[ -L "$o" ]]; then echo "Refuse overwriting inherited cache link $o" >&2; exit 1; fi
  if [[ -e "$o" && "${1:-}" != "--fresh" ]]; then echo "CACHED $m"; continue; fi
  if [[ -f "$o" ]]; then rm "$o"; fi
  mkdir -p "$(dirname "$o")"
  echo "REPLAY $m"
  "$HERE/lean-here.sh" -j1 --trust=0 -DwarningAsError=true -R "$M" -o "$o" "$M/$f.lean" > "logs/$m.log" 2>&1 || { tail -40 "logs/$m.log"; exit 1; }
done < MATHLIB_MISSING_ORDER.txt
echo EXIT=0
