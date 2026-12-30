#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../.." && pwd)
P="$ROOT/issue1655-review/step16-prep/owner/project"
export PATH="$ROOT/lean-tools/lean-4.32.0-linux/bin:$PATH"
cd "$P"
M=$(realpath .lake/packages/mathlib)
[[ $(git -C "$M" rev-parse HEAD) == 81a5d257c8e410db227a6665ed08f64fea08e997 ]]
(cd "$M" && sha256sum -c "$D/MATHLIB_SHA256SUMS")
python3 -I -B "$D/prepare_overlay.py" "$M/.lake/build/lib/lean" "$D/lib"
for m in Topology/Algebra/Module/LinearPMap Analysis/InnerProductSpace/LinearPMap; do
mkdir -p "$D/lib/Mathlib/$(dirname "$m")"
lake env bash -c 'export LEAN_PATH="$1/lib:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$2" -o "$1/lib/Mathlib/$3.olean" "$2/Mathlib/$3.lean"' _ "$D" "$M" "$m"
echo "EXIT0: Mathlib/$m"
done
