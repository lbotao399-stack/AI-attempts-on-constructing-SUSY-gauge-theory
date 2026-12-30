#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../.." && pwd)
T="$ROOT/issue1655-review/step18-prep"; P="$ROOT/issue1655-review/step16-prep/owner/project"; G="$ROOT/issue1655-review/step19-generator"; R="$ROOT/issue1655-review/step19-spectral-flow"; U="$ROOT/issue1655-review/step19-real-time"; D19="$ROOT/issue1655-review/step19-real-time-generator"
export PATH="$ROOT/lean-tools/lean-4.32.0-linux/bin:$PATH"
S19="$ROOT/issue1655-review/step19-spacetime"; H19="$ROOT/issue1655-review/step19-heat-word-core"
cd "$P"
lake env bash -c 'export LEAN_PATH="$1/lib:$8:$9:$5/lib:$1:$2:$2/words:$2/hilbert:$2/semigroup:$4:$5:$6:$7:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$1" -o "$1/$3.olean" "$1/$3.lean"' _ "$D" "$T" "$1" "$G" "$R" "$U" "$D19" "$S19" "$H19"
