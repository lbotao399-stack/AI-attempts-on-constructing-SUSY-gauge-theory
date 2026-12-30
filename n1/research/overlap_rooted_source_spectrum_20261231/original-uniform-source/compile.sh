#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../../.." && pwd)
P="$ROOT/issue1655-review/step16-prep/owner/project"; T="$ROOT/issue1655-review/step17-source-prep"; S="$ROOT/issue1655-review/step18-prep"
export PATH="$ROOT/lean-tools/lean-4.32.0-linux/bin:$PATH"
cd "$P"
lake env bash -c 'export LEAN_PATH="$1:$2/corrected-uniform-control:$2/joint-uniform-control:$2/joint-source-realization:$2/joint-density-port:$2/joint-density-port/rebound:$2/source-jet-modulus:$2/joint-density:$2/translation-average:$2/no-wrap:$2/actual-exponent:$2/actual-log:$2/subset:$2/translation:$3:$3/words:$3/hilbert:$3/semigroup:$LEAN_PATH"; lean -R "$1" -o "$1/$4.olean" "$1/$4.lean"' _ "$D" "$T" "$S" "$1"
