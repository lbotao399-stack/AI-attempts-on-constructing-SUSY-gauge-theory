#!/bin/bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
HAAR=$HERE/../occupied-haar-jacobian
ROOT=$(cd "$HERE/../.." && pwd)
W=$HERE/../occupied-bilinear
B=$HERE/../bilinear
export PATH="$(cd "$ROOT/.." && pwd)/lean-tools/lean-4.32.0-linux/bin:$PATH"
cd "$ROOT/step16-prep/owner/project"
OVER="$HERE/../occupied-car/lib:$HERE/../occupied-native:$HERE/../occupied-orientation:$HERE/../occupied-reference/lib:$HERE/../occupied-reference:$HAAR/lib:$W/lib:$W:$B:$HERE/../occupied-integrated:$HERE/../occupied-hard-two:$HERE/../occupied-hard-two-cumulant:$HERE/../occupied-tree-gauge:$HERE/../occupied-relative-chart:$HERE/../actual-log:$HERE/../actual-exponent:$HERE/../subset:$ROOT/step18-prep:$ROOT/step18-prep/words:$ROOT/step18-prep/hilbert:$ROOT/step18-prep/semigroup:$HERE/../translation:$HERE/../translation-average:$HERE/../no-wrap:$HAAR:$HERE"
P=$PWD/.lake/build/lib/lean
for d in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do P="$P:$d"; done
export LEAN_PATH="$OVER:$P"
exec lean "$@"
