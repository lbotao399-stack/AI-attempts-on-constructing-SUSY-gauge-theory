#!/bin/bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
M=$(cd "$HERE/../../step16-prep/owner/project/.lake/packages/mathlib" && pwd)
W=$(cd "$HERE/../occupied-relative-chart/lib/Mathlib" && pwd)
mkdir -p "$HERE/lib" "$HERE/logs"
if [[ ! -d "$HERE/lib/Mathlib" ]]; then cp -as "$W" "$HERE/lib/"; fi
cd "$M"
sha256sum -c "$HERE/MATHLIB_SOURCE_SHA256SUMS"
cd "$HERE"
./build-mathlib.sh "${1:-}"
