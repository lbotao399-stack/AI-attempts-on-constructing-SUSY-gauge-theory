#!/bin/bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
M=$(cd "$HERE/../../step16-prep/owner/project/.lake/packages/mathlib" && pwd)
W=$(cd "$HERE/../occupied-bilinear/lib/Mathlib" && pwd)
# Local symlink overlay only, no changes to owner or existing Mathlib cache.
mkdir -p "$HERE/lib"
if [[ ! -d "$HERE/lib/Mathlib" ]]; then cp -as "$W" "$HERE/lib/"; fi
cd "$M"
sha256sum -c "$HERE/MATHLIB_SOURCE_SHA256SUMS"
for f in Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/ExpLog/Basic Mathlib/Analysis/CStarAlgebra/Unitary/Connected; do
  out="$HERE/lib/$f.olean"
  mkdir -p "$(dirname "$out")"
  if [[ -L "$out" ]]; then echo "Refusing overwrite of prior Mathlib cache symlink $out" >&2; exit 1; fi
  echo "MATHLIB REPLAY $f.lean"
  "$HERE/lean-here.sh" -j1 --trust=0 -DwarningAsError=true -R "$M" -o "$out" "$M/$f.lean"
done
