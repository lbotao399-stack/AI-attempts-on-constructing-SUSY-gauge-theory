#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
: "${BASE_BUNDLE:?Set BASE_BUNDLE to exact prior #2078 bundle}"
test "$(sha256sum "$BASE_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "3ed45c6dd9d3e44721da0059db0a2e53a86fc36967326f79cdcd9dc481532d79"
: "${WINDOW_BUNDLE:?Set WINDOW_BUNDLE to exact prior #2085 bundle}"
test "$(sha256sum "$WINDOW_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "653995d8ff951acbe7893bb717f43c499a3e3395092dff05c0595472c49f3e19"
: "${OWNER_BUNDLE:?Set OWNER_BUNDLE to exact prior #2094 bundle}"
test "$(sha256sum "$OWNER_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "3dce42b127f25e0cec11bbf2f02a31c37063a263309df52fa579b5e64e3a10b3"
: "${WICK_BUNDLE:?Set WICK_BUNDLE to exact prior #2104 bundle}"
test "$(sha256sum "$WICK_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "a7a68b20960fcdb21b8c507629a4385328a1cb18e25f878ed8c6da5753271669"
: "${GENERATED_BUNDLE:?Set GENERATED_BUNDLE to exact prior #2114 bundle}"
test "$(sha256sum "$GENERATED_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "0751829914eb0e299b52e9a5804fbdcc28280381c14463a5b013c9467453494c"
: "${COMPONENT_BUNDLE:?Set COMPONENT_BUNDLE to exact prior exact generated component path-row manifest b407cef5 bundle}"
test "$(sha256sum "$COMPONENT_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "b407cef5d8895a89168cfa8802c6149b6ec5c8c0764810edc56eda222ff9aa80"
: "${CURVATURE_BUNDLE:?Set CURVATURE_BUNDLE to exact curvature bundle}"
test "$(sha256sum "$CURVATURE_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "8a7fd4167bd99251a4feccc0a40a3cfe3a512a76be64d796a00ffcb5b9a50a58"
: "${REPAIR_BUNDLE:?Set REPAIR_BUNDLE to exact Repair2 bundle}"
test "$(sha256sum "$REPAIR_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "1fd1b82a72b25705ec7bec5431f30072005b83e7e72a1e507c769baae9b3ad8b"
: "${REFERENCE_BUNDLE:?Set REFERENCE_BUNDLE to exact Repair1 generator bundle}"
test "$(sha256sum "$REFERENCE_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "0c74eb20b13fa08db0545f7062ac5f67dc954df89b18a4ec39c91905ff25c4e6"
: "${BOREL_BUNDLE:?Set BOREL_BUNDLE to exact prior Repair1 Borel bundle}"
test "$(sha256sum "$BOREL_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "98f3319bb97e3c76ba2c5e1429fededbb12d863e06f982dd56b6a9298f4f6519"
: "${OPEN_COLOR_BUNDLE:?Set OPEN_COLOR_BUNDLE to exact prior Repair1 open color and predictor bundle}"
test "$(sha256sum "$OPEN_COLOR_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "d2abfe7a849e215b2fbac140569ce72d28fb22ce88e7a4a86f1b1ae72f5c40a2"
: "${CYCLIC_BUNDLE:?Set CYCLIC_BUNDLE to exact prior Repair1 normalized cyclic color bundle}"
test "$(sha256sum "$CYCLIC_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "7dde9d5a328d446257611bed09df4b1be0095159ee829bebd726f1ca6c21779a"
: "${INSTRUCTION_BUNDLE:?Set INSTRUCTION_BUNDLE to exact prior native component and finite instruction generator bundle}"
test "$(sha256sum "$INSTRUCTION_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "4ff3ef777ea993ba14988a1f8a0258551c607dc2cf96d87327391b4364eb1ccb"
: "${DISPLACEMENT_BUNDLE:?Set DISPLACEMENT_BUNDLE to exact prior displacement and frame-row minimum bundle}"
test "$(sha256sum "$DISPLACEMENT_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "c7dab298f4d9f12eefa7226e3552e0e9506e49283a2e359e34196466a46590ba"
: "${FRAME_BUNDLE:?Set FRAME_BUNDLE to exact prior protected frame Hessian bundle}"
test "$(sha256sum "$FRAME_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "956d01e27d69fa8ea527b54595a5501a5bfd1aa6564df33e0895443207177d18"
: "${PHYSICAL_FRAME_BUNDLE:?Set PHYSICAL_FRAME_BUNDLE to exact prior physical frame inverse bundle}"
test "$(sha256sum "$PHYSICAL_FRAME_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "bc2340440b8c6aeca904828a9855599b74d57119afaa9a53dd88a30e785b1e6b"
: "${LEAN_BIN:?Set LEAN_BIN to pinned Lean4.32.0}"
: "${MATHLIB_PROJECT:?Set MATHLIB_PROJECT to populated pinned Mathlib project}"
test "$("$LEAN_BIN" --githash)" = "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
test "$(git -C "$MATHLIB_PROJECT/.lake/packages/mathlib" rev-parse HEAD)" = "81a5d257c8e410db227a6665ed08f64fea08e997"
export BASE_BUNDLE WINDOW_BUNDLE OWNER_BUNDLE WICK_BUNDLE GENERATED_BUNDLE COMPONENT_BUNDLE CURVATURE_BUNDLE REPAIR_BUNDLE REFERENCE_BUNDLE BOREL_BUNDLE OPEN_COLOR_BUNDLE CYCLIC_BUNDLE INSTRUCTION_BUNDLE DISPLACEMENT_BUNDLE FRAME_BUNDLE PHYSICAL_FRAME_BUNDLE LEAN_BIN MATHLIB_PROJECT
python3 - "$ROOT" "$BASE_BUNDLE" "$WINDOW_BUNDLE" "$OWNER_BUNDLE" "$WICK_BUNDLE" "$GENERATED_BUNDLE" "$COMPONENT_BUNDLE" "$CURVATURE_BUNDLE" "$REPAIR_BUNDLE" "$REFERENCE_BUNDLE" "$BOREL_BUNDLE" "$OPEN_COLOR_BUNDLE" "$CYCLIC_BUNDLE" "$INSTRUCTION_BUNDLE" "$DISPLACEMENT_BUNDLE" "$FRAME_BUNDLE" "$PHYSICAL_FRAME_BUNDLE" <<'VERIFY'
from pathlib import Path
import json,hashlib,sys
seen=set()
for b in [*map(Path,sys.argv[2:]),Path(sys.argv[1])]:
    m=json.loads((b/'SOURCE_MANIFEST.json').read_text())
    assert (b/'ORDER.txt').read_text().splitlines()==m['ordered_modules']
    for module in m['ordered_modules']:
        v=m['all_sources'][module]
        assert module not in seen
        assert all(i.startswith('Mathlib.') or i in seen for i in v['imports']),module
        assert hashlib.sha256((b/v['source']).read_bytes()).hexdigest()==v['sha256'],module
        if 'log' in v:
            assert hashlib.sha256((b/v['log']).read_bytes()).hexdigest()==v['log_sha256'],module
        seen.add(module)
print(f"Verified exact all source bundles and topology, total {len(seen)} modules.")
VERIFY

if [ ! -f "$PHYSICAL_FRAME_BUNDLE/.replay/OriginalActualFramePhysicalInverseAtMin851.olean" ]; then
    (cd "$PHYSICAL_FRAME_BUNDLE"; bash replay.sh)
fi
BUILD="$ROOT/.replay"; mkdir -p "$BUILD/logs"
LIBS="$(printf '%s:' "$MATHLIB_PROJECT"/.lake/packages/*/.lake/build/lib/lean)"
export LEAN_PATH="$BUILD:$ROOT:$PHYSICAL_FRAME_BUNDLE/.replay:$PHYSICAL_FRAME_BUNDLE:$FRAME_BUNDLE/.replay:$FRAME_BUNDLE:$DISPLACEMENT_BUNDLE/.replay:$DISPLACEMENT_BUNDLE:$INSTRUCTION_BUNDLE/.replay:$INSTRUCTION_BUNDLE:$CYCLIC_BUNDLE/.replay:$CYCLIC_BUNDLE:$OPEN_COLOR_BUNDLE/.replay:$OPEN_COLOR_BUNDLE:$BOREL_BUNDLE/.replay:$BOREL_BUNDLE:$REFERENCE_BUNDLE/.replay:$REFERENCE_BUNDLE:$REPAIR_BUNDLE/.replay:$REPAIR_BUNDLE:$CURVATURE_BUNDLE/.replay:$CURVATURE_BUNDLE:$COMPONENT_BUNDLE/.replay:$COMPONENT_BUNDLE:$GENERATED_BUNDLE/.replay:$GENERATED_BUNDLE:$WICK_BUNDLE/.replay:$WICK_BUNDLE:$OWNER_BUNDLE/.replay:$OWNER_BUNDLE:$WINDOW_BUNDLE/.replay:$WINDOW_BUNDLE:$BASE_BUNDLE/.replay:$BASE_BUNDLE:$LIBS"
while IFS= read -r module; do
    test -n "$module" || continue
    rel="${module//./\/}"
    mkdir -p "$BUILD/$(dirname "$rel")"
    "$LEAN_BIN" -j1 --trust=0 -DwarningAsError=true --root="$ROOT" -o "$BUILD/$rel.olean" "$ROOT/$rel.lean" >"$BUILD/logs/$module.log" 2>&1 || { cat "$BUILD/logs/$module.log"; exit 1; }
    if grep -E 'sorryAx|error:|warning:' "$BUILD/logs/$module.log"; then exit 1; fi
    printf 'PASS %s\n' "$module"
done <"$ROOT/ORDER.txt"
