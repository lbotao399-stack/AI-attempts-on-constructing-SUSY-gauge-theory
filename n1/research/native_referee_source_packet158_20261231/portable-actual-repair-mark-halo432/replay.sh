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
: "${FLAGGED_CORRECTION_BUNDLE:?Set FLAGGED_CORRECTION_BUNDLE to exact prior flagged correction owner bundle}"
test "$(sha256sum "$FLAGGED_CORRECTION_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "51607b5a36312955d3c2fad8d33ff74cd586c4422c53460a7c124ee90014a29a"
: "${SEED_WALK_BUNDLE:?Set SEED_WALK_BUNDLE to exact prior generated seed walk count bundle}"
test "$(sha256sum "$SEED_WALK_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "50f8ee1c8b9f375811d550ea03cd21b08adbf426b3c4cd371216166c9b6c5875"
: "${TYPED_SEED_BUNDLE:?Set TYPED_SEED_BUNDLE to exact prior actual typed chosen owner mass bundle}"
test "$(sha256sum "$TYPED_SEED_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "49f48540f7323325b03c2df1577832d06710a1ecc1ca1c76ab55834c17ea21d8"
: "${FLAGGED_RETURN_BUNDLE:?Set FLAGGED_RETURN_BUNDLE to exact prior actual flagged return scalar bundle}"
test "$(sha256sum "$FLAGGED_RETURN_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "700385fa8dfe1bae02807898e93588598ad2971a0e45edc5dc3a6a96ead14cb1"
: "${MANDATORY_ROOT_BUNDLE:?Set MANDATORY_ROOT_BUNDLE to exact prior chosen mandatory owner root bundle}"
test "$(sha256sum "$MANDATORY_ROOT_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "82e9eedccd167b3feeaeab14e7d4407426e740e35d939fcbed6c237c6befcfeb"
: "${RARE_ROOT_BUNDLE:?Set RARE_ROOT_BUNDLE to exact prior rare-root bundle}"
test "$(sha256sum "$RARE_ROOT_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "efc5758f70dc4a46a7bc13e651e2b4947939acd0920bf87c380b6326d4c363c4"
: "${FULL_FLAG_BUNDLE:?Set FULL_FLAG_BUNDLE to exact prior actual full selected flag reserve bundle}"
test "$(sha256sum "$FULL_FLAG_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "0496be9faf20903a65e819582dafb83a06a32b10e7a07b51ba37123fe34181e2"
: "${PHYSICAL_HISTORY_BUNDLE:?Set PHYSICAL_HISTORY_BUNDLE to exact prior physical child/conditional history bundle}"
test "$(sha256sum "$PHYSICAL_HISTORY_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "056f1b4fb9e00896dfd4348bfa3e1e962c87b184d134de2969d9d4377db6a549"
: "${AVERAGED_ALGEBRA_BUNDLE:?Set AVERAGED_ALGEBRA_BUNDLE to exact prior strict averaged column algebra}"
test "$(sha256sum "$AVERAGED_ALGEBRA_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "633f4b4afbf3c4565cf3e504ea52c26acebfd8bf1ba0b60ace4d1bd5e2f83fe5"
: "${AVERAGED_PRODUCER_BUNDLE:?Set AVERAGED_PRODUCER_BUNDLE to exact prior strict averaged counterterm producer}"
test "$(sha256sum "$AVERAGED_PRODUCER_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "991a439daa8986f2e1dea74de0d881c1dbdfdc13bd21ab8b031cf866293b2897"
: "${AVERAGED_TWOSTART_BUNDLE:?Set AVERAGED_TWOSTART_BUNDLE to exact prior strict averaged two-start producer}"
test "$(sha256sum "$AVERAGED_TWOSTART_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "5660d210ce6a4fcfd0bc3c87293771fd75d1d2640ae2d6c592c03eb75fbd6550"
: "${SYMRATIO_BUNDLE:?Set SYMRATIO_BUNDLE to exact prior strict symmetric ratio error algebra}"
test "$(sha256sum "$SYMRATIO_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "70edd91e811534b5e9ea3ca4ce86ba945df0af0d0bc2c7c21d0cf8e4aeec381e"
: "${SYMRATIO_WEIGHTED_BUNDLE:?Set SYMRATIO_WEIGHTED_BUNDLE to exact prior strict weighted symmetric ratio error}"
test "$(sha256sum "$SYMRATIO_WEIGHTED_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "cc216442972a47633220068198ffff724ad18f738cbfee539a557a929684168f"
: "${WICK_ALL_OUTPUT_BUNDLE:?Set WICK_ALL_OUTPUT_BUNDLE to exact prior strict actual Wick all-output}"
test "$(sha256sum "$WICK_ALL_OUTPUT_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "71cde3a5c49e22a495debf186d08bd163c909d2592a321d645189b1de1be2487"
: "${PRINCIPAL_ALIAS_BUNDLE:?Set PRINCIPAL_ALIAS_BUNDLE to exact prior strict actual principal alias cancellation}"
test "$(sha256sum "$PRINCIPAL_ALIAS_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "4b437f3b1eaa629c0dc5cac9ac83b57df8f23d1370b066254e96c3c4838ab2bc"
: "${CUMULATIVE_METRIC_BUNDLE:?Set CUMULATIVE_METRIC_BUNDLE to exact prior strict actual cumulative metric cancellation}"
test "$(sha256sum "$CUMULATIVE_METRIC_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "dc06e24ae02ce2825c4cda113dd94ed5b3e1b7dcd3d7953f4aaeddcd3a9dde59"
: "${STATIONARY_ALIAS_BUNDLE:?Set STATIONARY_ALIAS_BUNDLE to exact prior strict actual stationary alias cancellation}"
test "$(sha256sum "$STATIONARY_ALIAS_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "b3dfb909c5481e08383ab3fea533fc23354448323d6917afda71384746d925ea"
: "${BAND_BILINEAR_BUNDLE:?Set BAND_BILINEAR_BUNDLE to exact prior strict actual occupied band bilinear cancellation}"
test "$(sha256sum "$BAND_BILINEAR_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "1025bd8f5cb9687021d79c222faf2a233c3cc33871c3880e3df8bfe7a6db4823"
: "${REPAIR_LOCALITY_BUNDLE:?Set REPAIR_LOCALITY_BUNDLE to exact prior strict actual repair schedule locality}"
test "$(sha256sum "$REPAIR_LOCALITY_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "83988cfbd1c845e91df64e1617d03a7e83b7ca86a719661680bc86567115278c"
: "${LEAN_BIN:?Set LEAN_BIN to pinned Lean4.32.0}"
: "${MATHLIB_PROJECT:?Set MATHLIB_PROJECT to populated pinned Mathlib project}"
test "$("$LEAN_BIN" --githash)" = "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
test "$(git -C "$MATHLIB_PROJECT/.lake/packages/mathlib" rev-parse HEAD)" = "81a5d257c8e410db227a6665ed08f64fea08e997"
export BASE_BUNDLE WINDOW_BUNDLE OWNER_BUNDLE WICK_BUNDLE GENERATED_BUNDLE COMPONENT_BUNDLE CURVATURE_BUNDLE REPAIR_BUNDLE REFERENCE_BUNDLE BOREL_BUNDLE OPEN_COLOR_BUNDLE CYCLIC_BUNDLE INSTRUCTION_BUNDLE DISPLACEMENT_BUNDLE FRAME_BUNDLE PHYSICAL_FRAME_BUNDLE FLAGGED_CORRECTION_BUNDLE SEED_WALK_BUNDLE TYPED_SEED_BUNDLE FLAGGED_RETURN_BUNDLE MANDATORY_ROOT_BUNDLE RARE_ROOT_BUNDLE FULL_FLAG_BUNDLE PHYSICAL_HISTORY_BUNDLE AVERAGED_ALGEBRA_BUNDLE AVERAGED_PRODUCER_BUNDLE AVERAGED_TWOSTART_BUNDLE SYMRATIO_BUNDLE SYMRATIO_WEIGHTED_BUNDLE WICK_ALL_OUTPUT_BUNDLE PRINCIPAL_ALIAS_BUNDLE CUMULATIVE_METRIC_BUNDLE STATIONARY_ALIAS_BUNDLE BAND_BILINEAR_BUNDLE REPAIR_LOCALITY_BUNDLE LEAN_BIN MATHLIB_PROJECT
python3 - "$ROOT" "$BASE_BUNDLE" "$WINDOW_BUNDLE" "$OWNER_BUNDLE" "$WICK_BUNDLE" "$GENERATED_BUNDLE" "$COMPONENT_BUNDLE" "$CURVATURE_BUNDLE" "$REPAIR_BUNDLE" "$REFERENCE_BUNDLE" "$BOREL_BUNDLE" "$OPEN_COLOR_BUNDLE" "$CYCLIC_BUNDLE" "$INSTRUCTION_BUNDLE" "$DISPLACEMENT_BUNDLE" "$FRAME_BUNDLE" "$PHYSICAL_FRAME_BUNDLE" "$FLAGGED_CORRECTION_BUNDLE" "$SEED_WALK_BUNDLE" "$TYPED_SEED_BUNDLE" "$FLAGGED_RETURN_BUNDLE" "$MANDATORY_ROOT_BUNDLE" "$RARE_ROOT_BUNDLE" "$FULL_FLAG_BUNDLE" "$PHYSICAL_HISTORY_BUNDLE" "$AVERAGED_ALGEBRA_BUNDLE" "$AVERAGED_PRODUCER_BUNDLE" "$AVERAGED_TWOSTART_BUNDLE" "$SYMRATIO_BUNDLE" "$SYMRATIO_WEIGHTED_BUNDLE" "$WICK_ALL_OUTPUT_BUNDLE" "$PRINCIPAL_ALIAS_BUNDLE" "$CUMULATIVE_METRIC_BUNDLE" "$STATIONARY_ALIAS_BUNDLE" "$BAND_BILINEAR_BUNDLE" "$REPAIR_LOCALITY_BUNDLE" <<'VERIFY'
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

if [ ! -f "$REPAIR_LOCALITY_BUNDLE/.replay/OriginalActualRepairScheduleLocalReads851.olean" ]; then
    (cd "$REPAIR_LOCALITY_BUNDLE"; bash replay.sh)
fi
BUILD="$ROOT/.replay"; mkdir -p "$BUILD/logs"
LIBS="$(printf '%s:' "$MATHLIB_PROJECT"/.lake/packages/*/.lake/build/lib/lean)"
export LEAN_PATH="$BUILD:$ROOT:$REPAIR_LOCALITY_BUNDLE/.replay:$REPAIR_LOCALITY_BUNDLE:$BAND_BILINEAR_BUNDLE/.replay:$BAND_BILINEAR_BUNDLE:$STATIONARY_ALIAS_BUNDLE/.replay:$STATIONARY_ALIAS_BUNDLE:$CUMULATIVE_METRIC_BUNDLE/.replay:$CUMULATIVE_METRIC_BUNDLE:$PRINCIPAL_ALIAS_BUNDLE/.replay:$PRINCIPAL_ALIAS_BUNDLE:$WICK_ALL_OUTPUT_BUNDLE/.replay:$WICK_ALL_OUTPUT_BUNDLE:$SYMRATIO_WEIGHTED_BUNDLE/.replay:$SYMRATIO_WEIGHTED_BUNDLE:$SYMRATIO_BUNDLE/.replay:$SYMRATIO_BUNDLE:$AVERAGED_TWOSTART_BUNDLE/.replay:$AVERAGED_TWOSTART_BUNDLE:$AVERAGED_PRODUCER_BUNDLE/.replay:$AVERAGED_PRODUCER_BUNDLE:$AVERAGED_ALGEBRA_BUNDLE/.replay:$AVERAGED_ALGEBRA_BUNDLE:$PHYSICAL_HISTORY_BUNDLE/.replay:$PHYSICAL_HISTORY_BUNDLE:$FULL_FLAG_BUNDLE/.replay:$FULL_FLAG_BUNDLE:$RARE_ROOT_BUNDLE/.replay:$RARE_ROOT_BUNDLE:$MANDATORY_ROOT_BUNDLE/.replay:$MANDATORY_ROOT_BUNDLE:$FLAGGED_RETURN_BUNDLE/.replay:$FLAGGED_RETURN_BUNDLE:$TYPED_SEED_BUNDLE/.replay:$TYPED_SEED_BUNDLE:$SEED_WALK_BUNDLE/.replay:$SEED_WALK_BUNDLE:$FLAGGED_CORRECTION_BUNDLE/.replay:$FLAGGED_CORRECTION_BUNDLE:$PHYSICAL_FRAME_BUNDLE/.replay:$PHYSICAL_FRAME_BUNDLE:$FRAME_BUNDLE/.replay:$FRAME_BUNDLE:$DISPLACEMENT_BUNDLE/.replay:$DISPLACEMENT_BUNDLE:$INSTRUCTION_BUNDLE/.replay:$INSTRUCTION_BUNDLE:$CYCLIC_BUNDLE/.replay:$CYCLIC_BUNDLE:$OPEN_COLOR_BUNDLE/.replay:$OPEN_COLOR_BUNDLE:$BOREL_BUNDLE/.replay:$BOREL_BUNDLE:$REFERENCE_BUNDLE/.replay:$REFERENCE_BUNDLE:$REPAIR_BUNDLE/.replay:$REPAIR_BUNDLE:$CURVATURE_BUNDLE/.replay:$CURVATURE_BUNDLE:$COMPONENT_BUNDLE/.replay:$COMPONENT_BUNDLE:$GENERATED_BUNDLE/.replay:$GENERATED_BUNDLE:$WICK_BUNDLE/.replay:$WICK_BUNDLE:$OWNER_BUNDLE/.replay:$OWNER_BUNDLE:$WINDOW_BUNDLE/.replay:$WINDOW_BUNDLE:$BASE_BUNDLE/.replay:$BASE_BUNDLE:$LIBS"
while IFS= read -r module; do
    test -n "$module" || continue
    rel="${module//./\/}"
    mkdir -p "$BUILD/$(dirname "$rel")"
    "$LEAN_BIN" -j1 --trust=0 -DwarningAsError=true --root="$ROOT" -o "$BUILD/$rel.olean" "$ROOT/$rel.lean" >"$BUILD/logs/$module.log" 2>&1 || { cat "$BUILD/logs/$module.log"; exit 1; }
    if grep -E 'sorryAx|error:|warning:' "$BUILD/logs/$module.log"; then exit 1; fi
    printf 'PASS %s\n' "$module"
done <"$ROOT/ORDER.txt"
