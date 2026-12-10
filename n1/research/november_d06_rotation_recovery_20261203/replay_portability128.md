# R128 exact source-pin portability and historical AP snapshot

D06 Issue #300 / PR #303; Renko6626, native Dot root. The independent reviewers froze their mathematical proof and finite test files in the round workspace. Before publication into the existing flat task directory the root adjusted only the exact pinned-file lookup of several scripts, keeping all source digest strings and scientific test fixtures. The plane reviewer test also checks the exact script it replays: its script digest was updated to the final portable author script, with every other assertion unchanged. The mathematical reviewer notes retain the original frozen hash for attribution.

Frozen version -> final portable version:
- verify_plane128.py: 00860f1f220825f081ccffd9609e835438094bfe -> 9b3f0038db6ae7d3b5df15789b0ba2a7486a7957
- verify_plane_review128.py: c0bebb5a523c06e7889226f893b5b980c0b087ee -> 72bddaa59d1d37ee0d0b21d802190d29ae8480d1
- verify_screw128.py: d3764f85eaf6a1ccee7d477b0f7ee5a4f5c59407 -> d1521cfde5bcd89e29bcc5c78cefc6a3d99f9ee3
- verify_screw_review128.py: 70844512f597f4f7b20937e90fba0561c0424d21 -> e3afb5760679f049f27ce09296a526981fcd35a9
- verify_screw_density_review128.py: b4893affd824c4af1b515bfe9775d9f0d51d6921 -> a1b1a8f6a3464b6a1438e9c253a809e8c723eb90
- verify_ward_derivative_review128.py: 594be3fbd64339f24fc985203fc604a509887b3d -> f3fccfe3984994bcae49c3d790b29b92ffca38b8

The original pin lookup prefers the committed flat file, with round-directory fallback. For historical source blobs present elsewhere in the input tree, the exact repository-relative paths are accepted:
- 75324f1cb1179284b54652d2eb2dc8f16e2087a5: archive/dormant_routes/native_25_26/stage25_20261124/source_transfer_theorem.md
- e43f6139774cd87ca54f764fa8f9705667c8726c: n1/research/continuum_20261124/all_slab_majorana_transfer.md
- f2f17d338387bba7ef075c905fcffe116fae9151: n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/strict_subpole_mass_derivatives/input/critical_mass_subpole_signed_chessboard.md

One historical all-AP reflection source blob was absent from the input root tree at 85fe1aad3cef516021f3c8bfdd5eda1a0b3ecc09. The root fetched **the original file** n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md at PR53's pinned commit 548321c0d44bf166c895ad11d69bf25978425a54 and verified its Git blob be98d82487246de323997d672db2f502a037ea08. The file source_pin_all_ap_reflection_be98.md is a byte-identical source snapshot of that same blob; it is not a new research result and its relative Markdown links refer to the historical source location. This is included only to allow the exact test to replay without historical branch availability. The local historical SHA-named connector caches may have one added retrieval newline; the portable verifier accepts trimming that single byte only when the resulting blob hash is exactly the declared original digest.

All final exact tests are replayed in a flat staging copy with 21 exact older source files matched to the **actual** input tree plus current-round files including the historical AP snapshot. Strict Lean is separately executed on the real Lean 4.36/mathlib installation. These are finite-component receipts, not repo-wide CI or proof of analytic convergence or D06 closure.
