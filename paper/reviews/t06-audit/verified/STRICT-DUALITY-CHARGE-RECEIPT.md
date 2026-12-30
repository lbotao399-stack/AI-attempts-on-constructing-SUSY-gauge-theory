# Exact c32c7cf author delta: isolated strict kernel replay PASS (two preliminary modules)

Author pin c32c7cf604695d1776e45e916c08ff5c53d679d8. Actual Git blob hashes preverified before replay:
- Paper/Duality.lean db3654fd10784439ae02621f71d2f5967607f324; SHA256 7479385f48a5449157e07d98d672ce05043c0e03a1dbd9c34d5b1c224b029a9f.
- Paper/Charge.lean 1cdcc83fde0b6cd94d30042e0ed64beeaff82255; SHA256 e58a9504b696cc9e06e837572b287ac15874dd2abd0299350f87e0dbdb9dae28.

Actual compiler Lean 4.32.0, x86_64-unknown-linux-gnu, commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, Release; exact shared pinned Mathlib cache and author baseline project imported. In isolated t11-receipt/paper-c32c7 root, baseline Paper objects symlinked to accepted shared author build directory to avoid Lean module-root shadowing. No author files modified. The exact command for each module:
    lean -j1 --trust=0 -DwarningAsError=true --root="$HERE" -o "Paper/$n.olean" "Paper/$n.lean"
with LEAN_PATH="$HERE:$P/.lake/build/lib/lean:<actual pinned package build/lib/lean paths>".
The process exited 0; terminal output collected directly after completion:
    PASS Paper.Duality 2026-12-30T12:22:39Z
    BEGIN Paper.Charge 2026-12-30T12:22:39Z
    PASS Paper.Charge 2026-12-30T12:24:45Z

Output object SHA256:
- Paper/Duality.olean fe22503f41230054b7a9bd05b31392913f85aacfb61b5da135bbaf8ca2b7f6e3
- Paper/Charge.olean cfff6152ea511c91a70aad876c79633a69bda665b3ec18cc9f0b48797aada0e0

This receipt records strict successful replay of these exact two files only, on the actual shared predecessor objects; no full clean-build, independent second kernel, later Step06/11 or current author head claim. Initial separate attempt failed only because Lean root shadowed Tame.olean; corrected via isolated object symlinks before the successful replay. All later c32 files await Theory baseline.
