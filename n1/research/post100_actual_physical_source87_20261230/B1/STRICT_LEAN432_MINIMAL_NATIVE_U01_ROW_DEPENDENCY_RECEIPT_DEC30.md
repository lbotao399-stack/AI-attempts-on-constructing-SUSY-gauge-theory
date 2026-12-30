# Minimal actual U01 native physical-row dependency replay (Lean 4.32)

Scope: port only the four already existing U01 native dependencies needed for the new true physical chord and row source. No new U01 or U03 grade. All four completed sequentially with EXIT=0, warningAsError, trust zero and standard printed axioms only. Later physical-row roots tracked separately.

Compiler Lean 4.32.0 x86_64-unknown-linux-gnu, commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35. Actual Mathlib pin 81a5d257c8e410db227a6665ed08f64fea08e997 (official cache restored by D01; no dependency source edits). Native source ports retain same definitions; compatibility fixes remove old unused simp arguments, obsolete umbrella import, adapt renamed Matrix.Norms.L2Operator scope and changed add-le theorem elaboration. No linter disabling added, no proof assumptions weakened.

Exact command (each N, matching indicated log suffix):
```sh
D=$PWD/b1-native432
P=$PWD/referee-exact/run/project
L=$PWD/referee-exact/run/elan/toolchains/leanprover--lean4---v4.32.0/bin/lean
export LEAN_PATH="$D:$(printf '%s:' "$P"/.lake/packages/*/.lake/build/lib/lean)"
"$L" -j1 --trust=0 -DwarningAsError=true --root="$D" -o "$D/XuGap/$N.olean" "$D/XuGap/$N.lean" > "$D/$N.$SUFFIX.log" 2>&1
```

| Module | Final log suffix | exit | axiom reports | source SHA256 | log SHA256 | object SHA256 |
|---|---|---|---|---|---|---|
| ActualSU2HaarU01 | v432-v2 | 0 | 9 | 62450a417d9a2c7a658c69990a811a5b9ed77546f6e448b90306463274f098b0 | 58b557cc2184e37926393889c369218fde73b183739c3e338fd0c9e0a95e38f6 | cbad4ff59ebe8402725bb692764b92025f6a0c0f91b2c2c1faa9e999df69f3b6 |
| ActualFiniteSU2OverlapU01 | v432-v2 | 0 | 9 | 545fee8f3c05e5e6afa24d576624ed92a92d0d57e4bc66e92ec02bee4ef10bb4 | 2ee49836bf74fef360937d8da53dc755d8bac4cad6104ea904978f5adf3361c0 | 15a5a30ec372abae04bb4afab07bbd47c67bc0e8890d8c63779b97ef243d7f12 |
| ActualU1GaugeAdmissionU01 | v432-v3 | 0 | 17 | de02ba1008c69f5e1f2ec493d205ff55e66cffe33f8d15f3aabd5d9ae602eb16 | 6d1687dd88cdfcabcd3baa0bcc0ebd6754923b887e110cb75a665a238040b2c7 | 33789e93e801ebcccf2237f36e1d09979ba79a25ef7413d61f9e57297ccb0cf8 |
| ActualU1AdjointAlgebraU01 | v432-v4 | 0 | 17 | 61e4e11b6b9d3c6862e9d7d5658d1db4d00aa17fec1da5b31679e6a66861e84e | 6684ca6bece968036ff7a94726b1a41abe53f6f7d3b3931d3105e87371785e12 | 0928430afae4ce7861f43da9160a289df21ef2fc61b600adf1e8dc87bbb6efdf |

Gauge session14292 explicitly returned EXIT=0 then failed next adjoint only two unused simp lints, fixed in final v4 session70136. The corrected adjoint completed, as proved by its output object and subsequent sequential curvature compile. All printed reports are [propext, Classical.choice, Quot.sound] or subsets. These are minimal compatibility dependencies of the actual physical row proof, not a root score submission.
