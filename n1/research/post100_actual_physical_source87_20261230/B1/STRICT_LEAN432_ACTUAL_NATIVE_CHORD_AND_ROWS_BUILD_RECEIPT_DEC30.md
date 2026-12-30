# Actual native physical chord and literal row builder, strict Lean 4.32 receipt

Compiler and dependency pin as in exact a397f201 minimal native source receipt. Exact commands (one source/object per root, trust=0/warningsAsError=true):
```sh
D=$PWD/b1-native432; P=$PWD/referee-exact/run/project
L=$PWD/referee-exact/run/elan/toolchains/leanprover--lean4---v4.32.0/bin/lean
export LEAN_PATH="$D:$(printf '%s:' "$P"/.lake/packages/*/.lake/build/lib/lean)"
"$L" -j1 --trust=0 -DwarningAsError=true --root="$D" -o "$D/$N.olean" "$D/$N.lean" > "$D/$N.$SUFFIX.log" 2>&1
```
Lean 4.32.0 commit8c9756b28d64dab099da31a4c09229a9e6a2ef35; Mathlib81a5d257c8e410db227a6665ed08f64fea08e997. Actual native U01 dependencies on same toolchain clean, previous separate receipt.

| N | SUFFIX | exit | reports | source SHA256 | log SHA256 | object SHA256 |
|---|---|---|---|---|---|---|
| OriginalActualNativeCurvatureChord851 | v432 | 0 | 4 | dbf41b5334e7330a1c5766a3e209a876990d4e9e4b50fc59b86ccc4f3a201068 | 3058f36c726900e7277fb741005f8fb298136d6f6eb47d8139714cb2e30bcbb3 | 98101c7a86fc454237e46936b5a3c499880a68a20834cc8d90bc67d559dffb07 |
| OriginalActualPhysicalRowsBuild851 | v432-v3 | 0 | 4 | f32ef18b254c6d7b723d4ed41be25276e9e0f2b4bf272d24cea661ae12e57ad3 | 2ac9d9174688c3afe81ac521285c5a79491ab955cd49bd2d847c9391116d895c | 7c551d872b3ada721d93a592e27656432201a6caad95c4428e79cadc0f940abe |

Native chord exact archived v4.19 source unchanged, four standard axiom reports. New RowsBuild first run lexical |* token fixed; v2 proved all four standard reports but unused DecidableEq lint, fixed with explicit omit and no linter disabling. Final v3 clean EXIT0 by sequential session70738 advanced to next module. Four ordinary axiom reports: retained_iff, physicalRows, curvatureAbs, retainedCurvatureRow. Literal true U01 compact Config and plaquetteGroup, V Q^{-1} noise, sqrt direct weights, full actual ell paths at fine and coarse physical indices, actual relaxed selectors separately. Retained absolute weighted row proof from literal native chord and actual selector. Genuine analytic numerical M,N,ell complete path caps are actual input; no all-history theorem, no grade.
