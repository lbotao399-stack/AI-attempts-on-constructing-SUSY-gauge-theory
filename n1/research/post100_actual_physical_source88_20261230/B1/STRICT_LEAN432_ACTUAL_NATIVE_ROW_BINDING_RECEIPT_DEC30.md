# Actual native row evaluator binding: clean Lean 4.32 PASS6

Compiler Lean4.32.0 commit8c9756b28d64dab099da31a4c09229a9e6a2ef35, Mathlib81a5d257c8e410db227a6665ed08f64fea08e997. Same already clean U01/chord/RowsBuild/PointwisePrice dependencies per a397f201,0e698b5f,f3c944de receipts.
```sh
D=$PWD/b1-native432; P=$PWD/referee-exact/run/project
L=$PWD/referee-exact/run/elan/toolchains/leanprover--lean4---v4.32.0/bin/lean
export LEAN_PATH="$D:$(printf '%s:' "$P"/.lake/packages/*/.lake/build/lib/lean)"
N=OriginalActualPhysicalRowPriceBinding851
"$L" -j1 --trust=0 -DwarningAsError=true --root="$D" -o "$D/$N.olean" "$D/$N.lean" > "$D/$N.v432-v7.log" 2>&1
```
Observed strict EXIT0 sequential session22041 proceeded to CarryPrice. SHA256:
- source d73ee0914c8d672e6c27ae5be471d734bcac32b053650aab4865921a8819d149
- log df3588e346f9bd70ce3bf40b46d42a88ce6d25003ae2bf8ddab6dd60b541f4cf
- object 10fee33affd03fff819cb09c1d94a83dde1e0e0659f1e15cc31396e51d55d8bd

Six printed theorems each [propext, Classical.choice, Quot.sound]: fineRowActual, noiseRowActual, coarseRowActual, evalFineRow, evalNoiseRow, evalCoarseRow. Actual physical Rows from native compact U01 Config fields and actual predictor Q-bond noise, mask and complete numerical ell,M,N arrays. Exact direct+secondary split for fine, direct noise, exact coarse secondary cancellation for BOTH mask values, actual coarse native direct price; evaluate on typed actual native input, not independent supplied scalar E(label). Prior v4–v6 failures: elementary ring finish for secondary cancellation, unused instance/simp/tactic sequence lints and explicit omit doc-comment position; final v7 clean. No claimed independent M,N path construction or full owner energy/normalization; no grade.
