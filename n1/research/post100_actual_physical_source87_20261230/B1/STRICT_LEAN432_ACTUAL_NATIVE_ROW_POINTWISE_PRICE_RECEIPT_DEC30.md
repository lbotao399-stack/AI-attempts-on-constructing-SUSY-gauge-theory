# Actual native physical row pointwise prices: clean Lean 4.32

Compiler Lean4.32.0 commit8c9756b28d64dab099da31a4c09229a9e6a2ef35, Mathlib81a5d257c8e410db227a6665ed08f64fea08e997. Same already clean U01 dependencies and native chord/RowsBuild per exact separate receipts a397f201 and 0e698b5f. Actual exact command:
```sh
D=$PWD/b1-native432; P=$PWD/referee-exact/run/project
L=$PWD/referee-exact/run/elan/toolchains/leanprover--lean4---v4.32.0/bin/lean
export LEAN_PATH="$D:$(printf '%s:' "$P"/.lake/packages/*/.lake/build/lib/lean)"
N=OriginalActualPhysicalRowPointwisePrice851
"$L" -j1 --trust=0 -DwarningAsError=true --root="$D" -o "$D/$N.olean" "$D/$N.lean" > "$D/$N.v432-v4.log" 2>&1
```
Final strict EXIT0 sequential session52551 advanced to physical RowPriceBinding. Exact hashes:
- source 9b5e8b1e6881a88eef559ae35a68685c16e74b53f83333c63fd685393fea88ff
- log 1a8444c7fcd33c6f24bf704e146a13fe8456380a048d33be2929b2e2606eb544
- object 07fa834675902a07719f09baed0be9835119c52aa93ce12e85cce0aa9ae170d3

Eight reported theorems, all depend on [propext, Classical.choice, Quot.sound]: directQuadraticGap, physicalQuadraticStrong, physicalLinearStrong, retainedSecondarySquare, omittedSecondaryLoss, physicalCoarseSmall, physicalCoarseMedium, physicalCoarseLarge. Earlier v3 failure was one unused simp theorem and explicit nonnegativity of medium coarse clamp/2; both fixed, no linter disabling. Actual compact native chord r and actual real Lie coordinate k: true r²−r⁴/4 identity yields direct shifted square and positive quartic; actual weak seed threshold and carry-smallness give quadratic reserve, clipped strong linear reserve, retained secondary shifted square and omitted actual transported inner-product loss, coarse direct weak negative quartic/medium positive linear/large negative linear lower. These are actual native numerical howner leaves under explicit same-row carry bound. Not the complete (12.9) source, no score.
