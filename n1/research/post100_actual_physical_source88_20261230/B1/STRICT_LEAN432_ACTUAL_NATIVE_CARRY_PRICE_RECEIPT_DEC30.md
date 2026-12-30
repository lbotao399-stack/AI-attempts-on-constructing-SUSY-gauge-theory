# Actual native compact coarse carry and physical pull: clean Lean 4.32 PASS4

Compiler Lean4.32.0 commit8c9756b28d64dab099da31a4c09229a9e6a2ef35, Mathlib81a5d257c8e410db227a6665ed08f64fea08e997. Same actual already clean native U01/chord/RowsBuild/Pointwise/Binding dependencies.
```sh
D=$PWD/b1-native432; P=$PWD/referee-exact/run/project
L=$PWD/referee-exact/run/elan/toolchains/leanprover--lean4---v4.32.0/bin/lean
export LEAN_PATH="$D:$(printf '%s:' "$P"/.lake/packages/*/.lake/build/lib/lean)"
N=OriginalActualPhysicalCarryPrice851
"$L" -j1 --trust=0 -DwarningAsError=true --root="$D" -o "$D/$N.olean" "$D/$N.lean" > "$D/$N.v432-v9.log" 2>&1
```
Observed strict EXIT0 sequential session96707 proceeded to native selector ball. Exact SHA256:
- source 4b75007b8c09a6253d2986523373860220b853f75052383a9c5eb02834855fde
- log 7b86f712751c9b77d936ebc5c34ed3813beb7480bd77cccdf34d0f5b7bdcc4ff
- object d2f378dece6c76f334ccfdb35a766b3e7361f99a83ee65174aadad09903cb273

Four ordinary axiom reports [propext, Classical.choice, Quot.sound]: clamp_mul_le, directClampAbs, evalCarryAbs, evalPullAbs. Literal actual native coarse direct clamp group chord and actual secondary mask; retained actual ell weighted row and exact true compact curvature bound, false mask zero, thus actual carry sup. Bound physical M pull on the same actual fine/noise row via literal M row absolute sum. Earlier first runs all 4 ordinary but unused instances/hypotheses lint; final explicit omissions/unused binder spelling fixed. No independent physical vector amplitude, no altered selector, no unproved numerical M or ell path cap inferred. This pays actual carried vector and physical pull leaf under the primary path row bounds, not full (12.9) or score.
