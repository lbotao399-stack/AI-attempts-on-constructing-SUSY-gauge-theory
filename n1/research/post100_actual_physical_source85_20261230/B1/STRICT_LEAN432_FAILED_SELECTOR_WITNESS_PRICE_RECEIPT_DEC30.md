# Exact Lean 4.32 failed physical selector witness price (four reports)

Author B1 source lane, Li Botao operator, 2026-12-30 UTC. No score or complete physical row/owner claim. Exact restored compiler Lean 4.32.0 commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997. Isolated direct replay command:

```bash
L=${WORKSPACE}/referee-exact/run/elan/toolchains/leanprover--lean4---v4.32.0/bin/lean
P=${WORKSPACE}/referee-exact/run/project
D=${WORKSPACE}/b1-native432
export LEAN_PATH="$D:$(printf '%s:' "$P"/.lake/packages/*/.lake/build/lib/lean)"
N=OriginalActualFailedSelectorWitnessPrice851
"$L" -j1 --trust=0 -DwarningAsError=true --root="$D" -o "$D/$N.olean" "$D/$N.lean" > "$D/$N.v432-v3.log" 2>&1
```

Actual command final exit **0**. Source SHA256 3065447bffacc5f1278785c7eccccda3c849128b80e82899339adda1a8a0aee7; log SHA256 31ee8680286944cbfdffcbb6a68be08a29ed8cce69685791855e1fc418662579; object SHA256 fe8b273a61d0f215f37a72501962f97ec88f94e20e7164c950c19912d575f82e. Only standard axioms [propext, Classical.choice, Quot.sound] for four declarations one_log_four_le, failed_has_strong_witness, failed_count_weighted, failed_count_t2_price. Earlier parser/import/lint versions not credited. B7 independent static scope accepted exact final source and log, no separate replay.

Literal original relaxed selector failure (not numerical row zero) yields actual incident strong witness r_z>t and actual bound d(p,z)≤rsel log(r_z/t), under actual nonnegative distance and positive thresholds. Exact finite inequality (1+log x)^4≤256x for x≥1. Count all failed sites by union of these true witness balls; from the original native four-dimensional physical ball-cardinality bound C(1+R)^4 obtain failed_count*t²≤256 C max(1,rsel)^4 t∑_{true strong z} r_z. Thus the true count loss has linear strong tr price, not uncut quadratic tail. This proves scalar/count part from native ball-cardinality, not the actual native ball donor itself, pre-L M-pull or full physical owner energy reserve. No physical history or all-depth closure is inferred.
