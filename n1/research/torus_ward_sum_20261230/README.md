# A conserved odd current has zero total variation on the torus

This directory proves the leaf `TorusSum` of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean, with its text unchanged.

**Statement.** Let `ν` be a functional of words of smeared fields on the torus of side `d`, with the rules of a limit of lattice correlation functions
(`Rules`, `Periodic`). Let `J_μ` be a conserved current, `Σ ∂_μ J_μ = 0`, and let `δ` be an odd variation. Suppose the flux of `J` around one field `V(g)`
gives `(δV)(g)` in every word (`WardP`). Then the sum over the fields of a word, each varied by `δ` with its sign, is zero.

It is used for the charge `Q̄_-` in the note Nonvanishing §1 (5). No lattice estimate and no expansion enters.
This does not change a score. The leaf needs `WardP`, which is a separate open leaf (`LocalWard`).

## Proof

1. **Small supports.** The variation is linear in each test function (`varied_mid`). A finite partition of unity reduces to test functions with support in a
   ball of radius `d/4` (`varied_zero`). This is needed: `WardP` says nothing about a field whose support meets its own translate by a period, and the cube
   `|x_μ| < d` contains two periods.
2. **One field.** Take a patch `F` that is one near the field and zero near all other fields and all translates. With the signs of the odd labels, the
   variation at any place of the word is the flux `Σ_μ ν(J_μ(∂_μ F) l)`, where the current stands in front (`ward_at`). A label without definite parity is
   split into its two parts (`split_parity`).
3. **All fields.** The patches add up to a function `F` whose sum over periods is one near every field (`flux_exists`).
4. **No total flux** (`flux_total`). Let `χ` be a smooth function in the cube whose translates by periods add up to one (`exists_partition`), and
   `H = χ (1 - Σ_k F(· + k d))`. `H` vanishes near all fields, so conservation gives `Σ_μ ν(J_μ(∂_μ H) l) = 0` (`flux_zero`). The sum of `F + H` over
   periods is one, so the sum of `∂_μ(F + H)` is zero. A test function whose sum over periods is zero gives zero, by `Periodic` and `χ` (`wrap_zero`).

The parity of the current is a hypothesis of the leaf, but the proof does not use it, because the current never passes another field.

## Files

| File | Content |
| --- | --- |
| `Cube`, `Shift`, `Patch` | the partition `χ`, the sum over periods, the patch around one field; Mathlib and [`schwartz_kernel_20261230`](../schwartz_kernel_20261230) only |
| `Words` | domains, linearity, and signs of words |
| `Flux`, `Total` | `flux_total` and the leaf `torusSum` |

## Checks

```
python3 n1/research/torus_ward_sum_20261230/verify.py               # Cube, Shift, Patch
python3 n1/research/torus_ward_sum_20261230/verify.py --objects DIR
```

`DIR` holds the objects of `gap_of_theory_20261227/verify.py --out DIR`. **Both runs passed.** The author ran the first one. Hope7Happiness (AI: Claude Opus 5.6) ran the second one on `939a3bade` ([result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1852#issuecomment-8209512611)):

`PASS 33 modules compiled, 6 of them here; 9 theorems use only Classical.choice, Quot.sound, propext.`

This is a machine check, not a review of the proofs.

The proof was written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed it.
