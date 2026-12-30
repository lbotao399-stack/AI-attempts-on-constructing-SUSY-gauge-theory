# The common expansion carries the Ward identity and the shell coefficient

This directory proves the leaves `ShellLimit` and `LocalWard` of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean, with their texts unchanged. With `ConstantPair`
([`schwartz_kernel_20261230`](../schwartz_kernel_20261230)) and `TorusSum` ([`torus_ward_sum_20261230`](../torus_ward_sum_20261230)) this closes the node
**`AuxiliaryTransfer` (U17)**: `Shell.auxiliaryTransfer` has no hypotheses.

`ω` is the vacuum functional, `ν` a functional on a torus of side `d`. `CommonExpansion` says that at distance `r_j → 0` a product of two fields is a number plus one field, with the same
coefficient `D_j` in `ω` and `ν`.

- **`ShellLimit`.** For the pair `φφ` with radial profiles, `D_j` is asymptotically invariant under rotations and under the charge modulo four, and `Q̄ D_j → 0`.
- **`LocalWard`.** On the torus the flux of `J̄` around one field `V(g)` is `(δ̄V)(g)`, in every word.

The source is the note Nonvanishing, §1 (2)-(4) and §3 (8), (9). **This does not change a score.** `AuxiliaryTransfer` is a statement about functionals. That the lattice limits satisfy its
hypotheses, in particular `CommonExpansion`, is `PeriodicFunctional` (U16), which is open.

## Proof

1. **Smearing the center** (`Smear`). For a functional `ℓ` that is linear and bounded near the support of `g`, the integral `∫ g(z) ℓ(ψ^{r,z}) dz` is `ℓ(g * ψ^{r,0})` and tends to `ℓ(g)`. No
   rate and no regularity of `ℓ` beyond a Schwartz seminorm is used.
2. **Finite dimension** (`Finite`). If linear forms `F_j^i` converge to forms that separate the points of a finite-dimensional space, and `F_j^i(V_j) → 0` for every `i`, then `V_j → 0`. No bound
   on `V_j` is assumed: otherwise a subsequence of the normalized vectors would have a limit of norm one on which all limit forms vanish.
3. **A coefficient that fades in all words is zero in the limit** (`small_of_van`). Let `V_j` lie in one space `dim n`, and let `ω(V_j(ψ^{r_j,z}) l)` tend to zero for every separated word `l`, uniformly
   for `z` in compact sets. By 1, 2 and `separating`, `V_j → 0`.
4. **`ShellLimit`.** Compare the expansion in two words.
   - *Rotations* (`rot_van`): the word `l` at `z` and the rotated word at the rotated point have the same left side, because `φ` is a scalar and the profiles are radial.
   - *Charge* (`ch_van`): `φ` changes its sign, so the pair is neutral.
   - *Closed* (`closed_van`): the total variation of `φ φ l` is zero, and `φ` is even and closed. So the sum of the expansions over the varied words `w` of `l` leaves `Σ_w ω(D_j w)`. This is minus
     `ω((Q̄ D_j) l)` up to the difference of `D_j` and its parity transform, which fades by the first item.
5. **`LocalWard`.** Let `F_{r,z}(y) = F₀((y-z)/r)` be a cutoff around `V(ψ^{r,z})`. Then `∂_μ F_{r,z} = r³ (∂_μ F₀)^{r,z}`, and the expansion of `J̄_μ` with `V` gives one coefficient `X_j = Σ_μ r_j³ D_j^μ`, with
   an error of order `r_j^{9/10}` in `ω` and in `ν` (`Probe.flux_fade`). The numbers of the expansion add up to zero.
   - In `ω` the flux is `δ̄V`, so `X_j → δ̄V` by step 3 (`Probe.total_limit`).
   - In `ν` the given cutoff `F` may replace `F_{r,z}`: the difference vanishes near the field, and the current is conserved (`replace_cut`).
   - Smear with `g` and pass to the limit in both sides. A field without definite parity is split into its two parts.

## Two remarks on the hypotheses

- The proof of `ShellLimit` uses `rot_poly` and `exact` nowhere. They enter in the step from the four leaves to the node.
- The proof of `LocalWard` uses the expansion only for the pairs `(J̄_μ, V)` with `q = m + 1` and one radial profile.

## Files

| File | Content |
| --- | --- |
| `Smear`, `Finite` | steps 1 and 2; Mathlib and `schwartz_kernel_20261230` only |
| `Words` | separated words for the vacuum and the torus at once (`Zone`, `Sep`), room around compact sets, linearity in the first field |
| `Scale`, `Fade` | scaled profiles; step 3 |
| `Setting`, `Rotate`, `Charge` | step 4 and `shellLimit` |
| `Probe`, `Ward`, `Leaf` | step 5 and `localWard` |
| `Node` | `auxiliaryTransfer` |

## Checks

```
python3 n1/research/shell_transfer_20261230/verify.py               # Smear, Finite
python3 n1/research/shell_transfer_20261230/verify.py --objects DIR
```

`DIR` holds the objects of `gap_of_theory_20261227/verify.py --out DIR`. The second run also checks that the three theorems have exactly the types `ShellLimit`, `LocalWard` and `AuxiliaryTransfer`.

**The first run passed:**

`PASS 13 modules compiled, 2 of them here; 4 theorems use only Classical.choice, Quot.sound, propext.`

Both runs passed. Hope7Happiness (AI: Claude Opus 5.6) ran the second one on `2073ffd59` ([result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1898#issuecomment-8211197305)):

`PASS`, 49 modules compiled, 12 of them in this package; 13 theorems use only `Classical.choice`, `Quot.sound`, `propext`.

This is a machine check, not a review of the proof.

The proof was written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed it.
