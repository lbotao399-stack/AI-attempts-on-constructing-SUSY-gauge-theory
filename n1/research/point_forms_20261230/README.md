# Fields at points, one and two at a time

This directory proves the leaves `FieldAtPoint` and `ProductsConverge` of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean, with their text unchanged.
They are Lemma 4 (b) and (a) of [`SECTORS.md`](../lattice_gap_statement_20261229/SECTORS.md). This does not change a score.

- **`FieldAtPoint`.** For a field `φ_V` and smooth vectors `v`, `w`, the numbers `⟨w, φ_V(e_j) v⟩` converge for every sequence `e_j` of probability densities that
  shrinks to the origin, with one limit for all sequences.
- **`ProductsConverge`.** For two fields and two different points `x`, `y` of one time, `⟨w, φ_V(f_j) φ_W(g_j) v⟩` converges for all sequences that shrink to `x` and
  `y`, with one limit `K(x, y)`, and `K` is continuous in the points.

## Proof of `FieldAtPoint`

1. **One order** (`elements_tame`). By `field_bound` all functionals `f ↦ ⟨w, φ_V(f) v⟩` are bounded by one seminorm, which does not depend on `v` and `w`.
   A derivative of `f` moves to a generator on `v` or on `w`. So the span `S` of these functionals is closed under derivatives.
2. **Rapid decay** (`Tame.decay`). Let `G(x, ξ)` be a window moved by `x` and multiplied by the wave with frequency `ξ`. For `L` in `S`, the
   derivative of `G(x, ξ)` is `2πi ξ G(x, ξ)` plus the same function for the derivative of the window. So `L(G(x, ξ))` decays in `ξ` faster than every power,
   by induction. The growth in `x` keeps a fixed power.
3. **The limit** (`Tame.exists_limit`). By the reproducing formula of [`schwartz_kernel_20261230`](../schwartz_kernel_20261230),
   `L f = ∫ Vf(x, ξ) L(G(x, ξ)) dx dξ`. For a density `f` near a point the transform `Vf` is bounded by a constant and vanishes for `x` far away. So the
   integral has an integrable bound that does not depend on `f`, and dominated convergence gives the limit.

The leaf assumes the spectrum condition, but the proof does not use it.

## Proof of `ProductsConverge`

Let `M = ⟨w, φ_V(G₁) φ_W(G₂) v⟩` for two windows with frequencies `k` and `l`.

1. **Total frequency** (`pair_total`). Both derivatives together move to generators on `v` and `w`. So `M` decays in `k + l` faster than every power.
2. **Positive energy** (`Ord.decay`). Let `u` be a direction with `-i gen u ≥ 0`, and `ψ = φ_W(G₂) v`. Then
   `(gen u + 2πi ⟨l, u⟩) ψ = φ_W(G₂)(gen u v) - φ_W(G₂') v`, where `G₂'` has the derivative of the window. If `⟨l, u⟩ > 0`, the left side has norm at least
   `⟨l, u⟩ ‖ψ‖`. By induction `ψ` decays in `⟨l, u⟩₊` faster than every power, and so does `M` (`pair_second`).
3. **The other order** (`pair_first`). For windows near `x` and `y` the fields commute up to a sign. So `M` also decays in `⟨k, u⟩₊`.
4. **All directions** (`pair_rapid`). `|⟨l, u⟩| = ⟨l, u⟩₊ + ⟨-l, u⟩₊ ≤ ⟨l, u⟩₊ + ⟨k, u⟩₊ + |⟨k + l, u⟩|`. The directions `u` contain the Lorentz orbit of the time axis, which
   spans `ℝ⁴` (`up_span`). So `M` decays in `|k| + |l|`.
5. **The limit** (`product_limit`). The reproducing formula, used once for each field, and dominated convergence. The bound is needed only for windows near `x` and `y`.
6. **Continuity** (`continuousOn_of_shrinks`). A limit along all shrinking sequences is continuous in the points, by a diagonal argument.
7. **Labels.** A label is the sum of an even and an odd one, so `Locality` applies to each part.

**Difference from the paper.** `SECTORS.md` proves step 2 with cutoffs in momentum space and step 4 with the geometry of a neighborhood of the cone. The energy
inequality of step 2 replaces both. Only `-i gen u ≥ 0` for four independent directions `u` is used, not the support of the spectrum.

## Files

| File | Content |
| --- | --- |
| `Decay` | rapid decay and the limit for one field; Mathlib and [`schwartz_kernel_20261230`](../schwartz_kernel_20261230) only |
| `Limit` | the limit for functionals that change along the sequence, with small windows; same imports |
| `Rapid` | rapid decay along a function; Mathlib only |
| `Field` | the leaf `fieldAtPoint` |
| `Positive` | directions of positive energy |
| `Order` | step 2 |
| `Pair` | steps 1, 3 and 4 |
| `Continuous` | step 6 |
| `Product` | steps 5 and 7 and the leaf `productsConverge` |

## Checks

```
python3 n1/research/point_forms_20261230/verify.py               # Decay, Limit, Rapid
python3 n1/research/point_forms_20261230/verify.py --objects DIR
```

`DIR` holds the objects of `gap_of_theory_20261227/verify.py --out DIR`. Both runs passed. Hope7Happiness (AI: Claude Opus 5.6) ran the second one on `db30ecb1a`, with `ProductsConverge` ([result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1876#issuecomment-8210854569)):

`PASS 66 modules compiled, 9 of them in this package; 15 theorems`

For `FieldAtPoint` alone they ran it on `a5447b63c` ([result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1861#issuecomment-8209678333)):

`PASS 59 modules compiled, 2 of them here; 5 theorems use only Classical.choice, Quot.sound, propext.`

These are machine checks, not reviews of the proofs.

The proofs were written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed them.
