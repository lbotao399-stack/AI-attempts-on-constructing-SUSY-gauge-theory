# Almost every sector has one vacuum

This directory proves the leaf `SectorVacuum` of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean, with its text unchanged: `OneVacuum.sectorVacuum : SectorVacuum` has no
hypotheses.

**Statement.** Let `C` be the central measure `μ` of a theory, with its projections `R E` (`Central`), and let `F a` be sectors whose expectation values, restricted to each measurable set `E`,
are `⟨Ω, R E · Ω⟩` (`FibreLaws`). Then for almost every `a` each translation-invariant vector of the sector `a` is a multiple of its vacuum `Ω_a`.

**This does not change a score.** The leaf is one of five leaves of the node `Disintegration`. The existence of the central measure (`CentralMeasure`) and of the sectors (`SectorFibres`) are its
premises here; both leaves are open, as are `SectorCharges` and `LorentzFixed`.

## Relation to the notes

The argument is the one of Schedule sectors (`overlap_schedule_sectors_dec26.md`), Theorem 3 (c), paragraph "Uniqueness" of section 4: the projection on the invariant vectors is a limit of means of
translations, so it decomposes, and by (12) there its parts are the projections on `Ω_a`. Here (12) is the clause `total` of `Central`.

There is one difference. The note uses means over cubes as functions of `H` and `P`, and a direct integral of Hilbert spaces. Here the means are powers of one smeared translation, and there is no direct integral:
all statements are about scalar products of words. The premises on the spectrum and on the Lorentz group (`Relativity`, `SpectrumIn forwardCone`) are not used.

## Proof

Let `P` be the projection on the translation-invariant vectors of the mixture and `P_a` the one of the sector `a`. For a combination `X` of words with compactly supported test functions let `XΩ` and `X_a` be
its vectors.

1. **Mean ergodic theorem** (`mean`). Take a test function `g ≥ 0` with `∫ g = 1` that is positive near zero, and `S = ∫ g(x) U(x) dx`. Then `‖S‖ ≤ 1`, and `S v = v` only if `U(x) v = v` for all `x`. So the averages
   of `S, S², …, Sⁿ` tend to the projection on the invariant vectors. Each power is a smear with a convolution power of `g`, the same in all sectors.
2. **The projection averages** (`proj_average`). `∫ ⟨X_a, Sᵏ X_a⟩ dμ = ⟨XΩ, Sᵏ XΩ⟩` is `average_smear` of the DAG package. The averages over `k` are bounded by `‖X_a‖²`, so by dominated convergence `∫ ‖P_a X_a‖² dμ = ‖P XΩ‖²`.
3. **The bound from the mixture** (`proj_le`). `P XΩ` lies in the closed span of the vectors `R E Ω`. These have the scalar products of the indicator functions in `L²(μ)`, and `⟨R E Ω, XΩ⟩ = ∫_E ⟨Ω_a, X_a⟩ dμ`. By the
   Cauchy–Schwarz inequality in `L²(μ)` (`gram`), `‖P XΩ‖² ≤ ∫ |⟨Ω_a, X_a⟩|² dμ`.
4. **Equality** (`proj_vec`). `Ω_a` is invariant with norm one, so `‖P_a X_a - ⟨Ω_a, X_a⟩ Ω_a‖² = ‖P_a X_a‖² - |⟨Ω_a, X_a⟩|² ≥ 0`. By 2 and 3 its integral is at most zero. So `P_a X_a = ⟨Ω_a, X_a⟩ Ω_a` for almost every `a`.
5. **All vectors.** Countably many `X` suffice for all sectors (`countableWords`), so one null set suffices, and then `P_a v = ⟨Ω_a, v⟩ Ω_a` for all `v`.

## Files

| File | Content |
| --- | --- |
| `Mean` | step 1, for any unitary representation of the translations |
| `Gram` | the inequality of step 3 in an abstract form; needs only Mathlib |
| `Leaf` | steps 2 to 5 and the theorem |

## Checks

```
python3 n1/research/sector_vacuum_20261230/verify.py                 # Gram only
python3 n1/research/sector_vacuum_20261230/verify.py --objects DIR
```

`DIR` holds the objects of `gap_of_theory_20261227/verify.py --out DIR`. The second run also checks that the theorem has exactly the type `LatticeDag.Sectors.SectorVacuum`.

Results with Lean 4.19.0 against the DAG package at `3b4b14310`, in this order:

```
PASS 1 modules compiled, 1 of them here; 1 theorems use only Classical.choice, Quot.sound, propext.
PASS 52 modules compiled, 3 of them here; 7 theorems use only Classical.choice, Quot.sound, propext.
```

This is a machine check, not a review of the proof.

The proof was written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed it.
