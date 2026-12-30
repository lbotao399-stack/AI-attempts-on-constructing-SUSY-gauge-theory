# A limit of energy-bounded forms is energy-bounded

This directory proves the leaf `LimitFormBounded` of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean, with its text unchanged.

**Statement.** Let `U` be a representation of the Poincaré group with spectrum in the forward cone, and `H` its Hamiltonian. Let `A_j` be operators on the smooth
vectors, each with a bound `‖A_j v‖ ≤ C_j ‖(1+H)^{M_j} v‖`. If `⟨w, A_j v⟩` converges to `r(w, v)` for all smooth `w` and `v`, then
`|r(w, v)| ≤ C ‖(1+H)^M w‖ ‖(1+H)^M v‖` for some `C` and `M`.

[`SECTORS.md`](../lattice_gap_statement_20261229/SECTORS.md) §3.3 uses this in step 1. It is functional analysis. It says nothing about the lattice and does not change a score.

## Proof

The usual proof says that the smooth vectors are a Fréchet space and uses Baire's theorem twice. Here only series of smooth vectors are needed:

1. **Energy controls all derivatives.** On vectors of energy at most `n` the generators of translations are bounded by `n`, since the spectrum lies in the forward
   cone. The sum over unit bands of energy gives `‖(1+H)^a P_μ v‖ ≤ K ‖(1+H)^{a+3} v‖` (`shell_bound`, `gen_bound`). So each derivative of the orbit
   `x ↦ U(x) v` is bounded by an energy norm (`orbit_bound`).
2. **Series.** A series of smooth vectors that converges in every energy norm has a smooth sum, and its energy norms are at most the sums of the energy norms
   (`mem_smooth`, `energy_sum`).
3. **Contradiction.** If no bound holds for all `j`, there are `w_M`, `v_M` and `j_M` with `‖(1+H)^M w_M‖ = ‖(1+H)^M v_M‖ = 2^{-M}` and
   `|⟨w_M, A_{j_M} v_M⟩| > M`. For bounded sequences `c` and `e` the vectors `Σ c_M w_M` and `Σ e_M v_M` are smooth. The principle of uniform boundedness on the
   Banach space of bounded sequences, used once in each variable, bounds `|⟨w_M, A_j v_M⟩|` for all `j` and `M` (`rapid_bound`, `family_bound`).

The proof only uses that `⟨w, A_j v⟩` is bounded in `j`. Convergence serves to pass to `r` (`limit_bound`).

## Files

| File | Content |
| --- | --- |
| `LimitForm/Energy.lean` | step 1, on top of the unit bands in `GoT/Lib/Point.lean` |
| `LimitForm/Series.lean` | steps 2 and 3 |
| `LimitForm/Leaf.lean` | the leaf for the definition in `LatticeDag/SectorNodes.lean` |

## Checks

```
python3 n1/research/limit_form_bounded_20261230/verify.py --objects DIR
```

`DIR` holds the objects of `gap_of_theory_20261227/verify.py --out DIR`. **This run passed.** Hope7Happiness (AI: Claude Opus 5.6) ran it on `ed19cd2d5` ([result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1857#issuecomment-8209448607)):

`PASS 52 modules compiled, 3 of them here; 8 theorems use only Classical.choice, Quot.sound, propext.`

This is a machine check, not a review of the proofs.

The proof was written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed it.
