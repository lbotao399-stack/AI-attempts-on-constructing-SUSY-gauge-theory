# The supersymmetry charges of almost every sector

This directory proves the leaf `SectorCharges` of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean, with its text unchanged: `SectorCharge.sectorCharges : SectorCharges` has no
hypotheses.

**Statement.** Let a theory with charges `Q_α`, `Q̄_α` be given (`Operators`), whose charges kill every translation-invariant vector. Let `F a` be sectors over its central measure (`Fibres`). Then almost every sector has
charges on its smooth vectors, with the clauses of `ChargeLaws`: the adjoint, the algebra with the same number `a`, the Lorentz covariance, and the variation of every field.

**This does not change a score.** The leaf is one of five leaves of the node `Disintegration`. The charges of the mixture, the central measure and the sectors are premises here. That they exist is the content of other
leaves (`CentralMeasure`, `SectorFibres`, and the leaves about the lattice), which are open.

## Relation to the notes

The statement is Schedule sectors (`overlap_schedule_sectors_dec26.md`), Theorem 3 (b). The proof there passes the localized charges to the sectors and uses the bounds of Norm charges on them. The proof here is different and
shorter. It does not use localized charges, currents or direct integrals: the algebra itself bounds the charges by the energy.

## Proof

1. **The charges on words** (`Formal`). A charge acts on a word of fields by the rule for one field, `Q φ_V(h) = φ_{δV}(h) + φ_{(-1)^F V}(h) Q`, and kills the vacuum. So it is a derivation on formal combinations of words. The same holds
   for the momentum, with a derivative of the test function. The two derivations commute.
2. **A countable family** (`Family`). Countably many combinations of words are closed under the charges, the momentum and one more field from a countable set. They span a dense space in all energy norms of every sector.
3. **The relations in almost every sector** (`Almost`). A combination of words that is zero in the mixture is zero in almost every sector. This gives the algebra and the covariance on the family, for countably many
   Lorentz maps. The adjoint relation is integrated over a set `E` of sectors. There it says `⟨Y, R_E Q̄ X⟩ = -⟨Q Y, R_E X⟩`, and `R_E` commutes with the charges on words, because the charges kill the invariant vector `R_E Ω`.
4. **The bound** (`Rules.charge_bound`). By the algebra and the adjoint relation `‖Q_α Y‖² + ‖Q̄_α Y‖² = a Σ_μ σ^μ_αα ⟨Y, P_μ Y⟩` on words. The spectrum lies in the forward cone, so an energy norm bounds the right side.
   `1 + H` commutes with the charges on words, so this holds in all energy norms.
5. **The extension** (`Extend`). A map with these bounds on a dense space extends to all smooth vectors, with the same bounds.
6. **All relations** (`Sector`). The adjoint relation and the algebra hold by density. The variation holds first for the countable set of labels and test functions, then for all test functions by continuity, and
   for all labels by linearity. The covariance holds first for countably many Lorentz maps `A`. After a scalar product with a smooth vector it is continuous in `A`, so it holds for all.

## Files

| File | Content |
| --- | --- |
| `Extend` | step 5, for any representation with spectrum in the forward cone |
| `Bounded` | operators with energy bounds; such an operator is zero if it is zero on a dense space |
| `Formal`, `Family` | steps 1 and 2 |
| `Almost` | step 3 |
| `Sector` | steps 4 and 6 |
| `Leaf` | the theorem |

`Extend` and `Bounded` use the energy norms of [`limit_form_bounded_20261230`](../limit_form_bounded_20261230) (#1857).

## Checks

```
python3 n1/research/sector_charges_20261230/verify.py --objects DIR
```

`DIR` holds the objects of `gap_of_theory_20261227/verify.py --out DIR`. The run also checks that the theorem has exactly the type `LatticeDag.Sectors.SectorCharges`.

Result with Lean 4.19.0 against the DAG package at `3b4b14310` and `LimitForm` at `373bf005f`:

```
PASS 58 modules compiled, 7 of them here; 5 theorems use only Classical.choice, Quot.sound, propext.
```

This is a machine check, not a review of the proof.

The proof was written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed it.
