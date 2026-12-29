# Recovering vacuum and mirror clauses of the physical interface

[VacuumBalance.vacuum](VacuumDerive.lean) and
[VacuumBalance.mirror](MirrorNonzero.lean) prove three more of the
[original construction clauses](../gap_of_theory_20261227/GoT/Defs.lean#L424-L575).
They apply to a specified theory and do not take `GoT.SYM` as an input.

## Which physical assumptions are used

| Original clause and source | Lean proof |
| --- | --- |
| [`vacuum_lor`](../gap_of_theory_20261227/GoT/Defs.lean#L429-L433), [Sectors, Theorems 1 and 3(c)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L69-L112) | [VacuumLine](VacuumLine.lean) uses only invariance under translations and uniqueness of the translation-invariant line, in addition to the Poincaré representation. Every Lorentz transformation preserves this line, so any two commute there. [VacuumShear](VacuumShear.lean) and [VacuumFixed](VacuumFixed.lean) use the diagonal matrix with entries $2,1/2$ to compare the same shear at $z/3$ and $4z/3$. Both elementary subgroups therefore fix the vacuum. [VacuumChart](VacuumChart.lean) and [VacuumLorentz](VacuumLorentz.lean) factor every matrix of determinant one, including the exceptional chart. |
| [`charge_vacuum`](../gap_of_theory_20261227/GoT/Defs.lean#L484-L492), [Operators, Theorem 4](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L125) | [VacuumMomentum](VacuumMomentum.lean) differentiates the constant translation orbit. [VacuumCharges](VacuumCharges.lean) tests each diagonal mixed anticommutator against the vacuum. In the convention $\bar Q=-Q^*$ this gives $-\|Q_\alpha\Omega\|^2-\|\bar Q_\alpha\Omega\|^2=0$. The proof needs neither uniqueness nor an energy gap. |
| [`Fb_ne`](../gap_of_theory_20261227/GoT/Defs.lean#L535-L541), [current algebra](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md) | [VacuumAdjoint](VacuumAdjoint.lean) transfers a variation across the inner product, with a plus sign on even input and a minus sign on odd input. [MirrorNonzero](MirrorNonzero.lean) applies this twice to the scalar adjoint rule. Vanishing of $\bar F$ would annihilate every compact smear of $F$. Label injectivity contradicts $F\ne0$. No division by the scalar in `φ_star` is used. |

The vacuum line hypothesis is a sector hypothesis. The first row does not
establish uniqueness in the mixture. The last row transfers nonvanishing
between chiralities and does not establish the initial nonvanishing.

## Conditional mass gap

[VacuumSupply](VacuumSupply.lean) applies [spinor reconstruction](../overlap_spinor_trace_recovery_20261230/README.md).
Of the original 59 fields, the [15 seed fields](../overlap_stress_translation_20261230/StressClaim.lean)
and [nine core and 25 outer fields](VacuumReduced.lean) remain.
The ten reconstructed fields are `vacuum_lor`, `charge_vacuum`, `Fb_ne`,
`trace`, `trace_mirror`, `Θ_symm`, `J_dim`, `Θ_dim`, `Θ_conserved`
and `stress_charge`. The [OneWard premise](../overlap_stress_translation_20261230/OneClaim.lean)
is separate. For each admissible scale and normalized time test it supplies
one compact plateau witnessing both graded commutators on all single labels
in the smaller diamond. The equivalence `recovered` fixes this premise.

[VacuumEnd](VacuumEnd.lean) recovers the [conditional mass gap](../gap_of_theory_20261227/README.md)
and the [sharp threshold](../lean_h1_physical_threshold_20261230/README.md)
for the same translations. Spectrum, locality, cyclicity, the retained field
and charge laws, the anomaly coefficients, curl, rotations, short-distance
expansion, ring and condensate conditions are among the hypotheses. These
implications do not supply the lattice construction, the sector selection,
or the local Ward witness. Counting fields gives no measure of proof difficulty.

## Reproduction

Use Lean 4.19.0 with the library roots of the original mass gap verification.
In this directory run

```sh
python3 -I -B -W error vacuum.py --sources-only
python3 -I -B -W error vacuum.py --jobs 8
```

`--lean` selects the executable and repeated `--library` options select
library roots. The second command builds the project closure. For previously
built matching objects use `--replay-only DIR`. Both kernel modes rebuild
18 statement modules separately, compare their bytes and check all inherited
targets and the five new endpoint types. The original progress message about
two statements refers to the initial pair only.

The recorded run reused independently compiled, hash-checked objects.
A fresh Lean kernel checked 2,265 project modules, 10,209 modules including
libraries, 71,970 constants and 319 extension declarations. The
[45 new names](declarations.tsv) in 17 modules comprise 32 theorems,
ten definitions and three structures. Only `propext`, `Classical.choice`
and `Quot.sound` occurred. The client SHA-256 was
`b5a2f201b1823ab831a9ea4f221f10b092cdb8c97ab4dc33b5de167117122152`.

A separate type and proof traversal found 106 project declarations in the
closure of `vacuum` and 131 for `mirror`. Neither uses `GoT.SYM` or `OneWard`.
For `vacuum` the only projections out of the seed are `charge_mixed` and
`charge_star`. Translation invariance and uniqueness are explicit arguments
in [the statement](VacuumClaim.lean), outside this projection count.
The [mirror statement](MirrorClaim.lean) explicitly takes $F\ne0$.
