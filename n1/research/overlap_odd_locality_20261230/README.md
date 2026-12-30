# Odd locality from even locality, supersymmetry and the invariant line

[OddLocal.locality](OddDerive.lean) proves the full
[odd case of graded locality](../gap_of_theory_20261227/GoT/Defs.lean#L474-L481)
for the given fields on the original common smooth domain. The test functions
are arbitrary spacelike separated Schwartz functions. The physical reference is
[Operators, Theorem 3(b), (7)](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L106-L123).
This proof uses the charge algebra and Hilbert space averaging.

## Proof and quantifiers

The [statement](OddClaim.lean) takes the
[translation seed](../overlap_stress_translation_20261230/StressClaim.lean),
[current data](../overlap_current_conservation_20261230/BalanceData.lean),
translation invariance of the vacuum, uniqueness of the invariant line and
cyclicity. The last hypothesis is used only at energy order zero.

1. For odd labels V and W, write A(f,g) for their operator anticommutator.
   Applying the supercharges to an even-odd commutation identity gives
   [anticommutation with variations of even fields](OddVariation.lean).
   The [mixed variation](OddDerivative.lean) and inversion of the spinor
   components give the same relation with every derivative of W.
   [Differentiating matrix elements](OddSlope.lean) puts the fixed left
   field on the bra using its adjoint. Thus A is [constant](OddSlide.lean)
   along translation segments that remain spacelike.
2. For a nonzero spatial direction u take the translations z satisfying
   $u\cdot\mathbf z>\|u\||z^0|$. If every support difference has this
   orientation, moving the two tests independently into opposite cones
   preserves A, including under [two finite convex averages](OddPair.lean).
   The [energy estimates](OddBound.lean) are uniform over these averages.
3. The [minimum norm point](OddMinimum.lean) of the closed convex hull of
   a translation orbit is invariant. For an energy-weighted odd field on
   the vacuum its invariant part is [zero](OddVac.lean) by the invariant
   line and the central spin rotation. [Shifting a finite average](OddThick.lean)
   places it arbitrarily far inside the chosen cone without changing its norm.
   This proves [smallness](OddSmall.lean) in any requested energy norm.
4. The same property passes to each [fixed local word](OddStep.lean).
   For a vector with this property choose the two averages at the energy
   orders needed by the opposite outer factors. Both products become
   arbitrarily small while their sum stays fixed. Hence [the sum vanishes](OddCancel.lean)
   on that vector. This gives the graded move past the next compact
   insertion and closes the induction. The averages can depend on the
   vector, the tolerance and the requested order.
5. [Compact partitions](OddSplit.lean) and the [two support covers](OddCover.lean)
   remove the common orientation. Linearity gives the result on the
   local span. [Testing the adjoint on that span](OddDense.lean)
   extends it to the whole smooth domain. Finally [Schwartz truncations](OddScale.lean)
   preserve the support inclusion and gain a factor of the inverse radius
   in each fixed seminorm. [Weak estimates](OddWeak.lean) permit
   [removing each cutoff](OddExtend.lean) separately. No uniform positive
   distance between the two unbounded supports is assumed.

## Construction and mass gap

[OddRead](OddRead.lean) produces the required current data using the
spinor traces. [OddSupply](OddSupply.lean) restores the 59 fields of
`GoT.SYM` from 15 seed fields, [nine core fields](../overlap_vacuum_recovery_20261230/VacuumReduced.lean),
[24 outer fields](OddReduced.lean) and [OneWard](../overlap_stress_translation_20261230/OneClaim.lean).
This drops `local_odd` in addition to the [ten earlier consequences](../overlap_vacuum_recovery_20261230/README.md).
The equivalence `recovered` fixes the Ward witness. [OddEnd](OddEnd.lean)
gives the [conditional gap](../gap_of_theory_20261227/README.md) and the
[sharp threshold](../lean_h1_physical_threshold_20261230/README.md) for the same theory.

The result requires even locality, the sector line, energy bounds, the
field and charge laws and the other stated inputs. It leaves their
microscopic realization open. The averaging argument does not establish
vacuum uniqueness for a mixture or strong convergence of a prescribed
family of local charges.

## Reproduction


Use Lean 4.19.0 with the library roots of the original mass gap verification.
In this directory run

```sh
python3 -I -B -W error odd.py --sources-only
python3 -I -B -W error odd.py --jobs 8
```

`--lean` selects the executable and repeated `--library` options select
library roots. The second command builds the project closure. For previously
built matching objects use `--replay-only DIR`. Both kernel modes rebuild
21 statement modules separately, compare their bytes and check the inherited
targets and four new theorem types. The original progress message about two
statements refers to the initial pair only.

The recorded run reused checked objects. A fresh Lean kernel checked
2,308 project modules, 10,252 modules including libraries, 72,161 constants
and 434 extension declarations. The [115 new names](declarations.tsv)
in 43 modules comprise 93 theorems, 21 definitions and one structure.
Only `propext`, `Classical.choice` and `Quot.sound` occurred.
The kernel client SHA-256 was
`617f6c2260bc35be6a1f87a1b359a85b69f8eba0364884501678ecf52c12c7a8`.

A separate traversal of types and bodies found 401 project declarations
in the closure of `locality`. Neither `GoT.SYM` nor `OneWard` occurs.
The 12 seed and current projections used are `a_pos`, `charge_lor`,
`charge_mixed`, `charge_star`, `field_bound`, `field_der`,
`field_injective`, `field_lor`, `field_star`, `field_trans`, `local_even`
and `variation`. This count excludes the explicit vacuum and cyclicity
arguments. The theorem takes both input structures in full.
