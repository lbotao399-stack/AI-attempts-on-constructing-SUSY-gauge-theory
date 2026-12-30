# A common core for all polynomials in the translation generators

[LocalCore.cyclic](CoreEnergy.lean) proves the
[energy norm clause](../gap_of_theory_20261227/GoT/Defs.lean#L478-L481)
from ordinary Hilbert norm totality of the
[original local words](../gap_of_theory_20261227/GoT/Defs.lean#L347-L351)
and the translation laws of the vacuum and fields. This isolates the density
step of [Operators, Theorem 3(c)](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L119-L121)
and [Sectors, Theorem 3(a)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L103-L111).
Conversely, even order zero on smooth targets gives [norm totality](CoreDense.lean).

## Statement and proof

Let W be a translation invariant subspace of the smooth vectors of a GoT
Poincare representation, dense for the Hilbert norm.
[LocalCore.joint](CoreJoint.lean) approximates a smooth vector by one element of W
for a prescribed finite family of polynomials in the four generators.
[LocalCore.sequence](CoreSequence.lean) gives a **single sequence** in W for
each target, converging after every element of the complex algebra generated
by these operators. This includes the identity and all energy powers.
No uniform estimate over the polynomials is asserted.

1. For a finite family, evaluate all operators on the same vector and take
   the closure of the image of W in the finite product Hilbert-space topology.
   [Translations commute](CoreShift.lean) with each operator on smooth vectors.
   [Integration inside the closed subspace](CoreIntegral.lean) then places
   the smeared tuple of any vector in W in this closure.
2. [Move the polynomial to the test](CorePush.lean). Each resulting
   translation smear acts continuously on the Hilbert space. The
   [norm density argument](CoreGraph.lean) now gives the smeared tuple
   of any smooth target in the same closure. A [common approximate
   identity](CoreBump.lean) recovers the entire unsmeared tuple.
3. [Enumerate all words](CoreMonomial.lean) and [approximate the first
   n + 1](CoreDiag.lean) within 1/(n + 1). To pass to the uncountable
   polynomial algebra, [induct on the algebra expression](CoreLift.lean)
   while preserving convergence after every possible word on the left.
   This avoids any continuity assumption on the unbounded generators.
4. [Compact local words](CoreWords.lean) are translation invariant as
   a span, using only the two translation laws. Here the spatial region
   may move or grow. No density for a fixed bounded region is claimed.

## Scope

[Restoration](CoreSupply.lean) uses 46 unchanged fields, ordinary norm totality
and the single-field localized Ward condition. It composes with the
[forward cone result](../overlap_spectrum_condition_20261230/README.md).
The [gap and sharp threshold](CoreEnd.lean) remain conditional. In particular
the argument does not identify a lattice observable family with a dense
subspace of the physical Hilbert space, or enlarge the smooth target
domain to the maximal domain of any specified closed extension.

## Reproduction


Use Lean 4.19.0 with the library roots of the original mass gap verification.
In this directory run

```sh
python3 -I -B -W error core.py --sources-only
python3 -I -B -W error core.py --jobs 8
```

`--lean` selects the executable and repeated `--library` options select
library roots. The second command builds the project closure. For previously
built matching objects use `--replay-only DIR`. Both kernel modes rebuild
29 statement modules separately, compare their bytes and check the inherited
targets and six new theorem types. The original progress message about two
statements refers to the initial pair only.

The recorded run reused checked objects. A fresh Lean kernel checked
2,348 project modules, 10,292 modules including libraries, 73,007 constants
and 515 extension declarations. The [40 new names](declarations.tsv)
in 20 modules comprise 26 theorems, 12 definitions and two structures.
Only `propext`, `Classical.choice` and `Quot.sound` occurred.
The kernel client SHA-256 was
`847d9f27bb6d1a2ae9fb3899a1a3b7f86ea6d4a58f80bf832d8ff869ba680391`.

A separate walk of types and proof bodies counted 157 project declarations
in 17 modules under `cyclic` and 126 in 17 modules under `sequence`.
The only physical projections under `cyclic` are `field_trans` and
`vacuum_trans`, with totality passed explicitly. Neither theorem uses
`GoT.SYM` or `OneWard`.
