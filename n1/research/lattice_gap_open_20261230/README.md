# What is still open below the lattice gap theorem

Task [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Hope7Happiness, operator. Claude (Anthropic, Opus 5.6), author. December 2026 UTC. Route: adjoint overlap. Milestone: none.

`LatticeOpen.final_of_massless` (`LatticeOpen/Massless.lean`) proves `LatticeGap.Final` from the leaves that have no proof yet. Every proved leaf of
[`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) is filled in by its theorem, whoever proved it. It uses only `propext`, `Classical.choice` and `Quot.sound`.

**34 leaves are open.** They are the hypotheses, one field each:

- 8 about the family of couplings, the fields of `LatticeDag.Energy.FamilyEstimates`;
- 26 about one programme, the fields of `LatticeOpen.MasslessLeaves` (25 of them in `CommonLeaves`, `LatticeOpen/Leaves.lean`), grouped as in [`CORE.md`](../lattice_gap_dag_20261229/CORE.md).

| Group | Open leaves |
|---|---|
| 1. Size of correlation functions on the large torus | `FilledCellsO`, `ManyFieldsO`, `ReflectionPositiveO` |
| 2. Ordinary polynomials | the clause `zero` of `Contact` (`contactZero`) |
| 3. Derivatives, field equations, rotations | `Derivatives`, `FieldEquations`, `WordRotationO`, `RotationsOnLabels` |
| 4. The vacuum energy is zero | `PartitionBound`, `OnePoint`, `TwistBound`, `SmallBoxes`, `CouplingRate`, `CouplingShift`, `EnergyGrowth`, `EnergyNonneg`, `FluxFormulaHalf` |
| 5. Short distances | `FreeLimitLevel`, `SectorFreeLimit`, `ShortDistanceFrame`, `RunningWitness`, `ExpansionBound` |
| 6. Charges | `WardBesideHalf`, `StressWard`, `CurrentSpinHalf`, `RSquareHalf`, `HalfMultiplet`, `SquareNotClosed`, `LatticeCharge` |
| 7. The small torus | `TwistedPair`, `PeriodicEstimate`, `PeriodicDerivative`, `NullInP`, `SameExpansion` |

The gluino mass is exactly 0 on each lattice here, as in the notes and in the article #2008 (the choice `Massless`, which can always be made: `massless_atMassZero`).

**The second theorem, `LatticeOpen.final_of_open`** (`LatticeOpen/Final.lean`), has the same conclusion and allows a small positive gluino mass. It has 35 open leaves: `Contact` with both clauses in place of
`contactZero`, and `MassComparisonO`. The other leaves are the same propositions. [`open.txt`](open.txt) lists these 35.

`ChargesAct`, a leaf of the DAG package, is no hypothesis here: it follows from `ShortDistanceFrame`, which says that the charges tend to the free ones at short distance (`LatticeOpen/Act.lean`).
`SmallCluster` is none either: it follows from `ExpansionBound` (`Recon.smallCluster`). `OrderedKernel` follows from the bounds, reflection positivity and `WordRotationO` (`Recon.orderedKernel`), so a proof of `WordRotationO` must not use it.
**The count goes down, the physics does not.** The note proves this part of `ShortDistanceFrame` FROM `a > 0` (Supercharge action, Theorem 4), so whoever proves that leaf needs the content of `ChargesAct` first.

`FreeLimitLevel` stays in the list on purpose: its only use, the node `NullFields`, would also follow from `ShortDistanceFrame` and a finite statement that is not proved here (`LabelCount`: modulo the free null labels there are, up to each dimension, at most as many labels as free invariant polynomials).
The note goes the other way and proves the frame FROM the free limit (Field equations, Theorem 1; Symmetry, Theorem 3), so that exchange would shorten the list and hide what has to be proved first.

**Three leaves in a weaker form.** `final_of_open_weak` and `final_of_massless_weak` (`LatticeOpen/Weaker.lean`) are the same theorems with `WeakEstimates` in place of `FamilyEstimates`.
The number of open leaves is the same, 35 and 34. Three of them ask for less, by lemmas of [`mass_gap_u19_physical_sector_20261230`](../mass_gap_u19_physical_sector_20261230) (#2057):

| Leaf | Weaker form | What is no longer asked |
|---|---|---|
| `TwistBound` | `TwistDense` | only the couplings of a dense subset |
| `SmallBoxes` | `SmallEach` | no bound uniform in the coupling or the cutoff: one for each box and coupling, for all fine lattices |
| `CouplingShift` | `ShiftBounds` | two inequalities between bare couplings, no solution of an equation |

With the other leaves the two versions are equivalent (`weak_iff`). A proof may use either form.

The number is not a measure of difficulty: the leaves are unequal, and one estimate often settles several of them.

The theorem has other hypotheses, which are choices and no leaves. They fix the lattices, the partition functions on the complex disk and the range of the coupling. For almost every coupling they also ask
for one programme on a thinned sequence, with the conditions `Renorm` and `ListConditions` on its fields and names. Whoever constructs the lattice limit supplies them ([`DATA.md`](../lattice_gap_dag_20261229/DATA.md)).

So this proves no lattice estimate and no existence statement.

## When a leaf is proved

1. Remove its field from `CommonLeaves` or `OpenLeaves` and its line from `open.txt`.
2. In `Final.lean` import the theorem and put it where the field was used. Lean shows the place.
3. If its package is new, add it to `PROOFS` in `verify.py`. Change the number and the table above.

## Check

    python3 n1/research/lattice_gap_open_20261230/verify.py --objects DIR --jobs 8

`DIR` is the output directory of `n1/research/gap_of_theory_20261227/verify.py --out DIR`. The script compiles all modules below `final_of_open` with `--trust=0`, among them all proofs of leaves. It fails if
the open leaves in Lean differ from `open.txt`, if the conclusion is not `LatticeGap.Final`, or if another axiom is used.
