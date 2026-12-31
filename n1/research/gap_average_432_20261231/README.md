# The mass gap from estimates on the average, in Lean 4.32

Tasks #1639 and #1686.

```lean
theorem GapAverage.gapFromAverage : Nonempty GapAverageInputs → GapFromTarget.SuperYangMillsWithGap
theorem GapAverage.gapFromAllAverage : Nonempty AllAverageInputs → GapFromTarget.SuperYangMillsWithGap
theorem GapAverage.gapFromPeriods :
    (∃ X : TargetReconstruction.PeriodicInputs, Nonempty (GapClauses X.o X.G X.j X.d X.δ X.z X.y)) → GapFromTarget.SuperYangMillsWithGap
theorem GapAverage.gapFromWords :
    (∃ X : TargetReconstruction.WordInputs, Nonempty (GapClauses X.o (pointsOf X.W) X.j X.d X.δ X.z X.y)) → GapFromTarget.SuperYangMillsWithGap
theorem GapAverage.gapFromOpen :  -- the clauses beside `OpenInputs`, asked for every limit
    (∃ I : TargetReconstruction.OpenInputs, ∀ φ ψ S W, StrictMono φ → StrictMono ψ → I.X.CutoffLimit I.c I.β φ S → PeriodLimit ψ S W →
      ∃ Y : LimitData I.X W, Nonempty (GapClauses Y.o (pointsOf Y.W') Y.j Y.d Y.δ Y.z Y.y)) → GapFromTarget.SuperYangMillsWithGap
theorem GapAverage.gapFromProducts :  -- the clauses beside the list `CoreInputs`, in its clause `energy`
    TargetReconstruction.AuxiliaryPositive → Nonempty (TargetReconstruction.CoreInputs fun a => a.Products ∧ GapAverage.Gap a) → GapFromTarget.SuperYangMillsWithGap
theorem GapAverage.gapFromFloor :  -- the same clauses beside the list with one magnetic reading for each retained period
    TargetReconstruction.AuxiliaryPositive → Nonempty (TargetReconstruction.FloorInputs fun a => a.Products ∧ GapAverage.Gap a) → GapFromTarget.SuperYangMillsWithGap
theorem GapAverage.superYangMillsWithGap_of_one :  -- the same clauses beside the present list `OneInputs`
    Nonempty (TargetReconstruction.OneInputs fun a => a.Products ∧ a.Gap) → GapFromTarget.SuperYangMillsWithGap
theorem GapAverage.superYangMillsWithGap_of_family :  -- the same clauses beside the list with a sequence of schedules; they concern the schedule 0 only
    Nonempty (TargetReconstruction.FamilyInputs fun a => a.Products ∧ GapAverage.Gap a) → GapFromTarget.SuperYangMillsWithGap
theorem GapAverage.superYangMillsWithGap_of_real :  -- the next theorem with the exact part of Step 5 put in
    Nonempty (TargetReconstruction.RealInputs fun a => a.Products ∧ GapAverage.Gap a) → GapFromTarget.SuperYangMillsWithGap
theorem GapAverage.gapFromReal :  -- the same clauses beside the list with real slopes of the bare coupling
    TargetReconstruction.AuxiliaryPositive → Nonempty (TargetReconstruction.RealInputs fun a => a.Products ∧ GapAverage.Gap a) → GapFromTarget.SuperYangMillsWithGap
```

**The theorems are conditional. No clause of the inputs is proved, and no inhabitant is constructed.** They say what is enough. In `AllAverageInputs` (`AllAverage.lean`) no clause speaks about a
vacuum sector: every one is about the limit of the lattice correlations. The first table is for `GapAverageInputs`, the second one below for the four clauses that change.

`GapFluxInputs` of [`gap_from_target_432_20261230`](../gap_from_target_432_20261230) states all clauses that serve only the gap in almost every vacuum sector. The estimates of the notes are about the
average, the limit of the lattice correlations. Here three of these clauses are about the average, and a new one makes the passage to the sectors possible:

| field | content | about | state |
|---|---|---|---|
| `half` | the multiplet of the supercurrent with its coefficients, one chirality | average | open (`HalfMultiplet` of #1686) |
| `trace_ne` | the trace of the stress tensor is not a null label | average | open (`RunningWitness`) |
| `expansion` | expansion at short distance for two fields of dimension at most 5 | average | open (`ExpansionBound`) |
| `rank` | two-point functions at short distance see all labels that are not null, so labels do not become null in the sectors | average | open (`SectorFreeLimit`) |
| `curl`, `rotation_trivial`, `ring`, `condensate` | as in `GapFluxInputs` | sectors | open |

The interaction and the vacuum energy are those of [`AverageInputs`](../target_reconstruction_20261230), also about the average.

There is no map from `GapAverageInputs` to `GapFluxInputs`: these inputs give the logarithmic pair of one test, not of all, so the root has its own proof.

## Proof

1. `reconstruction` and `sectors` ([`target_reconstruction_20261230`](../target_reconstruction_20261230)) give the theory `T` of the average and its sectors `F s`.
2. `Rank.lean`: two-point functions that settle converge in almost every sector along a subsequence, and the rank cannot go up in the limit. With `rank`, a label whose field is zero in a sector is null for the average.
   So `T` and almost all its sectors have the same labels with the field zero.
3. `Frames/`: `T` in the frame of the gap theorem (`Exists`), its operator laws (`Laws`), and its sectors with the labels of the average (`Mixture`).
4. `Expansion.lean`, `Port/`: the expansion at short distance passes from the average to almost every sector. `Frames/Expansion.lean`: this does not depend on the frame.
5. `Frames/Half.lean`: the multiplet is a set of equations between labels and passes to each sector. `Charges.lean`: charges of the sectors with their limits beside words in all labels, from `AverageInputs`.
6. `Compose.lean`: these give the hypotheses of the gap theorem `GapFromTarget.gap` in almost every sector. `Root.lean` is the final theorem, `Nodes.lean` has the statements of the steps.

## The last four clauses

| field of `AllAverageInputs` | content | how it reaches the sectors |
|---|---|---|
| `curl`, `rotation_trivial` | as before, for the average | equations between labels modulo null labels; by `rank` these are the same in almost every sector |
| `ring` | as before, for the average | labels and the coefficients of one expansion; the sectors have the same coefficients, so one number `ξ` serves almost all of them |
| `condensate` | the two-point function of the bilinear is not zero at one pair of points | in a sector the square of the vacuum value of the bilinear is `ξ`; `ξ = 0` would make the function zero |

All four are open. This is not less physics: only the closed mathematics between the estimates of the notes and the sectors is gone. Statements of the steps: `Square/Nodes.lean`; proofs:
`Square/{Labels,Ring,Bilinear,Pair}.lean`; composition `Square/Compose.lean`; final theorem `Square/Root.lean`. The step from `GapAverageInputs` is used as it stands
(`AllAverageInputs.toGapAverage`).

## The clauses beside other inputs of the target

`Clauses.lean`: `GapClauses o G j d δ z y` has the clauses of `AllAverageInputs` that serve only the gap, with the same texts, as a structure of its own. `superYangMillsWithGap_of_clauses` takes any `AverageInputs`
and the clauses for its data. `Periods.lean`: `PeriodicInputs` (correlations at fixed periods, labels, supercurrent) gives `AverageInputs` with the same data, so these inputs and the clauses give the target with the gap.
`Words.lean`: the same for `WordInputs`, the smeared correlations, with the functions `pointsOf W`. The clauses are unchanged.
`Open.lean`: the same for `OpenInputs`, the one list of what is left for the target. That list does not assume that anything converges, and its last clause is asked for every limit `W`; the labels and the variations are
chosen after `W`. So the clauses of the gap are asked in the same place: for every limit there are data with the clauses of `LimitData` and those of `GapClauses`. The proof is bookkeeping.
`Products.lean`: the same for `CoreInputs`, the present list. `Gap` is its clause `energy` with `GapClauses` for the same data. So the clauses are asked only along the subsequences of the list, and only for limits at which the
energy density is not positive. No clause of `GapClauses` changes.
None of these structures is proved.

## Sources

`Port/` is a port from Lean 4.19 of proofs that are on main (`origin.txt` names each file): the leaves `LimitFormBounded`, `ProductsConverge`, `FieldAtPoint`, `Localization` were proved upstream (Claude, through the account of Li Botao).
Their statements are unchanged. `Port/SectorStatements.lean` asks for less than the statement `SectorExpansion` on main: charges, stress tensor, one vacuum and uniform energy bounds are left out, because the proof does not use them.
`Square/Value.lean` is a port of `ValueSquared.lean` of the lattice package with fewer hypotheses.
The idea to test the rank by two-point functions that settle is that of the packages `overlap_sector_*` (#2176, #2220).

## Check

`verify.py` compiles this package (with `--objects`, only this package against finished objects of the others) and checks types and axioms. It names the roots of this package and the later roots of `../target_reconstruction_20261230` (auxiliary integral, words, twist, recursion, floor, real slopes, family). The pull request says which run was made.
