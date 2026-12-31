# What to read

**Everything here is conditional. No step of the 30 is finished by it.** The final theorem, `superYangMills_of_one`, says: if the list `OneInputs` can be satisfied, then `Paper.SuperYangMills`. It has no other premise. Nobody has satisfied the list for the lattice of the target. Lean checks the proofs. A reader has to judge the **texts** below: does each clause say what the notes say, and is it plausible for the lattice?

The packages contain #2197, #2199, #2202, #2205, #2210, #2211, #2233, #2242, #2243, #2265, #2275, #2288, #2295, #2299, #2301, #2309, #2314, #2317, #2323, #2325, #2330, #2336, #2344, #2345, #2349, #2355, #2359, #2365, #2367, #2372, #2382, #2385, #2390, #2395, #2400, #2412, #2419, #2431, #2440, #2474; #2496, #2557, #2570, #2581, #2586, #2589, #2627, #2684; and #2321, #2358, which are Guo Shaoyang's. `AuxiliaryPositive`, the exact half of Step 5 and once a premise of the theorem, is proved: `../Auxiliary/Positive.lean` (#2581), and independently #2573 (Guo Shaoyang).

The selection is computed by Lean: these are the files with definitions that the two final statements depend on. In each file only the names given here are needed. Files are in `TargetReconstruction/Statements/` unless a path is given.

## 1. The target

| file | read | kind |
|---|---|---|
| `Paper/Target.lean`, with the definitions of the lattice in `Paper/` (#1639, not ours) | `SuperYangMills` | the conclusion |
| `OneInputs.lean` | `RootFromOne`, `OneInputs`, `OneArray`, `OneArray.Products` | the theorem and its list, with a table of all clauses in the header; `null`, `many`, `energy`, `words`: **unproved estimates** |
| `ProductInputs.lean`, with `../BoundaryValues/Tensor.lean` (`tensor`) | `ProductBounds` (not `CoreInputs`) | **unproved estimate**, Steps 14-16 |
| `ComparedWords.lean` | `RawArray.WordComparison` | clause `close`: **unproved estimate**, Steps 5, 7-14 |
| `Auxiliary.lean` | `InHalf`, `IsMirror`, `auxExpectation` and what they use | definitions: the auxiliary integral of Step 5 |
| `EnergyFamily.lean`, with `../Twisted/Defs.lean`, `EnergyInputs.lean` (`Energy.Model`), `EnergyReal.lean` (`Seen`), `EnergySlope.lean` (`window`) | `Energy.Schedules`, `Energy.Schedules.Estimates`, `Energy.Family`; `partitionA`, `partitionP` | two partition functions for a sequence of schedules; **unproved estimates**, Steps 13, 14, 30 (a) |
| `LimitsFromBounds.lean`, with `TargetCutoffs.lean`, `OneLattice.lean` (`timed`), `PeriodicLimit.lean` (`Apart`, `Separate`) | `RawArray`, `Bounded`, `CutoffLimit`, `PeriodLimit` | definitions: fields on the lattice and the two limits |
| `BareLabels.lean` | `IsBare`, `Equivariant`, `CommutesAt`; `NullReference` | definitions; `NullReference`: **unproved estimate**, Step 17 |
| `OpenInputs.lean` | `LimitData` (not `OpenInputs`) | all that is asked of a limit; its clauses are the next four rows |
| `LowerInputs.lean`, `MomentumFromLower.lean`, `AlgebraFromLower.lean`, `NullFromLower.lean` | `LowerLaws`, `LowerVariation`, `MomentumOn`, `AlgebraOn`, `NullOn`; `Approximated` | **unproved** Ward laws, Steps 17, 23-29; `Approximated`: **unproved estimate** |
| `AverageInputs.lean`, with `FluxInputs.lean` (`boxFlux`) | `UpperFluxLaws`; `ShortDistance` | **unproved** Ward laws, Steps 27, 30 (a); `ShortDistance`: **unproved estimate**, Step 22 |
| `Root.lean`, `WardInputs.lean`, `CurrentInputs.lean`, `Generator.lean`, `RotationFromStress.lean` | `TargetLabels`, `current`, `varied`; `adjointVariation`; `currentOf`, `stressOf`; `turnGenerator`; `RightAngle`, `fluxOut` | definitions |
| `PointsFromWords.lean`, `../Statements.lean` | `pointsOf`, `Disjoined`; `Ops`, `Points`, `Word`, `Separated` | definitions |

## 2. The target with the mass gap (`GapAverage.superYangMillsWithGap_of_one`)

The same list, and beside the data of a limit also the clauses of `GapClauses`. They are asked in the clause `energy` of the list: only along its subsequences, and only if the energy density is not positive.

| file | read | kind |
|---|---|---|
| `gap_average_432_20261231/GapAverage/OneInputs.lean`, `Clauses.lean`, `Statements.lean` | `GapFromOne`, `OneArray.Gap`; `GapClauses`; `InAverage`, `FullRank` | all clauses of `GapClauses` are **unproved** |
| `gap_from_target_432_20261230/GapFromTarget/Inputs.lean`, `Lists.lean` | `SuperYangMillsWithGap`, `Frame`, `Graded`, `Named`; `CurrentCurl` | conclusion and definitions |
| `gap_theorem_432_20261230/GoT/Defs.lean`; `gap_from_target_432_20261230/`: `LatticeDag/Split/Charges/Half.lean`, `merged/LatticeGap/Sectors.lean` | `Theory`, `ShortDistance`, `RingRelation`; `HalfT`, `RotationTrivial` | definitions |

## 3. No reading needed

- **Superseded lists.** `Inputs`, `WardInputs`, `FluxInputs`, `AverageInputs`, `RightInputs`, `CurrentInputs`, `PeriodicInputs`, `WordInputs`, `EnergyInputs`, `EnergyInputsNoGrowth`, `OneLatticeInputs`, `BoundInputs`, `LowerInputs`, `OpenInputs`, `BareInputs`, `EnergyBoundInputs`, `RemainingInputs`, `CoreInputs`, `FloorInputs`, `RealInputs`, `FamilyInputs`; for the gap `GapInputs`, `GapFluxInputs`, `GapAverageInputs`, `AllAverageInputs`, and `GapFromPeriods`, `GapFromWords`, `GapFromOpen`, `GapFromProducts`, `GapFromFloor`, `GapFromReal`. The later theorems do not assume them. Their files are named above only where a definition is still used.
- **Closed statements, proved in Lean:** `Sectors`, `Identities`, `ChargeExtension`, `LabelsFromPeriods`, `Cutoff`, `LabelSection`, `OneSite`, `AuxiliaryPositive` with its parts in `AuxiliarySplit`, `Energy.SelectionFamily`, and the other propositions in the files above.
- **Beside the final theorem:** `TurnDefect` (`DefectsVanish` is an unproved estimate), `ConservedFromBreaking` (`BreakingVanishes`, `CurrentRead` are unproved), `AuxiliaryTwist` (the exact inequality is proved, `TwistCompared` is an unproved estimate; the list asks for `twist` itself), `SourceRecursion` (closed, proved; Step 14).
- **Statement files that came with #2690.** For the present list: `ComparedWords.lean` (`WordComparison`), `EnergyFamily.lean`, and of `EnergyReal.lean` only `Seen`. Earlier lists: `EnergyFloor.lean`, `EnergyReal.lean`. Beside the theorem: `AuxiliaryTwist.lean`, `SourceRecursion.lean`. Closed parts of proofs: `AuxiliarySplit.lean`, `AuxiliaryTwistSplit.lean`. A small example: `SourceRecursionTest.lean`.
- **Not used, and flawed:** `ChargeAlgebra` in `Charges.lean`. Its hypothesis fails for the theory of the notes; see the remark there. `SectorCharges` in `Sectors.lean` is not proved and not needed.

Where the notes argue for each clause, and under which condition: the table on [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1639#issuecomment-8244140586).
