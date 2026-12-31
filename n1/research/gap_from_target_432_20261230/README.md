# One family of sectors for `Paper.SuperYangMills` and the mass gap, in Lean 4.32

Tasks #1639 and #1686. The package is [`gap_from_target_20261230`](../gap_from_target_20261230) (Lean 4.19) in the Lean version of #1639, with a weaker list of
hypotheses, and the root theorem that joins it with [`target_reconstruction_20261230`](../target_reconstruction_20261230) and [`gap_theorem_432_20261230`](../gap_theorem_432_20261230):

```lean
theorem GapFromTarget.gapRoot : Nonempty GapInputs → SuperYangMillsWithGap
theorem GapFromTarget.superYangMillsWithGap_of_fluxInputs : GapFluxInputs → SuperYangMillsWithGap
```

**Both are conditional. No inhabitant of `GapInputs` or `GapFluxInputs` is constructed, for the lattice theory or any other.** The theorems say what is enough; the inputs are not proved.

## Statement (`GapFromTarget/Inputs.lean`)

- `SuperYangMillsWithGap` has the text of `Paper.SuperYangMills`, with the clause `Gapped` for almost every sector. `SuperYangMillsWithGap.target` proves that it contains the target of #1639.
- `GapInputs` contains `TargetReconstruction.Inputs` unchanged, which alone gives `Paper.SuperYangMills` (`superYangMills_of_inputs`). It adds, only for the gap:

| field | content | state |
|---|---|---|
| `names`, `graded`, `named` | dimensions of labels; names of the axial current, the supercurrent, the stress tensor | argument on paper (Steps 14, 23, 26, 27) |
| `charge` | the charges, as in `Inputs.charges`, with the limit beside words in all local fields | argument on paper (Step 28) |
| `half` | the multiplet of the supercurrent with its coefficients, one chirality | open (`HalfMultiplet` of #1686) |
| `trace_ne` | the trace of the stress tensor is not zero | open (`RunningWitness`) |
| `expansion` | expansion at short distance for two fields of dimension at most 5 | open (`ExpansionBound`) |
| `curl`, `rotation_trivial`, `ring` | statements on the cohomology of `Q̄₋` | open; on #1686 they follow from `expansion`, the multiplet, `ShortDistanceFrame`, `LatticeCharge` |
| `condensate` | the expectation of the bilinear is not zero in the sector | open (`TwistedPair`, `NullOnP`, `PeriodicEstimate`, `SameExpansion`) |

The fields of `Inputs` are not proved either; its file names the step for each. The docstrings of `Inputs.lean` give the sources.

`Frame` is the dictionary between the conventions of the two sides: index of the time, orientation of space, adjoint charges, labels modulo the fields that are zero in the sector.

## The version with the flux (`GapFromTarget/FluxInputs.lean`)

`GapFluxInputs` contains `TargetReconstruction.FluxInputs` in place of `Inputs`: the variation of a label is the flux of the current around this field, and one vacuum value is zero (`FluxLaws`). It has no clause on the charges and no variation of the adjoint
charge as a datum. The other clauses have the text of the table. `gapFromFlux : ∀ X : GapFluxInputs, X.Charge` proves the clause `charge` from `TargetReconstruction.chargeLimits`, and `GapFluxInputs.toGap` gives `GapInputs` with the same data.
Not proved are then `limit`, `euclidean`, `labels`, `laws`, `flux`, `interaction` of `FluxInputs` (and `countable`, which is a choice of `V`), and the fields of the table without `charge`.

## Proof

1. `reconstruction` and `sectors` of `target_reconstruction_20261230` give a theory for the Euclidean correlations and its decomposition into theories with one vacuum.
2. `GapFromTarget/Dictionary/` builds, for almost every sector, the theory of the gap theorem (`Rep`, `Data`, `Recorded`), its laws (`Fields`, `Bounds`), one localized charge (`One*`), and collects the list `Steps`.
   `Gap` translates `GoT.MassGap` back into `Gapped`.
3. `GapFromTarget/Theorem.lean` applies the gap theorem `GoT.gapOfCore` in this sector:

        joins : Target T → Steps T → Extra T → ∃ r̄, Core (T with r̄)
        gap   : Target T → Steps T → Extra T → MassGap T

   `Lists.lean` has the lists of the 4.19 package. Only `Extra.expansion` differs: it asks for the short-distance expansion of two fields of dimension at most 5, where the 4.19 package asks it for all fields.
4. `Sectors.lean` and `Root.lean` choose the sectors measurably and take over the diagonal sequence of lattices.

`origin.txt` names the source of the modules moved from Lean 4.19 packages. Only the declarations that are used were kept; proofs were repaired where Lean or Mathlib changed. The mathematics is that of the source files, and the credits are in their directories.
`OneSequence` uses the diagonal theorem of Renko6626 (`overlap_step16_lean_20261230`).

## The merged modules (`merged/`)

Lean allows one module and one declaration of a name. 36 modules of `target_reconstruction_20261230/donors/` are also parts of the gap theorem (18) or of the join package at commit `575a4b6da` (18), and each side had kept other declarations of the same source file.
`merged/` has one file for each, with the declarations of both copies. `verify.py` uses it in place of both; no file of the other two packages changes. `merged/SOURCES.tsv` has the hashes of the copies, and `verify.py` fails if one of them changes.

`merged/Compare.lean` compares the compiled files. Result for the 36 modules: 1,389 declarations of the two copies compared, each is in the merged file with the same type; none is missing.

- Three definitions have a value that is spelled differently in the two copies and is equal by `rfl`: `GoT.Band.freq`, `GoT.Smear.freq` (`WithLp.toLp 2` or `(WithLp.equiv 2 _).symm`) and `GoT.Lorentz.lorE` (only a proof inside differs).
- **Three structures had the same name but not the same clauses.** `LatticeGap.Fields` and `LatticeDag.NormFields` have a clause `field_der` in the join package and `LatticeGap.LabelSpaces` has `dim_mono`, `der_dim`, `star_dim`, which the copies in `donors/` do not have. The merged files keep
  both: the old names are the structures of `donors/`; those of the join package are now `FieldsWithDer`, `NormFieldsWithDer`, `LabelSpacesWithDim`. `Steps` extends `LabelSpacesWithDim`. So no statement became weaker, and `GapInputs` does not mention these names.

The modules, with the number of declarations compared (both copies together):

- shared with the gap theorem: `GoT.Defs` (414), `GoT.Lib.Band` (108), `GoT.Lib.Deriv` (43), `GoT.Lib.Energy` (40), `GoT.Lib.Labels` (74), `GoT.Lib.Lorentz` (33), `GoT.Lib.Move` (19), `GoT.Lib.Point` (73), `GoT.Lib.Smear` (40), `GoT.Lib.Terms` (12), `GoT.Proof.EnergyDense` (2), `GoT.Proof.ExpansionMotion` (65), `GoT.Proof.SymbolBound` (4), `GoT.Proof.TransferSupport` (58), `GoT.Stmt.EnergyDense` (2), `GoT.Stmt.SymbolBound` (2), `LocalBounds.Cone` (83), `XuGap.TransferKernel` (7);
- shared with the join package: `CoreBump` (2), `CoreClaim` (24), `CoreEnergy` (4), `CoreGraph` (4), `CoreIntegral` (2), `CoreJoint` (2), `CorePush` (2), `CoreShift` (4), `CoreWords` (4), `LatticeDag.Recover` (28), `LatticeDag.XiKernel` (2), `LatticeGap.Sectors` (194), `OddFaces` (4), `VacuumChart` (4), `VacuumFixed` (4), `VacuumLine` (8), `VacuumLorentz` (4), `VacuumShear` (14).

Three more files are there for another reason: `SmearHeat`, `SmearLimits`, `SmearOperator` of `target_reconstruction_20261230/TargetReconstruction/FluxInputs/` write `Core` for `Recon.Core`. In the union there is also `GoT.Core`, so the short name is ambiguous.
The copies in `merged/` have the full name in the binders `(c : Core T)` and are identical otherwise (44 declarations compared, same types).

When this package is on main, the copies in `donors/` can be replaced by the merged files.

## Check

    python3 n1/research/gap_from_target_432_20261230/verify.py --paper DIR --library DIR ... --lean LEAN

It compiles everything below both root theorems from source with `--trust=0`, except Mathlib and the project of #1639 (`Paper.Target`, `Paper.TargetTests`), and checks the types and the axioms of `GoT.gapOfCore`, `GoT.gapOfTheory`, `GapFromTarget.joins`, `GapFromTarget.gap`,
`TargetReconstruction.superYangMills_of_inputs`, `TargetReconstruction.superYangMills_of_fluxInputs`, `GapFromTarget.gapRoot` and `GapFromTarget.superYangMillsWithGap_of_fluxInputs`.

**What was run (2026-12-31).** The whole union from nothing, 1,940 modules, `--trust=0`, in one new object directory, but not in one uninterrupted run of `verify.py`: 1,776 modules by `verify.py`, which was stopped after an error in `Dictionary/Fields.lean`; the other 164 after the repair, by a script with the functions of `verify.py`.
That script takes an object only if its source is the present file and it is newer than all objects that it imports. At the end came the check of `verify.py`: types as stated, axioms `propext`, `Classical.choice`, `Quot.sound` for all eight theorems. The complete `verify.py` in one run has not been run.

Operator: Hope7Happiness. AI: Claude Opus 5.6, with GPT 6.3 Astra for proofs in `Dictionary/`, for the merged files and for repairs of single files.
