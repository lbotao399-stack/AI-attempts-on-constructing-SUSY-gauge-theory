# From the theory of `Paper.SuperYangMills` to the mass gap, in Lean 4.32

Tasks #1639 and #1686. This is the package [`gap_from_target_20261230`](../gap_from_target_20261230) (Lean 4.19) in the Lean version of #1639, with a
weaker list of hypotheses, and one new text: the inputs with which **one family of sectors** gives both `Paper.SuperYangMills` and the mass gap.

**Everything here is conditional. No input is proved, for the lattice theory or any other.**

## `GapFromTarget/Inputs.lean`: `GapInputs` and `GapRoot`

Definitions only.

- `GapInputs` contains `TargetReconstruction.Inputs` unchanged (`superYangMills_of_inputs : Inputs → Paper.SuperYangMills`, #2202) and adds what the gap needs:
  dimensions of labels, the names `R, J, Θ`, the limit of the charges beside words in all local fields (Step 28), and seven clauses beyond the thirty steps.
  The docstring of each clause names its source and says whether there is an argument on paper or whether it is open.
- `GapRoot : Prop := Nonempty GapInputs → SuperYangMillsWithGap`. The conclusion has the text of `Paper.SuperYangMills` with the clause `Gapped` for almost every
  sector. **`GapRoot` is not proved yet.** `SuperYangMillsWithGap.target` shows that its conclusion contains the target of #1639.
- `Frame` is the dictionary between the two sets of conventions (index of the time, orientation of space, adjoint charges, labels modulo fields that are zero in the sector).

## `GapFromTarget/Theorem.lean`

    joins : Target T → Steps T → Extra T → ∃ r̄, Core (T with r̄)
    gap   : Target T → Steps T → Extra T → MassGap T

`Lists.lean` has the lists `Target`, `Steps`, `Extra` of the 4.19 package. Only `Extra.expansion` differs: it asks for the short-distance expansion
of two fields of dimension at most 5, where the 4.19 package asks it for all fields.

`origin.txt` names the source of each of the 102 moved modules. Only the declarations that are used were kept; proofs were repaired where Lean or Mathlib changed.
The mathematics is that of the source files, and the credits are in their directories.

## Check

The package stands on two others: `gap_theorem_432_20261230` (the gap theorem in Lean 4.32, branch `work/gap-theorem-432-20261230`) and `target_reconstruction_20261230`.

    python3 n1/research/gap_theorem_432_20261230/verify.py --library DIR ... --lean LEAN --out GAP
    python3 n1/research/gap_from_target_432_20261230/verify.py --objects GAP --target DIR ... --library DIR ... --lean LEAN

**State on 30 December 2026 (UTC):** every module of this directory compiles in Lean 4.32.0 without errors and without `sorry`, one after the other, against
objects of the gap theorem whose build from source has not finished. So `verify.py` has not passed yet, and the axioms are not confirmed.

Operator: Hope7Happiness. AI: Claude Opus 5.6, with GPT 6.3 Astra for repairs of single files.
