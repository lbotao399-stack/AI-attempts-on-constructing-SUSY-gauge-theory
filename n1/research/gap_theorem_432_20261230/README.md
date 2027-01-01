# The mass gap theorem in Lean 4.32

For #1639 and #1686. The theorem of `n1/research/gap_of_theory_20261227` (Lean 4.19) with a weaker hypothesis, moved to the Lean version and the
Mathlib of #1639, so that it can be applied to the theory that #1639 constructs.

```lean
theorem GoT.gapOfCore   : ∀ T : GoT.Theory, GoT.Core T → GoT.MassGap T
theorem GoT.gapOfTheory : ∀ T : GoT.Theory, GoT.SYM T → GoT.MassGap T
```

- `GoT/Defs.lean` (`Theory`, `SYM`, `MassGap`) is the merged file of the 4.19 package, byte for byte.
- `GoT/Core.lean`: `Core` has the clauses of `SYM`, except that the short-distance expansion is asked only for (10,10), that is, for
  fields of dimension at most 5. `SYM.core : SYM T → Core T`, so `gapOfTheory` is a corollary.

**This is a conditional theorem.** `Core` and `SYM` are hypotheses. Nothing here shows that the lattice theory, or any theory, satisfies them.

## What was changed in the move

- Only the declarations that the two theorems use were kept: 1,424 modules. `origin.txt` names the source file of each.
- 911 modules are unchanged, 347 have only mechanical changes (renamed lemmas, operator symbols), 166 were repaired by hand in their proofs
  or in the text of internal statements. No mathematics was changed.
- `changes.txt` lists the 35 places where the text of an internal definition, statement or `variable` line differs from the source after
  the mechanical changes. Most are spacing, the scope of `variable` lines, and definitions that use the new Mathlib names of the same
  objects. In four internal theorems (`ShellTranslations.agrees.outer`, `ShellTranslations.Carries.reflect`, `WeightedRay.along`,
  `WilsonAlong.enlarge`) a definition is written out in the statement.
- 18 modules (`GoT.Defs`, `GoT.Lib.{Band, Deriv, Energy, Labels, Lorentz, Move, Point, Smear, Terms}`,
  `GoT.Proof.{EnergyDense, ExpansionMotion, SymbolBound, TransferSupport}`, `GoT.Stmt.{EnergyDense, SymbolBound}`, `LocalBounds.Cone`,
  `XuGap.TransferKernel`) exist in a shorter form, under the same names, in `n1/research/target_reconstruction_20261230/donors` (#2197).
  When both are on main, one small PR replaces the shorter ones.
- The mathematics is that of the source files. The analytic part (`XuGap`, `D4Bridge`, `LocalBounds`) is the work of Shaoyang Guo with
  GPT-6.3 Astra and of others in this repository; the credits are in the directories that `origin.txt` names.

## Check

    python3 n1/research/gap_theorem_432_20261230/verify.py --library DIR [--library DIR ...] --lean LEAN --jobs 16

compiles all modules from source with `--trust=0`, checks the exact types and the axioms, and refuses `sorry`. The library directories are the
`.lake/packages/*/.lake/build/lib/lean` of the project that `formal/setup.sh` of #1639 makes.

Result, 2026-12-30: PASS, all 1,424 modules from nothing with Lean 4.32.0; exact types; axioms `propext`, `Classical.choice`, `Quot.sound`.
(In Lean 4.32 `#print axioms` reads stored lists for imported theorems, so only a run from nothing decides the axioms. This was such a run.)

Operator: Hope7Happiness. AI: Claude Opus 5.6, with GPT 6.3 Astra for the repairs of single files.
