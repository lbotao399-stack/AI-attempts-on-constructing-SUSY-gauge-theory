# Notes: decisions, errors found, open doubts

## Rules for a leaf
1. A Lean proposition with a paper proof (or marked "no paper proof found"), small enough for one pull request.
2. A nonzero lattice family can satisfy it. Reading alone did not catch a violation (see below), so each leaf has a reason in `WANTED.md`.
3. If it says "there are data such that ...", a trivial choice of the data must not prove it from its own conclusion.
4. A reviewer who did not write it tried to refute it, alone and together with the others.
5. It holds for **every** choice of the data that satisfies the stated choices, or the missing property of the data is named. One model is not enough.

## Errors found by these rules
- **An equality in the free algebra.** One clause asked that exchanging two odd fields gives the same element of the free algebra up to a sign. That holds
  only after the Berezin integral, so the clause was false for every nonzero family. Now `Exchange.lean` proves the exchange under the integral.
- **A weight in `ManyFields`** made the bound useless for `Chessboard`. The bound is now without weight.
- **Order of quantifiers in `PeriodicBound`.** The threshold of the cutoff may depend on the tests. The note proves more: it depends only on the compact sets.
  Our proof needs only the weaker form, so the leaf stays. A proof of `PeriodicLimits` for the words of P needs the stronger one. (An earlier version of
  this file said that the leaf was changed. It was not.)
- **`PeriodicLimits`** does not follow from `PeriodicBound` alone, as an earlier docstring said.
- **`Prescriptions`** looked like a leaf. Its data are free, and "some data exist" is equivalent to its conclusion. It is now a list of properties;
  a definition of the prescriptions of the notes in Lean comes first.
- **Several conditions on one map `P.R`.** The notes choose one prescription for each highest dimension. Our nodes use one map for all dimensions, with exact
  reflections, parity and the plus bilinear. `OneMap.exists_one` proves that one map can do all this without a change of any limit: take the mean over the
  finite group of the reflections and parity, then glue along invariant complements.

- **`Chessboard` as "for every programme"** was false: the adjoint of a label was tied to nothing (counterexample in Lean by the reviewer). The leaf now has
  the facts that its proof uses as premises, and the link between adjoint and reflection is the choice `AdjointIsReflection`.
- **`ManyFields` for the wrong fields.** It was stated for `P.R`, which has a positive mass. The chessboard step needs it for words that fill the torus, where
  reflection positivity is known only for the fields of the notes at mass 0. `MassComparison` cannot join the two: it compares words of a fixed length, and
  the filled words grow with the period. The reviewer gave an abstract counterexample in Lean. `ManyFields` is now about `D`, as the note proves it.
- **Translations across the seam.** `GridTranslation` moves words that stay in the box. The chessboard inequality cuts the torus into cells and reflects in the wall
  of any cell, so cells move cyclically. No premise of `Chessboard` said that; one could prove it only from the definition of the lattice integral. The
  reviewer gave an abstract counterexample in Lean. It is now a leaf of its own, `SeamTranslation D.raw`, and a premise of `Chessboard`.
- **A free scalar in `GridTranslation`** (found by upstream's Claude, [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8207016605)). The scalar `D.z` of the notes is free data, and the
  leaf is false if it is not translation invariant. No choice asked for that. Our attack had asked only whether a model satisfies the leaf. The leaf is now
  `GridTranslation D.raw`, about words without subtraction; the condition on `D.z` is `ScalarTranslation`, a part of the choice `Renorm`. It is enough
  (`gridTranslation_of_raw`) and, where the vacuum integral is not 0, needed (`scalarTranslation_of_grid`).
- **The same question for the other data.** `ReflectionPositive` needs that the scalar of a reflected field is the complex conjugate
  (`ScalarReflection`; `mean_reflection_of_positive` shows what the leaf forces). A bound of words needs a scalar near the mean value (`ScalarCentred`). Both are now
  parts of `Renorm`. The scalar of `P.R` in `MassComparison` was free too; it is now `tiedScalar`.
- **The fields of the periodic torus.** `X.R0`, the renormalization at mass 0 for the small torus, was free data at positive mass. With `X.R0 = 0` all choices held, but the leaves
  `PlusCarried` and `MassZero` were false as soon as the other leaves they are used with hold and a limit exists (counterexample in Lean by the reviewer). In the notes the two tori have the same fields. `Renorm.atZero` now says
  `X.R0.ren = D.R.ren`; that `X.R0` commutes with reflections and parity is a consequence and no longer a hypothesis.
- **What we did not add.** The reviewer proposed that the bare coupling, `P.R` and `X.Z` do not depend on the period. In the notes they do: there is one bare coupling for each
  period and cutoff (Antiperiodic common §1), and the small torus takes the numbers of that pair (Gap application §1). What is common to all periods is the renormalized
  coupling. `Trajectory` does not state this; the leaves that need it (`LogLower`, `TwistedPair`) must be proved for a trajectory that has it.
- **Leaves that hold only for the data of the notes.** Most leaves do not hold for every admissible choice of the data, and are not meant to. `WANTED.md` lists what
  each group needs. Only `final_of_leaves` joins them: all leaves for one choice of the data.
- **`FreeLimit`, `SectorFreeLimit`.** The rescaling `T q` was free, so orthonormalizing at each scale proved them from the bound that they should give. The
  clause `CanonicalSize` now asks that `T q` scales by the canonical dimension up to a small power (`Checks/CanonicalSize.lean`). The limit form `Γ` is still not
  required to be the free one.

## Decisions
- Choices are separate from leaves: `Choice`, `Chosen`, `Named`, `Renorm`, `AdjointIsReflection`. A choice is something the prover may arrange; it is not a claim.
- All leaves speak of **one** programme `P`: the same trajectory serves the bounds, the vacuum energy and `ξ`. `final_of_family` picks the couplings.
- `FilledNumerator` stays as it is. #1766 (merged) proves the steps after the renormalization-group estimates and ends in our statement
  (`XuGap.Filled.cell_bound`). The existence of its `Representation` is equivalent to `FilledNumerator`, so it is no smaller leaf; #1766 says the same.
- `Notes.z i N V`, the scalar that is subtracted from a smeared field, is linear in the test function (`Conventions.linear`, `Renorm`). Before, it was an
  arbitrary function.
- `Compactness` comes from upstream's `compactness_late` (#1741). We keep only the finite cover (`Selection.lean`).
- `TwistedPair` asks only for a positive vacuum and a lower bound of the pair. The upper bound in the notes is not used. That the vacuum of P is real is
  proved (`TwistedReal.lean`).
- `ParityOfLabels` was a leaf without a paper proof. It is now proved (`Parity.lean`): under the integral, the first field of a word may go to the last place with
  the sign of its parity. It uses that `P.R` commutes with parity, now a clause of the choice `Renorm`, and the leaf `SeparatedWords`.
- `PlusRenormalized` was a leaf. It only says how `P.R` and the scalar `X.Z` are chosen, so it is now the clause `plus` of the choice `Renorm`. That the fields of the notes
  allow this choice is `Prescriptions.plus`, not proved.
- `PowerDecay` is a step of an argument by contradiction. With `LogLower` it says the same as `AnomalyNonzero`.

## Open doubts
- `LorentzFixed` has the weakest support among the sector leaves: it is false without locality.
- Satisfiability is argued least well for `SameExpansion`, `NullInP` and `PlusCarried`.
- Leaves without a paper proof are listed at the top of `WANTED.md`.
- **Contact terms.** The estimates of the notes are for self-ordered fields, our labels are ordinary polynomials. For dimension at most 5 the
  difference is a number and the mean subtraction removes it (`post100_actual_physical_source34_20261230`). From dimension 7 on it need not be a number before
  the integration. This contradicts no leaf, since the leaves speak about limits after the integration. But no paper proof was found that ordinary
  polynomials of dimension 7 and higher obey the estimates. The statement that would close this is `ContactIsLower` in `WANTED.md`, with the leaves it touches.
- The upper and lower bound of the magnetic pair in the notes depends on estimates of November that were not checked again.
