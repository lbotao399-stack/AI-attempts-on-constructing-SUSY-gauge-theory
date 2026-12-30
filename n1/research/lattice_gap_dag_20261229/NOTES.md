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
- **`Prescriptions`** looked like a leaf. Its data were free, and "some data exist" was equivalent to its conclusion. It is gone: `Renorm` asks only for what the nodes use, and no leaf depends on a definition of the prescriptions.
- **Several conditions on one map `P.R`.** The older notes choose one prescription for each highest dimension. #1905 makes one map from the schedule notes: the new labels of each dimension
  are normalized at an own interior level, chosen before the selections. Our nodes need in addition exact covariance under the reflections and parity. `OneMap.exists_levels` gives it by the mean over the finite
  group and invariant complements, for the plain and the ordered map at once.
- **"All fields" is not a condition on the lattice fields.** The label that replaces a lower field depends on the selection, so it cannot be a clause of `Renorm`. It is the leaf `Derivatives`, and only this one.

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
- **`Contact` in a weaker form, 2026-12-30.** It is now asked in the weaker form `ContactBounded` (2026-12-30): at mass 0 the number `r` of derivatives may depend on the number of fields; for the words of `FilledCells` it may not grow with the period, and the error is at most 1. `Contact` implies it (`Contact.weaken`). With one `r` for each set of labels the paper argument for the averaged scalar does not go through if a word is one group.
  The old names `massComparison_of_ordered` and `manyFields_of_ordered` keep their types, because merged packages use them; the roots use `massComparison_of_words` and `manyFields_of_words`.
- **Two texts that were false, found by the attacks of 2026-12-30.** (1) `Contact` spoke about all labels, but `Renorm` fixes the scalar `D.z` only for labels in `D.G`; for other labels it may be anything. The
  leaf now has the guard `V ∈ D.G`, and `ScalarCentred` holds in the whole box, with a number of derivatives that depends on the field only, because `Contact` speaks about tests in the whole box. (2) `FluxFormula` fixed
  the box before the test function `h`. With `h = 1` on the whole box its derivative vanishes on every site, so the flux is 0 and `κ e = 0`. The test functions are now fixed before the period, as in `BoxFlux`, which did not have this error.
- **A second attack on the repaired texts, 2026-12-30.** (1) `Contact` fails for scalars `D.z` that satisfy `Renorm` but are not those of the notes. No change: `D` and `o` are chosen together. The order of its quantifiers is that of
  #1910 Theorem 2 A: the statement holds at each fixed period, and only the number of derivatives depends on the labels. (2) `FluxFormula` survived; we took the weaker text that `BoxFlux` needs. (3) `PeriodicLocal.der` could be false for functions `E` with
  no relation to `P`, because `Derivatives` does not mention `P`. It now has the premises that the root has at that place.
- **A second reader of the changed leaves, 2026-12-30,** found no false text among the first eight. One premise was missing: `SeparatedWordsO` had `Choice` without `BoxFlux`, and only both together give zero vacuum energy.
- **The fields of the periodic torus.** `X.R0`, the renormalization at mass 0 for the small torus, was free data at positive mass. With `X.R0 = 0` all choices held, but the leaves
  `PlusCarried` and `MassZero` were false as soon as the other leaves they are used with hold and a limit exists (counterexample in Lean by the reviewer). In the notes the two tori have the same fields. `Renorm.atZero` now says
  `X.R0.ren = D.R.ren`; that `X.R0` commutes with reflections and parity is a consequence and no longer a hypothesis.
- **What we did not add.** The reviewer proposed that the bare coupling, `P.R` and `X.Z` do not depend on the period. In the notes they do: there is one bare coupling for each
  period and cutoff (Antiperiodic common §1), and the small torus takes the numbers of that pair (Gap application §1). What is common to all periods is the renormalized
  coupling. `Trajectory` does not state this; the leaves that need it (`LogLower`, `TwistedPair`) must be proved for a trajectory that has it.
- **Leaves that hold only for the data of the notes.** Most leaves do not hold for every admissible choice of the data, and are not meant to. `WANTED.md` lists what
  each group needs. Only `final_of_leaves` joins them: all leaves for one choice of the data.
- **`FreeLimit`** used one label for the field at a small scale. The notes use a sum of labels on derivatives of the test function. The leaf is now `FreeLimitLevel`, in
  the form of the notes; `freeLimit_of_level` proves the old text from it, with `Derivatives`.
- **Differences found by comparing each leaf with the notes** (`CONSISTENCY.md`). `PointFunctions`, `Rotations`, `SeparatedWords` lacked the premise of the notes that the
  vacuum energy is zero. `EuclideanWard` spoke about labels that are no lattice field. `MassZero` contained a statement about the bare plus bilinear that no note has;
  it was a leaf of its own for some time and is not needed any more (next point). `EnergyRemainder` was about free data; its content is now a clause of `EuclideanExpansion`.
  `AverageClosed` is about any theory with stated premises. The leaves of `Ring.lean` about labels lacked the premise that different labels are different fields.
- **`FreeLimit`, `SectorFreeLimit`.** The rescaling `T q` was free, so orthonormalizing at each scale proved them from the bound that they should give. The
  clause `CanonicalSize` now asks that `T q` scales by the canonical dimension up to a small power (`Checks/CanonicalSize.lean`). The limit form `Γ` is still not
  required to be the free one.

- **Ordered and plain fields.** The estimates of the notes are for self-ordered fields, our labels are ordinary polynomials. Up to dimension 5 the difference is a number and the mean subtraction removes it;
  from dimension 7 on it depends on the link field. Our leaves asked for the plain fields what the notes prove for the ordered ones. Now six leaves are about ordered fields, as in the notes, and one leaf, `Contact`,
  joins the two (upstream's notes #1884 and #1910).
- **Three leaves that were not needed.** `MassZero` follows from `MassComparison` with `Contact` (`massZero_of_near`): no second comparison of masses is needed. `PlusMass` and `PlusCarried` spoke about the bare plus
  bilinear next to renormalized fields. MG Twisted pair (2) calls it "the exact identity": the renormalized field of that label **is** the bilinear times a number on each lattice. `Renorm.plus` says this, and both leaves are gone.
- **Vacuum energy.** `BoxLimits`, `LargeDeficits`, `EnergySign`, `RatioVolume` were about four free sequences, and `BoxFlux` had a form that no note has. They are now proved from estimates in the form of the notes
  (`Energy/Family.lean`, `Energy/Flux.lean`) and two closed statements of analysis.

## Points settled before the freeze
- **Ordered fields** (one gap, once 21 leaves): six leaves in the form of the notes and one leaf `Contact`. `Final` is unchanged.
- **`FilledCells`** is not split further. The notes state three things: the vacuum integral is not too small (`VacuumLower`, from `Grid` and the choice of couplings), the numerator is bounded (`FilledNumerator`), and the quotient.
  The glue is proved. The steps from the renormalization group estimates to the numerator are proved in #1766; what is left there (a `Representation`) is equivalent to `FilledNumerator`.
- **`MassZero`, `PhiIsPlus`, `ReflectionPositive`.** The first is proved from `MassComparisonO` and `Contact`. The second is the condition `PlusName` on the list of names. For the third the step from the plane of the note to the
  plane 0 is written in #1913 §2; it uses that the limit at a fixed period is invariant under all translations.
- **One map for all dimensions.** Clauses of `Renorm` from the notes: `generators`, `reflection` (Reflection note §5), `atZero` (Periodic functional §1), `scalar`, `linear`, `shift` (averaged scalar, Translations note §2), `plus` (Twisted pair (2)).
  Ours: `fields`, `notes` (exact covariance; the notes have it for each new label, `exists_levels` proves that one map can have it for all). That one map has all fields is #1905 and enters in `Derivatives` alone.
- **Definition of the prescriptions.** No leaf mentions them. A proof of a leaf for the fields of the notes needs their definition; `DATA.md` §3 says who gives it.

## Decisions
- Choices are separate from leaves: `Choice`, `Chosen`, `Named`, `PlusName`, `Renorm`, `AdjointIsReflection`. A choice is something the prover may arrange; it is not a claim.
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
- `PlusRenormalized` was a leaf. It only says how the fields at mass 0 and the scalar `X.Z` are chosen, so it is now the clause `plus` of the choice `Renorm`. That the fields of the notes
  allow this choice is MG Twisted pair (2); not proved in Lean.
- `PowerDecay` is a step of an argument by contradiction. With `LogLower` it says the same as `AnomalyNonzero`.

- **The split (`Split/`, `final_of_small`).** The limit theories are made in the proof, not given, so `Chosen` and `Named` can hide no claim. One was hidden there: a variation of a field that is 0 is 0. It is the proposition `VariationDescends`, a theorem from the leaf `WardBesideHalf`.
- Leaves about the functions of the words are asked for functions that are smooth at different points. Without it the leaf would speak about every function that is equal almost everywhere, and would be false.
- `LatticeCharge` is stated at mass 0. The first version had the mass of the programme, where the charge modulo four is no symmetry.
- `Frame.step` was added after a proof of `ScalarStep` on paper needed it: the frame at short distance is one map for all dimensions.
- The gluino mass of the programme is not fixed by the family of couplings. The first version of `rest` fixed it before the cutoffs were known, so the residual mass of the notes, which depends on the plateau of the cutoff, could not be used.
- The cutoffs of `freeM` are radial by definition. The first version took any smooth cutoff, which need not be invariant under rotations.

## Open doubts
- `LorentzFixed` has the weakest support among the sector leaves: it is false without locality.
- Satisfiability is argued least well for `SameExpansion` and `NullInP`.
- `PartitionSize` for the twisted boundary condition: the note says that the packets of the periodic case apply again and does not go through them.
- `FluxFormula`: at a fixed period the label of the current may depend on the cutoff. The parts are in the notes: the labels converge first in the cutoff at each period, then in the period (`overlap_schedule_older_fields_dec26.md`, Theorem 2, proof (a)), and `overlap_trace_action_dec26.md` has the limit in the cutoff. That they together give this one formula is not written. Written since then in OA `overlap_flux_fixed_period_dec30.md` (#1999), on a selection of cutoffs first and of periods second; `Choice` allows it.
- Leaves without a paper proof are listed at the top of `WANTED.md`.
- The upper and lower bound of the magnetic pair in the notes depends on estimates of November that were not checked again.
