# Independent review: complete character derivatives and stress transfer

Decision: accepted after two notation introductions were moved before use.
The mathematical derivation and source registry are unchanged by those edits.

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Author: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`.
Human operator: Li Botao. Date: 25 November 2026.
Task: `october-pure-reproduction`, issue 112.

## Frozen bindings

| Object | SHA-256 |
| --- | --- |
| `understanding/character_derivative_stress_transfer_derivation.md` | `7aaabd469b1e545929ce6f1b99a0fa7de7ce7bd569c087e8c51d6794f7ffc420` |
| `understanding/character_derivative_stress_transfer_source_registry.json` | `cc5f4dd6d446c5cba81bf942f6291251e549ece884c19aa313ffc0007516dae3` |
| Author registry receipt | `2b73bd51bd5cf27cf4c5db5378f57752e213c0e1d493f2dd1e19ccccf424788c` |
| `review/character_derivative_stress_transfer_registry_independent_check.json` | `2b73bd51bd5cf27cf4c5db5378f57752e213c0e1d493f2dd1e19ccccf424788c` |

Committee source:
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
package `submissions/openai-20261028`. Standalone comparison:
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

## Independent reading and identity checks

I read the complete note and the complete original `Work/B09.lean`,
`Work/B09/Core.lean`, `Differential.lean` and `Shell.lean`.
I checked the actual `Window`, `shellGrad`, `shellSpin` and `StressLaws`
definitions; the complete `Ward` class-readback and distinctness adapters;
the original `useAt`, `Inclusions` and `Derivatives` contracts; the
actual `atom`, `slot`, `Resolution.Out` and `receives` definitions;
and the `Locals`, `Looms`, `Scripts` and final phase-assembly uses.
The earlier independently reviewed original-slab and Gram units retain
their separate producer scope.

The independent registry run passes 24 whole-file identities, 134 exact
declaration locations, 24 standalone-archive comparisons and 141 selected
supplier references. Its inspection counts are 82 definitions/contracts,
49 direct proof bodies and three explicit imported boundaries. Negative
controls pass. The receipt is byte-identical to the author's.

I independently recomputed the two additional library hashes and read the
stated direct proof bodies in the pinned Mathlib revision
`81a5d257c8e410db227a6665ed08f64fea08e997`:

| Additional library file | SHA-256 |
| --- | --- |
| `Mathlib/Analysis/Normed/Module/HahnBanach.lean` | `c91c0d811bde87e91ade493b401a8060b09d70851b8279f04c169213c7a77e0b` |
| `Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean` | `34dda53973ce6620e90d97d87ffcb2def082a34fa57875aa9ac07e088b43d434` |

These are manually checked library inputs, outside the 24 project-file
registry comparisons. The Hahn–Banach proof obtains the continuous
extension from the original seminorm bound and proves both operator-norm
inequalities. The integral proof uses the actual integrable-function
induction, including finite sums, the closed limit argument and
almost-everywhere equality. Their underlying general libraries remain
transitive inputs.

## Mathematical checks

1. **One common placement.** The exact width
   `d=max 0 (b+1−a)+1` and shift `s=(1−a) basis timeAxis` put every
   position in the finite configuration and the entire compact window
   inside one strict slab. The placement remains fixed in a neighborhood.
   Neither derivative proof differentiates a chosen placement.

2. **A full-space continuous evaluator.** The character is extended
   from the actual observable algebra as a bounded complex-linear
   functional. The source's fixed `atom` map then gives a functional on
   the full raw Hilbert operator space. Its agreement is required on
   complete valid word insertions. Multiplicativity, positivity and a
   norm-one bound on the extension are not used. The existing native
   atom construction is retained as an upstream boundary; no new
   subspace or field operation is introduced.

3. **Both complete external words.** `tester_ext` uses all positive
   left and right words, extends the left argument with the correct
   conjugate coefficients, and then uses the original dense right-word
   realization. The exterior consists of the complete reflected left
   word and complete raised right word, translated back by the same
   shift. Their positions lie strictly outside the entire middle slab.
   `matrix_of_placed` and `matrix_at_center` use an exact whole-word
   permutation and the unselected hierarchy's translation symmetry.

4. **Original fields through both tables.** The inclusion identity
   is first an equality of full operators by all external tests.
   The derivative identity uses the original norm-regular slab family,
   the identity derivative of the fixed translation and the exact
   original representative/class cancellation. The local equality with
   the evaluator is an equality on a neighborhood before taking its
   derivative. All resulting labels remain in the original `S.Field`
   system read by `S.useAt T`. No reverse null inclusion or pre-existing
   derivative identity for `T` is assumed.

5. **The whole window excludes every spectator.** The original tail
   positions avoid `tsupport χ` by `Window`. Every added exterior
   position avoids that same complete support because the support is
   inside the slab. Thus the extended configuration satisfies the exact
   original window predicate, rather than merely an exclusion from
   the support of the derivative.

6. **Full operator norm integrability.** A locally constant window
   has derivative zero on a neighborhood. The shell weight's closed
   support is contained in `tsupport χ` and excludes the center and
   every other original position. On that support the enlarged
   insertion is a valid padded configuration and is norm continuous.
   Off it the weighted operator is identically zero on a neighborhood.
   It is therefore a continuous compactly supported function with
   values in the full Banach operator space, and is Bochner integrable.
   No continuity or bound on invalid unweighted insertions is required.

7. **Both signed stress identities.** Continuous functionals commute
   with the already established operator-valued integral. The original
   translation law gives the full identity `−∑a U(a)=middle(...)`;
   the original rotation law gives `−∑a ∑b U(a,b)=middle(...)`.
   Both are established using every complete external pair before
   applying the character evaluator. The rotation multiplier uses
   exactly `y−x₀`. Adding external words leaves this distinguished
   center unchanged. The two negative signs, all spacetime sums,
   original grade-four stress label, and actual grade-changing or
   grade-preserving target label agree with `StressLaws`.

8. **Actual downstream use.** `Work.B09.answer` returns inclusion,
   derivative and stress laws for every receiving index. `Looms`
   passes them into B10 and `Scripts.incl/deriv/fluxes`.
   The later B13 spread is passed to B02 together with those same
   derivative identities. Thus the character regularity argument does
   not assume its own transferred derivative law. Unique heat ground
   is not a premise of this B09 transfer.

## Presentation changes and retained boundaries

Before acceptance I requested that the meaning of `Analysis.D` precede
its first displayed use, and that `Ortho.Skew` be explained before the
rotation multiplier. The author made those two changes. I checked the
source convention: `M4=Matrix Axis Axis ℝ` and `skewSpace` has
`star A=−A`, so its subtype is the original real antisymmetric-matrix
rotation-generator space. These additions introduce no replacement
notation. There was no mathematical correction.

The result is conditional on the original unselected hierarchy,
norm-regular spread, local inclusion/derivative/stress identities,
original atom map and character resolution/readings. Their producers
remain separate. This unit supplies neither a new contact-term
extension nor a character table as a periodic-cutoff limit. It does not
prove almost-everywhere selection or uniqueness for every character.

No original source, formal target, concurrency setting or proof object
was changed. I ran no Lean command. Registry identity checks and this
bounded independent source review are distinct from the official
compiler, axiom and Comparator gates, which remain governed by the
unchanged replay.
