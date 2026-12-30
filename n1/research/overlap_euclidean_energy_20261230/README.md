# One reflection space from ordered kernels to real-time fields

Adjoint overlap, D07.2, D08 and D09, [task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proofs and verification.
The [GoT data](../gap_of_theory_20261227/GoT/Defs.lean) are by Hope7Happiness and Claude Opus 5.6.
See [Reconstruction, Theorem 3](../overlap_adjoint_20261205/overlap_schedule_reconstruction_dec27.md#L222-L267)
and [Operators, Theorems 2 and 3](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L92-L121).

## What is constructed

[CommonTime.build](CteEnd.lean) proves [BuildClaim](CteBuildClaim.lean).
The quantifier order distinguishes what is produced before the next input is needed.

1. Start with [ordered cutoff and volume data](OsClaim.lean), stable reflection
   and [translation tests](OsMotionClaim.lean). Lean constructs the nonzero Hilbert
   space of the null quotient, its unit vacuum and closable Euclidean slab insertions.
   On this very space it constructs the positive-time operators $P(s)$ and all
   four real translations $U(x)$. Their joint action on words determines both
   families uniquely. Each open support cone of positive slope gives a total family.
   See [the comparison and time construction](TIME.md).
2. Supply [a strongly continuous spin-cover action covariant with these
   translations](CteData.lean). The resulting Poincaré representation has
   joint spectrum in the forward cone. The class of the empty word is a
   smooth translation-invariant unit vector. The [spectrum lemma](CteBare.lean)
   is independent of every field and charge. It instantiates a theorem about
   the representation using an auxiliary inhabitant of the GoT data type.
   None of those auxiliary operators enters the field conclusion.
3. For any raw labels, fields and charge data on that domain the positive
   words are smooth and their span is a simultaneous core in all energy
   graphs. The proof constructs a spectral heat calculus and identifies
   its operators with $P(s)$ for every nonnegative $s$. No external
   identification of Hilbert spaces is required. [CommonTime.words](CteWordEnd.lean)
   also works with a specified unitary intertwiner when a separate realization
   is available.
4. [The remaining tests](FIELDS.md) consist of finite insertion columns, an
   order-zero field estimate and compact adjoint and translation identities
   on individual words. Together they imply all five fields of
   [MixedVacuum.Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean),
   the all-orders field energy bound, the generator commutator and the common
   graph-core results. Finite exhaustive label layers then give separability.
   Two further tests give Lorentz field covariance, graded locality, the
   extremality–clustering equivalence and the compact central spectrum.
   See [the full conclusion](CteWordClaim.lean) and [the reusable
   reconstruction theorem](UsEEnd.lean).

## Physical scope

The physical hierarchy, including its two limits and the finite-matrix
comparison, still has to be supplied. So do the specific geometric and
translation inputs, the spin-cover action and the field tests above. A
translation-invariant vacuum need not be unique. These theorems do not settle
the interacting continuum construction, sector selection, supersymmetry or a mass gap.
No change to the regulator, mass range, assessment or scores.

## Verification

Use Lean 4.19.0 and the pinned libraries of the
[gap verifier](../gap_of_theory_20261227/verify.py). Run from this directory.

~~~sh
python3 -I -B -W error reconstruction.py --sources-only
python3 -I -B -W error reconstruction.py --jobs 8
~~~

The [verifier](reconstruction.py) also takes `--lean`, repeated `--library`
arguments and `--replay-only DIR` for supplied objects. The [table](declarations.tsv)
records 419 theorems, 189 definitions, 19 structures and one abbreviation in
211 new modules. The new modules compiled at trust level zero. Dependency
traversal found only `propext`, `Classical.choice` and `Quot.sound`.
None of the 73 new endpoints depends on `GoT.SYM`. The results are conditional
on the inputs in the independent statement files.

A joint kernel replay using matched objects checked 3,175 project modules,
79,773 constants and 2,721 extension declarations. All 158 statement and
support modules rebuilt separately gave identical object bytes.
The generated Lean client had SHA256
`26abf32a3d89b055f1a0299ac57537331fb0912c398279a831fc5e8481fdd0b9`.
