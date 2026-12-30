# Reconstructing fields with a sequence of smooth slab maps

Adjoint overlap, D07.2, D08, D09 and D12, [task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proofs and verification.
The [GoT definitions](../gap_of_theory_20261227/GoT/Defs.lean) are by Hope7Happiness and Claude Opus 5.6.

The [review of #2007](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2007#issuecomment-8217408905)
raised a problem with applying the fixed-layer estimate in
[Operators §§3–4](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L263-L423).
Smoothing the time profiles and cutting off the spatial tails may change
both layer maps at every stage. [MovingSlabs.controlled](VryEnd.lean)
allows this variation. It suffices to check uniform power estimates and
the Cauchy property of *undifferentiated* matrix coefficients on pairs
of individual words, together with a scalar contact error.

[CommonFields.from_density](NtvEnd.lean) proves the
[reconstruction statement](NtvClaim.lean) using these estimates,
a continuous one-insertion density with the specified phases, and
same-list Schwinger kernels on disjoint supports. Its conclusions include
unique spatial coefficients, matrix form and smeared field in the stated
classes, quantitative energy loss and the five
[Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean) laws.
The [proof guide](SMOOTH.md) gives the order of the limits.

## Inputs still needed

* The physical path with its limit and reflection conditions, admissible
  word geometry, translation regularity, compatible spin cover and labels.
* A finite [frame](ToVFClaim.lean) on the chart, erasure, admissibility
  under retesting, the two kinds of scalar kernel data and density of
  disjoint words in the reflection seminorm.
* [ChangingRates](VryClaim.lean) for the encoded profiles. The proof
  supplies profiles and proves the implication from the rates. It does
  not estimate the error for a particular smoothing and cutoff sequence.
* The [additional conclusions](../overlap_local_cyclicity_20261230/SifClaim.lean)
  about covariance, grading and the centre require the two word tests.
  No change to construction scores, regulator, mass range or gap status.

## Reproduction

Use Lean 4.19.0 with the pinned libraries of the
[gap verifier](../gap_of_theory_20261227/verify.py). From this directory run

~~~sh
python3 -I -B -W error slabs.py --sources-only
python3 -I -B -W error slabs.py --jobs 8
~~~

The [verifier](slabs.py) accepts `--lean`, repeated `--library` and
`--replay-only DIR` for supplied objects. The second compilation of the
statement graph runs in a fresh directory with its own search path.
It uses the requested job count, compares every object and retains all
previous kernel checks. The generated replay program factors out the
declaration list and the endpoint tests to keep elaboration depth bounded.
The [declaration table](declarations.tsv) covers 31 new modules with
59 theorems, 37 definitions and 1 structure.

For the recorded matched-object run we used `--jobs 64 --replay-only DIR`.
The kernel accepted 3,535 project modules, 82,243 constants and 3,909
extension checks. All 237 statement and support modules compiled apart to
identical objects. A separate dependency traversal found only `propext`,
`Classical.choice` and `Quot.sound` in the 13 new endpoint theorems and
no dependency on `GoT.SYM`. The generated kernel client had SHA256
`02edf7536daf46e81ecdd4b6189deb983e6eeeb1b2cad47dba16fe00ec42c2d2`.
