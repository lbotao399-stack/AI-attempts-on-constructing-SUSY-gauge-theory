# Local polynomial density from Euclidean word tests

Adjoint overlap, D07.2, D08, D09 and D12, [task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proofs and verification.
The [GoT definitions](../gap_of_theory_20261227/GoT/Defs.lean) are by Hope7Happiness and Claude Opus 5.6.

[Operators, Theorem 3(c)](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L119-L123)
asks whether the **local polynomials of the constructed fields** applied to
the vacuum are total. [CommonFields.tensor_fields](TenEnd.lean) proves
[TensorClaim](TenClaim.lean). It replaces the previous
[Enough](../overlap_euclidean_energy_20261230/CteWordClaim.lean) condition
with scalar insertion and approximation tests on the original Euclidean
functional. See the [proof guide](CYCLIC.md).

For the field obtained by [the probe construction](../overlap_word_fields_20261230/README.md),
the theorem derives all five components of [MixedVacuum.Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean).
These are the forward spectrum, translation invariance of the vacuum,
adjoints, field translations and totality of the local polynomial vectors.
[The result](SifClaim.lean) includes a quantitative bound for every
energy power. The [output conditions](../overlap_euclidean_energy_20261230/UsEClaim.lean)
include approximation in each energy norm on the smooth domain, plus
separability under an exhaustive finite-dimensional label filtration.

## What remains to apply the theorem

* The physical limit, reflection and translation data, compatible spin
  cover and label data must be supplied. The word model needs admissibility
  under erasure, a chart of compact letters, simple probes, the interior
  insertion law and coverage in reflection seminorm.
* The [two probe rates](../overlap_word_fields_20261230/FdTwoClaim.lean)
  here use **fixed** finite-word maps at each label, spatial test and
  width. As flagged in [review of #2007](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2007#issuecomment-8217408905),
  smoothing a finitely differentiable layer and truncating a Schwartz
  tail naturally give stage-dependent maps. This theorem does not
  identify such maps with the fixed ones.
* The covariance, graded locality and sector conclusions require two
  further compact word tests. This package does not establish the full
  physical construction, the charge laws or an unconditional mass gap.
  No scores or scope change.

## Reproduction

Use Lean 4.19.0 with the pinned libraries of the
[gap verifier](../gap_of_theory_20261227/verify.py). From this directory run

~~~sh
python3 -I -B -W error cyclic.py --sources-only
python3 -I -B -W error cyclic.py --jobs 8
~~~

The [verifier](cyclic.py) accepts `--lean`, repeated `--library` and
`--replay-only DIR` for supplied objects. The [declaration table](declarations.tsv)
covers 83 new modules with 158 theorems, 85 definitions, 1 abbreviation
and 4 structures. The transitive axiom set of the 36 new endpoint theorems
is `propext`, `Classical.choice` and `Quot.sound`. None depends on `GoT.SYM`.

A trust-zero kernel replay with matched objects accepted 3,504 project
modules, 82,083 constants and 3,812 extension checks. The 231 statement
and support modules compiled separately to identical object bytes.
The generated client had SHA256
`08f8b9704a982b08075531976cf559b53f588389d0312ffe5f25b96585327b08`.
