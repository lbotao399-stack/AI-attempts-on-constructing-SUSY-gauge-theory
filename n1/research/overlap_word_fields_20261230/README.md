# Constructing sharp-time forms and smeared fields from Euclidean words

Adjoint overlap, D07.2, D08, D09 and D12, [task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proofs and verification.
The [GoT definitions](../gap_of_theory_20261227/GoT/Defs.lean) are by Hope7Happiness and Claude Opus 5.6.

[Operators §1, (1)–(5)](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L53-L104)
asks for a field acting on the common smooth domain. The main theorem
[CommonFields.rates](RateEnd.lean) proves [RatesClaim](RateClaim.lean).
It starts from the [reflection construction](../overlap_euclidean_energy_20261230/README.md)
and finite probe sums evaluated in **the same** limiting word functional.
It constructs the following objects in order, with uniqueness at each step.

1. A spatial kernel on pairs of positive words, linear in the label and the
   spatial Schwartz test. Every entry is the limit of the probes.
2. A sharp-time form on the common smooth domain. Its matrix elements agree
   with the spatial kernel applied to the restriction at time zero. Both
   arguments have finite energy estimates.
3. A linear smeared operator field on that domain. All its matrix elements
   are absolutely integrable real-time slice integrals. It obeys the adjoint,
   translation, Hamiltonian commutator and energy laws. The
   [regularity statement](../overlap_euclidean_energy_20261230/FdClaim.lean)
   uses the smooth positive-word span as the testing core.

The proof uses [two chessboard estimates](FdTwoClaim.lean), heat differences,
and a vanishing scalar error. See [the proof guide](SHARP.md) for the
precise inputs. Neither an operator field, the convergence of the probes,
nor a field bound on the smooth domain is required as an input to this step.

## Scope and further inputs

The physical limit and reflection assumptions, translation regularity, a
[compatible spin cover](../overlap_euclidean_energy_20261230/CteData.lean),
and the probe tests remain explicit. The spatial spin and one-angle results
from the [rotation package](../overlap_rotation_groups_20261230/README.md)
are available on the same space. The bounds here are per label on Schwartz
tests. Uniformity on physical label quotients and the hypotheses for the
actual regulator require separate proofs.

[Final](HotClaim.lean) retains [Enough](../overlap_euclidean_energy_20261230/CteWordClaim.lean)
for totality of the **local polynomial** vectors. The positive-word span is
already a core. The latter fact alone does not prove local polynomial
cyclicity. Lorentz covariance and graded locality of the field further
require the corresponding compact word tests. No end-to-end construction,
charge identities, unconditional mass gap, score or scope change follows here.

## Reproduction

Use Lean 4.19.0 with the pinned libraries of the
[gap verifier](../gap_of_theory_20261227/verify.py). From this directory run

~~~sh
python3 -I -B -W error fields.py --sources-only
python3 -I -B -W error fields.py --jobs 8
~~~

The [verifier](fields.py) accepts `--lean`, repeated `--library` and
`--replay-only DIR` for supplied objects. The [declaration table](declarations.tsv)
covers 156 new modules with 360 theorems, 209 definitions, 6 abbreviations
and 4 structures. The transitive axiom set of the 64 new endpoint theorems
is `propext`, `Classical.choice` and `Quot.sound`. None depends on `GoT.SYM`.

A trust-zero kernel replay with matched objects accepted 3,421 project
modules, 81,732 constants and 3,564 extension checks. The 216 statement
and support modules compiled separately to identical object bytes.
The generated client had SHA256
`c4d10f2923aceb896be53e9f4c1c355eccf5ff72b7bbe0265e1ca7219cda4b46`.
