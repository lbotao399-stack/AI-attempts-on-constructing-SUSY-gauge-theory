# Central spectrum, chiral integrals and the sector rank test

Adjoint overlap, D12, [task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and verification.
The [GoT field language](../gap_of_theory_20261227/README.md) is by Hope7Happiness and Claude Opus 5.6.
We use [Schedule and sectors, Theorems 3–5](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L95-L158)
and the [field values](../overlap_sector_values_20261230/README.md).

## Constructing the scalar coordinates

[SectorSpectrum.spectrum_model](GsEnd.lean) starts from a unit vacuum,
[Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean) and
[Graded](../overlap_mixed_abelian_20261230/AmLocality.lean). It constructs
a [compact Hausdorff model](GsClaim.lean) for the algebra of all bounded
operators satisfying the single-field weak commutation tests. The Gelfand
map is isometric. The vacuum gives a unique regular Borel probability
with positive mass on each nonempty open set. A positive functional on
local polynomials dominated on squares by $c$ times the vacuum functional
has a unique continuous density taking values in $[0,c]$, and conversely.
Every state-preserving star automorphism gives a unique measure-preserving
homeomorphism with the stated action on the continuous functions.

The [cyclic realization](CyClaim.lean) identifies scalar $L^2$ isometrically
with the entire translation-invariant subspace. It sends the constant one
to the vacuum and intertwines multiplication with the algebra action.
The [integrated theorem](CyBundle.lean) constructs the indicator vectors and
continuous field coordinates needed in the preceding chiral moment argument.
For each finite list of chiral fields the vacuum kernel at **all distinct points**
is the integral of the product of their coordinates. For that list, each
admissible family of scalar kernels agrees with this product on one conull
set simultaneously at every injective configuration. The order of quantifiers
is in [Equations](CyMomentClaim.lean). The additional hypotheses are the
charge data, nonzero normalization, an energy bound and the spin sign.

The [finite symmetry](SYMMETRY.md) and [sign criterion](SIGN.md)
yield [selection](EqSelect.lean) under the stated charge, totality and
invariance hypotheses for a generating family. If the distinguished scalar
is chiral, its repeated odd moments vanish. This permits a nonzero field
coordinate, whose nonvanishing is equivalent to positive mass of its nonzero set.

## Further inputs and conclusions

* [Rotation of words](WORDS.md) and the [scalar test](SCALAR.md) give criteria
  for extending the local boost formula and fixing translation-invariant
  vectors under the spin cover.
* The [rank argument](RANK.md) and [heat comparison](HEAT.md) give a simultaneous
  subsequence and a criterion for injectivity and infinite dimension in both
  parities. For local polynomials the [coefficient theorem](UvPEnd.lean)
  identifies the $L^2$ coefficient with the continuous transform of the
  invariant lift. The [limit statement](UvPClaim.lean) uses the two scalar
  ultraviolet limits to obtain one subsequence for a countable family.
  It keeps the fixed-time ultraviolet limit separate from the large-time limit.

The physical realization of the field hypotheses, the required free
comparison and ultraviolet estimates, and a full direct integral of pure
theories remain open here. No regulator, mass domain or assessment changes.

## Verification

Run from this directory with Lean 4.19.0 and the pinned libraries of the
[gap verifier](../gap_of_theory_20261227/verify.py).

~~~sh
python3 -I -B -W error spectrum.py --sources-only
python3 -I -B -W error spectrum.py --jobs 8
~~~

The [verifier](spectrum.py) accepts `--lean`, repeated `--library` arguments
and `--replay-only DIR` for supplied objects. The [declaration table](declarations.tsv)
lists 265 theorems, 124 definitions and nine structures across 154 new modules.
Each module compiled at trust level zero. The dependency traversal found only
`propext`, `Classical.choice` and `Quot.sound`. None of the 55 new endpoints
uses `GoT.SYM`. All 102 statement and support modules rebuilt apart with
identical object bytes. The joint kernel replay on matched objects accepted
2,864 project modules, 10,808 including libraries, 77,111 constants and 1,843
extension checks. The kernel client SHA-256 is
`ff39208664b0651e7e35182b856876d39fe1357bfe047e7b8d36a7cbc85004c1`.
