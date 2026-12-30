# What remains to be verified for the fields

[CommonTime.Consequences](CteWordClaim.lean) separates the positive-word
conclusions from four field tests and two optional symmetry tests. All tests
refer to the same reflected form, field map and translation representation.

## The common domain

Compact supports in the open positive half-space give a
[common backward margin](FdOsRetreat.lean) for each finite word.
Consequently each word is the image of a positive-time shift. The
[smoothing estimate](FdHeatEnd.lean) puts these images in every energy
graph. The [word core](FdOsEnd.lean) approximates a smooth vector by **one
sequence** in the word span simultaneously in all the energy norms.
Spatial translation stability of that span is unnecessary.

## Four tests for the seed

1. [Enough](CteWordClaim.lean) requires each reflected scalar column to be
   a finite linear combination of the empty column and [tested columns](ToVTInput.lean).
   For each tested column, ordinary compact, real, nonnegative tensor smears
   of unit mass must reproduce the indicated Euclidean one- and two-word
   kernels and the original joint weight. On the real-time side they must
   reproduce matrix entries **and the diagonal** of the ordered heat product.
   At distinct insertion times the centre entries must agree. The continuity,
   support and compactness conditions in that statement are part of the test.
2. [Bound](FdClaim.lean) is the $k=0$ estimate with one finite loss and one
   finite family of Schwartz seminorms per label.
3. [WordStar](FdTestClaim.lean) tests the adjoint relation on each pair of
   generating words, with compact input test and the conjugate test.
4. [WordMove](FdTestClaim.lean) tests the corresponding translated matrix
   elements, with the translated ket and the translated smear.

The [finite tests](ToVTEnd.lean) give shrinking families and the scalar
limits needed for [smeared packets](ToVClaim.lean). [Real-time totality](ToVEnd.lean)
then follows by induction on ordered products, stability under spectral
multipliers and passage to weak limits. This step distinguishes real-time
local polynomial vectors from the positive-time word vectors.

[Extending from words](FdTestEnd.lean) gives the weak forms on the core.
[Adjoints and translation covariance](FdEnd.lean) extend to the smooth
domain. [Differentiation](FdGenerator.lean) and [induction](FdEnergy.lean)
give the field estimate at every graph order with the same loss. The
[closed-operator conclusions](FdClaim.lean) include closability, a core for
each closure and the indicated adjoint inclusion. The graph approximation
by local polynomial vectors in [Output](UsEClaim.lean) has the requested
order and accuracy as separate parameters.

## Additional symmetry tests

[WordLorentz and WordLocal](FdTestClaim.lean) test the spin-cover action
on smeared fields and graded exchange at spacelike separation.
[CommonReconstruction.sectors](UsEEnd.lean) then yields the equivalence of
extremality and clustering and the [compact spectrum model](../overlap_sector_spectrum_20261230/GsClaim.lean).
Neither extremality nor clustering is assumed or concluded individually.
These statements impose no charge algebra and prove no vacuum uniqueness.
