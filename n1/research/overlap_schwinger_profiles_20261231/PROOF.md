# Integrating the Euclidean reading

The question comes from [Sectors §6,
(14)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L484-L531)
and the separated [smooth profiles in Short
§1](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L124-L130).
A statement about smooth smears does not permit substitution of point
masses. The present argument integrates the point identities inside
Lean and returns to the original Schwinger functional.

## One lift for every scale

Clamp the time coordinate to [lo, hi] and subtract the time component
from the position. These operations give a positive time and a spatial
point on the whole integration domain, and agree with the original
coordinates on the support. [SkrPlant](SkrPlant.lean) extracts a
continuous family of translated heat kernels from reconstruction.
[SkrEnd](SkrEnd.lean) integrates it against the compact test in Schwartz
space. Every continuous linear functional evaluates the lift as the
corresponding scalar integral.

Dilation acts on that same lift. [SkrScale](SkrScale.lean) evaluates
the integral functional after dilation and proves zero integral
exactly. [SkrFields](SkrFields.lean) applies continuous field matrix
elements instead. Each field in the resulting weak integral contributes
a factor `r⁴`. The conjugate on the first vector comes from the
inner-product convention.

## The invariant projection

For a row with two independent points `x,y`, take the pair vector
at times `r(d−x₀), r(d+y₀)` on the support. Its two weights are
the conjugate at `x` and the original test at `y`.
[SkrDouble](SkrDouble.lean) establishes Bochner integrability on the
product space and computes both weak pairings. [SliPair](SliPair.lean)
keeps the time difference positive throughout the clamped domain.
[SliProj](SliProj.lean) proves equality with the required mixed product
after projection against invariant vectors. Projection can decrease
the squared norm. [SliFour](SliFour.lean) expands the entire squared
norm of the sum, including all cross terms.

## Back to the native functional

[SorOrder](SorOrder.lean) proves all six strict inequalities for the
four slots. The two outer blocks are separated because `d > hi`.
Inside each block separation follows from `lo > 0`. Strict ordering
allows the original kernel identity to be used on the full supports.

[SorSplit](SorSplit.lean) first integrates slot 1 and then slot 0 in
the outer two variables. This reversal is required by the reflected
first block. [SorChange](SorChange.lean) controls the volume under
reflection, shifts and dilation. [SorCoords](SorCoords.lean) and
[SorProduct](SorProduct.lean) identify the coordinates and the product
of the test factors. [SorEnd](SorEnd.lean) proves exact equalities for
the two and four slot readings. Complex conjugations are retained
before taking the real part.

The [point identities](../overlap_point_profiles_20261231/PROOF.md)
are used only inside the proof. Their pointwise asymptotic criterion
is not a premise. The long-time step and the fluctuation bound use the
[heat limit](../overlap_heat_projection_20261231/PROOF.md). The
resulting smears, levels and error tests are then passed to the
[mixed moment result](../overlap_sector_moments_20261231/README.md).
