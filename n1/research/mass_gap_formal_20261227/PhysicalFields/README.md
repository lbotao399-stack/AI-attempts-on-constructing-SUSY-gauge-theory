# A conditional spectral gap from short-distance measurements on physical rays

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Local bounds](../LocalBounds/README.md) · [Radial estimates](RADIAL.md) · [Lifted measurements](MARKED.md) · [Angular measurements](OBSERVED.md) · [Compact rotations](CIRCULAR.md) · [Euclidean annuli](EUCLIDEAN.md) · [Shell measurements](SHELL.md) · [Local relation](RELATION.md) · [Dotted modes](MODES.md) · [Energy bands](WINDOWS.md) · [Reference frame](REFERENCE.md) · [Physical rays](LABORATORY.md) · [Sampled currents](CURRENTS.md) · [Observable quotient](QUOTIENT.md) · [Parity samples](SAMPLES.md) · [Stress, readout and hypotheses](MEASUREMENT.md) · [Reproduction](REPLAY.md)

Shaoyang Guo operated GPT-6.3 Astra for this AI-assisted development and verification on 28–29 December 2026 (UTC+8). The mathematical reference is Kai Xu, [arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2), especially §§3, 6–7 and Appendices C–E. This is a conditional result for a common vacuum sector. It leaves open both H1 and U1 of the [completion standard](../COMPLETION.md).

## What the theorem says

The [main entry](LocalBounds/RadialGap.lean#L24) uses [exponential approximation of the original radial products](RADIAL.md). The even term has one finite-dimensional approximation across all integer energy cutoffs. Each offset term only needs unit energy. The [compact version](LocalBounds/RadialGap.lean#L62) uses separation by compact tests. Both versions keep the [specified angular projection](MARKED.md), the [Euclidean shell tests](EUCLIDEAN.md) and the [local relation](RELATION.md). The same conclusion holds in each formulation below. There is a common $d>0$ such that

* every reconstructed tensor component `D1.values` at cut $2d$ vanishes,
* $HP(d)=0$ and the range of $P(d)$ is the span of the vacuum, and
* every point $(p_0,\mathbf p)$ of the joint support of the physical spectral measure satisfies $p=0$ or $p_0^2-\|\mathbf p\|^2\ge d^2$.

The measure belongs to the given translation action. The proof gives no numerical value for the gap. The field evaluated in the conclusion contains the physical metric correction. [The stress argument](MEASUREMENT.md) derives its conservation from compact measurements of the mixed block and current. The [angular proof](ANGULAR.md) explains how finite samples replace the low-energy bounds. Its intermediate entry uses the zero trace representative. For physical measurements use the corrected entry above.

## Choosing an entry

| Available data | Entry |
| --- | --- |
| Matrix-element errors for the radial products, one angular projection per frame and compact comparisons | [RadialGap](LocalBounds/RadialGap.lean#L24) |
| One specified angular projection per frame, two offset readings and compact comparisons | [MarkedGap](LocalBounds/MarkedGap.lean#L24) |
| Finite local fits on a test basis and asymptotic comparisons for each spectator | [ObservedGap](LocalBounds/ObservedGap.lean#L24) |
| Unitary circle actions on the angular test spaces and covariance of one coefficient table | [CircularGap](LocalBounds/CircularGap.lean#L24) |
| Fixed annulus shapes with pointwise Wilson errors and the rotation Ward identity | [EuclideanGap](LocalBounds/EuclideanGap.lean#L24) |
| Two-insertion shell readings, their Ward identities and pointwise finite expansions | [ShellGap](LocalBounds/ShellGap.lean#L25) |
| A [scalar local relation](RELATION.md) and the same short-distance measurements | [RelationGap](LocalBounds/RelationGap.lean#L25) |
| One finite dotted decomposition and the [energy-band measurements](WINDOWS.md) | [ModeGap](LocalBounds/ModeGap.lean#L24) |
| Reference projections, scalar and two offset columns at unit energy, even radial word at integer cutoffs | [WindowGap](LocalBounds/WindowGap.lean#L26) |
| One [reference decomposition and measured mean](REFERENCE.md) with full matrix-element expansions | [ReferenceGap](LocalBounds/ReferenceGap.lean#L27) |
| Original products on smooth vectors with the [weighted remainder](LABORATORY.md#starting-from-matrix-elements) | [MatrixGap](LocalBounds/MatrixGap.lean#L25) |
| Restored radial words and errors at fixed cuts on [physical rays](LABORATORY.md) | [LaboratoryGap](LocalBounds/LaboratoryGap.lean#L25) |
| A common tensor expansion on all requested frames | [SampledGap](LocalBounds/SampledGap.lean#L23) |
| Additional generators with their variation and rotation laws and a finite list of requests | [CurrentGap](LocalBounds/CurrentGap.lean#L24) |

The [quotient argument](QUOTIENT.md) recovers measurements when compact tests fail to distinguish field vectors.

## What still has to be supplied

1. The sector, translations, generators, point family with the specified regular extension, charges, locality, cyclicity and a common strongly continuous spin action. Supply the physical dotted-charge and translation laws. The direct theorem assumes the parity samples cover the generators. [An alternative entry](LocalBounds/CurrentLaboratory.lean#L25) keeps compact variation and rotation identities.
2. A label realizing the compact test action of each parity component, plus scalar and unit samples. Supply the ordinary stress Ward identity as a [weak limit on vacuum words](LocalBounds/CurrentWard.lean#L38). The construction derives the current labels, both measurement identities, the readout, its distributional differentiation and the divergence law.
3. A linear spin group action on the field vectors with [compact covariance](LocalBounds/SlotSmear.lean#L30), the transformation laws of the scalar, vector current and a single quartic tensor realizing the primitive, and the measured scalar vacuum value $v\ne0$. The scalar relation uses $v^2$. Identifying this number with the microscopic $\xi$ requires matching.
4. For the main entry supply the [single decomposed preimage](MODES.md), [band measurements](WINDOWS.md), finite tensor orbits, charge columns, a scalar unit on all tests, compact statistics and the remaining [reference measurements](REFERENCE.md#what-is-chosen-once). The [compact alternative](REFERENCE.md#choosing-an-entry) derives several of these requirements using separation in the original field space. Fix the common angular data and finite part for each spatial direction before varying the spinor.

In particular this result leaves the actual nonvanishing proof, the realization of the continuum inputs and the microscopic matching of the Wilson data to the construction. It makes no change to the project score.

## Earlier reductions

The [earlier entry from translations](../LocalBounds/A2Gap.lean) starts from displacement hypotheses. The following steps construct progressively more of its input.

* [Time-line restriction](LocalBounds/LineLift.lean), [the two-site fields](LocalBounds/TimeSites.lean) and [the common seed](LocalBounds/CommonSeed.lean) relate compact point tests to actual separated words. [The displacement argument](LocalBounds/SharedDisplacement.lean) keeps the ordinary readout and both vacuum columns on the same regularization. Making separate primitive choices for different tests would not justify this step.
* [Ordered products](LocalBounds/WordBounds.lean) put the low-energy cuts only on the outside of a word. The [strong limit](LocalBounds/WordStrong.lean) treats the adjoint and original columns together. [The tilted time-line comparison](LocalBounds/BoostSites.lean) reduces the transformation of an ordered product to single-field weights.
* [Inward motion](LocalBounds/ActualSegment.lean) gives the identity on a finite logarithmic segment. [The collision identity](LocalBounds/CollisionStart.lean) uses the common finite part and the angular term. [Closed-subspace integration](LocalBounds/LocalIntegration.lean) and [the primitive construction](LocalBounds/PrimitiveLocal.lean) prove localization of the even output. The energy order is common while the constants may depend on the finite segment.
* [Polarization](LocalBounds/Polarization.lean), [the symmetric tensor span](LocalBounds/TensorSpan.lean) and [the dotted decomposition](LocalBounds/DottedRead.lean) give the finite high-spin readout. [The two-column argument](LocalBounds/C5Read.lean) obtains the strict timelike estimates from the field data. The [earlier reduction](LocalBounds/TensorRequests.lean) then passes the very same witnesses to the preceding implication.

The files under [LocalBounds](LocalBounds/) here extend the sibling [LocalBounds](../LocalBounds/) source root. Both use the module prefix `LocalBounds`. The [verifier](verify_fields.py) rejects duplicate modules, duplicate public theorem names, missing imports and unpinned source files.
