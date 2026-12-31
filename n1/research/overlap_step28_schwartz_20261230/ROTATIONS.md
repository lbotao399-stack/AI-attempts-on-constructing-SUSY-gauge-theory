# Ordered Euclidean charts and graded locality

For a fixed regulator sequence $L$ and patch family $P$, assume
[Sampled](ChargeLimit/CountedEnvelope.lean), equivalently convergence on
the full ordered test space and the [envelope](RECONSTRUCTION.md).
[Rotation.rotation_iff](ChargeLimit/RotationCriterion.lean) proves

$$
 \operatorname{ChartTests}(L)
 \ \Longleftrightarrow\
 \operatorname{RowChecks}(\operatorname{decoded}(P,L)).
$$

The two assertions on the right are invariance of the vacuum row under
every real spin transformation and graded exchange of adjacent spacelike
fields with arbitrary compact spectators. This equivalence does not use
positivity, a Hilbert realization, a vacuum law, current conservation or
a choice of charges. The proof handles the two-to-one spin lift in the
article conventions. Translation invariance follows [separately](ChargeLimit/CommonTranslation.lean)
from zero total frequency.

## What to check at finite regulator

A [reading](ChargeLimit/ChartReading.lean) at order $k$ consists of a
configuration $x$ with strictly decreasing Euclidean times and an array
$c$ on label lists of length $k$. At regulator $n$ and mollification
index $d$, take the following sum, using the same coefficient table for
all terms.

$$
 A_{n,d}(x,c)=\sum_l c_l\,
 \frac{\operatorname{latticeCorrelation}_n(l,\operatorname{pointTest}(x,d))}
 {\prod_a\operatorname{timeFactor}(l_a)}.
$$

The time factors belong to the labels in the sum, including all changes
of label. The mollifier is [eventually ordered](ChargeLimit/PointKernel.lean)
for every fixed center. For two readings $v,w$, `Matches` requires,
for each integer $r\ge0$, arbitrarily large $d$ for which arbitrarily large
$n$ satisfy

$$
 |A_{n,d}(v)-A_{n,d}(w)|\le 1/(r+1).
$$

The nested quantifiers matter. Choosing one fast shrinking diagonal would
not give this test. The equivalence [matches_iff](ChargeLimit/ChartReading.lean)
uses the inner limit at every sufficiently large fixed $d$, then the
outer point limit. No joint estimate or common rate enters.

Write $R_\theta$ for the [rotation](ChargeLimit/RotationCharts.lean)
$(x_2,x_3)\mapsto(\cos\theta\,x_2-\sin\theta\,x_3,
\cos\theta\,x_3+\sin\theta\,x_2)$, with time at coordinate 3. Let
$M(A)_{lm}$ be the product of the article covariance entries, and
$B(s)_{lm}$ their [entire rapidity continuation](ChargeLimit/BoostTuples.lean)
for boosts in this plane. Write $\eta(l_i,l_j)=-1$ for two strengths
and $+1$ otherwise. For each $k$ choose a width $1/(q+1)$.
The [panel](ChargeLimit/RotationTests.lean) consists of the following
pairs whenever **both displayed centers** have strict descending times.

| Condition | Left | Right |
|---|---|---|
| $A$ fixes the time axis | $(x,\delta_l)$ | $(L(A)x,M(A)_{l,\cdot})$ |
| $\lvert\theta\rvert<1/(q+1)$ | $(x,\delta_l)$ | $(R_\theta x,B(i\theta)_{l,\cdot})$ |
| $0<\theta<1/(q+1)$, $\sigma=(i,j)$ adjacent | $(R_\theta x,B(i\theta)_{l,\cdot})$ | $(R_{-\theta}(x\circ\sigma),\eta(l_i,l_j)B(-i\theta)_{l\circ\sigma,\cdot})$ |

The base $x$ of the last comparison may have a tie. Neither reading uses
an equal-time test. Check `Matches` on the [countable dense subset](ChargeLimit/ChartPanel.lean)
of the panel, jointly in both centers and both coefficient arrays.
The subset is selected from the kinematic panel independently of $L$.
The selection by separability is noncomputable. This is a countable
criterion for a sequence of exact integrals, with no finite decision
procedure claimed.

## Forward proof

1. [Interpolation](ChargeLimit/EuclideanLine.lean) and the one-variable
   identity theorem propagate the [two angular comparisons](ChargeLimit/AngularTests.lean)
   through the intersections of the relevant ordered tubes. The
   interpolation preserves the imaginary times and shrinks imaginary
   spatial components along the segment. It commutes with the imaginary
   boost charts, also with reindexing.
2. Analyticity in rapidity gives [all real boosts](ChargeLimit/RealBoost.lean).
   [BoostPull](ChargeLimit/BoostPull.lean) identifies the transformed
   frequency functional by uniqueness, keeping every suffix restriction.
   [SpatialRow](ChargeLimit/SpatialRow.lean) uses the common positive
   heights and product volume. The [explicit decomposition](ChargeLimit/SpinDecomposition.lean)
   of any spin element as rotation, boost and rotation proves full
   covariance. The residual factor belongs to the actual stabilizer
   in the spin group.
3. For adjacent $i,j=i+1$ set $d_a=k-a+\mathbf 1_{a\ge j}$. The
   [partial displacement](ChargeLimit/TiedHeight.lean) has imaginary time
   $-t d_a-\varepsilon(k-a)$. First let $\varepsilon$ decrease to zero
   with $t>0$ fixed. Then let $t$ decrease to zero. The multiplier along
   the tied direction may have zero decay along a spectral face.
   [WeakDamping](ChargeLimit/WeakDamping.lean) proves the required
   Schwartz multiplier limit even in this case. The [two limits](ChargeLimit/TiedBoundary.lean)
   are iterated.
4. For $x_{i2}-x_{j2}>|x_{i3}-x_{j3}|$, opposite small angles put
   the two orders [inside their tubes](ChargeLimit/TurningPair.lean) at
   the first limit. All other gaps remain strict. The angle can be
   chosen [uniformly on a compact support](ChargeLimit/TurningSupport.lean).
   Recover both integrals in their [interior charts](ChargeLimit/TiedIntegral.lean)
   and apply the crossed identity. The second limit gives
   [exchange in the wedge](ChargeLimit/WedgeExchange.lean).
5. Spatial rotations can orient any spacelike displacement. Nonzero
   products of spin matrix entries [preserve the exchange sign](ChargeLimit/RotatedExchange.lean).
   Two [finite localizations](ChargeLimit/LocalRotations.lean) with smooth
   cutoffs suffice for arbitrary compact spacelike separated supports.
   [Angular.exchange](ChargeLimit/AngularExchange.lean) includes empty
   spectator lists. [CompactExchange](ChargeLimit/CompactExchange.lean)
   removes the test cutoffs when assembling the Gram axioms.

## Reverse proof

[RowContinuation](ChargeLimit/RowContinuation.lean) identifies the
transformed distribution on products, then uses tests matching the phase
near the joint cone. For spatial rotations the transpose is the
[inverse rotation](ChargeLimit/SpatialDual.lean). For boosts it is the
same boost. Recover [spatial comparisons](ChargeLimit/SpatialConverse.lean)
and the [fixed-order comparison](ChargeLimit/FixedConverse.lean) on a
patch. [Euclidean chords](ChargeLimit/ChartChord.lean) extend the latter
through the overlap.

At $t=1$, the tied multiplier is a Schwartz function of the one real
coordinate $\langle\operatorname{Im} z,\xi\rangle$, pulled back to
joint momentum, where $z$ is the tied displacement. [Fourier synthesis](ChargeLimit/LayerWave.lean)
expresses the partially closed word as an integral of
[real translations](ChargeLimit/LayerShift.lean). The two exceptional
slots receive the same translation. Locality therefore persists under
the integral. [Product mollifiers](ChargeLimit/PatchLimit.lean) recover
the [common-face equality](ChargeLimit/FaceExchange.lean) near a reference
configuration at zero real times with all spatial positions ordered along
axis 2. [Short complex paths](ChargeLimit/FaceIdentity.lean) give an
open Euclidean patch of equality. Chords then recover
[the full crossed comparison](ChargeLimit/CrossedConverse.lean) for every
sufficiently small positive angle. At each order finitely many adjacent
positions suffice and the resulting interval works for all label lists.

## Assembly and scope

For a canonical array, [euclidean_local_iff](ChargeLimit/NativeConstruction.lean)
identifies sampled convergence and local moments with sampled convergence,
eventual nonzero normalization, [asymptotic reflection](REFLECTION.md)
and the chart tests. The spectrum follows. Adding projected adjoint bounds
gives an exact bounded-law criterion. Adding the fixed-coefficient Ward
tests as well gives the bounded charged-law criterion before interaction.
`Sampled.from_charts` uses the short-distance comparison and common Ward
fits to conclude `Paper.SuperYangMills`. It derives normalization from the
comparison. Establishing these estimates on the selected microscopic
sequence remains an independent task.
