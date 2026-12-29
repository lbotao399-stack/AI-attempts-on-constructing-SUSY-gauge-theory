# Native short-test approximation and decay of the original point compression

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [H1 and U1 diagnostics](../mass_gap_h1_u1_progress_20261228/SCORE.md) · [Verified source list](sources.json) · [Replay](REPLAY.md)

Shaoyang Guo (guoshaoyang-pku) operated GPT-6.3 Astra for the derivation, Lean proofs and replay on 28–29 December 2026. This is a conditional analysis of the native continuum argument in Kai Xu, [arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2), Appendix D. It uses the finite-band ultralimit of the [native cone-density work](../mass_gap_h1_native_cone_density_20261228/README.md). There is no change to the regulator, physical source family, grading or score.

## A common cutoff sequence for the two marked marginals

[TailThreshold](TailThreshold.lean) selects periods and fine cutoffs
*before* taking a countable family of cuts. Its new physical input is
a lower-tail estimate on two measurements on the **same microscopic
configuration**. The finite calculation, the selection argument and the
conditional application to sectors are separate steps.

### What to measure

Use [MarginalWitness](MarginalWitness.lean) to choose two nonnegative
profiles $f,g$ in a common box with separated supports. Keep that pair
fixed while varying both regulators. At a configuration $U$, let
$A,X,B$ be the three endpoint densities for $(f,f),(f,g),(g,g)$.
The two marginals use the common second profile $f+g$, giving
$L=A+X$ and $R=B+X$. These quantities include the twisted gauge weight.
The [finite comparison](MarginalPair.lean) uses the reversed covariance
inequality $AB\le X^2$ for the original site weights. It also handles
zero gauge weight. Pointwise,

$$
X\le\min(L,R)\le 2X,\qquad LR\le X(L+R).
$$

Multiply all three readings by the same factor
$m^2/Z_{\mathrm{vac}}$. Write $F,G$ for the two normalized marginals
and $b=\int\min(F,G)$ for [commonWeight](MarginalMass.lean).
Integration is over the original links. Only the scalar vacuum integral
enters the denominator. No absolute continuity of a marked law with
respect to a vacuum law is needed.

There are two equivalent ways to test $b\ge r$ for $r>0$.

* [Selectors](MarginalSelectors.lean) require
  $\int_E F+\int_{E^c}G\ge r$ for every measurable set of configurations.
  Equivalently, $\int|F-G|\le\int F+\int G-2r$.
* [Signed probes](MarginalBudget.lean) require integrable real functions
  $u,c$ with $\int u\ge1$, $\int c\le1/r$, $c\ge0$ and
  $u^2\le Fc,\;u^2\le Gc$ almost everywhere. When $b>0$, choosing
  $u=\min(F,G)/b$ and $c=\min(F,G)/b^2$ attains the optimal cost.

The finite positive bound obtained from a [patch](MarginalWitness.lean)
may shrink to zero. Overlap observed after projecting to coarse links
can be larger than the microscopic overlap.

### How the two regulators are chosen

For a finite coupling measure $\mu$ let $w_{i,k}$ be measurable
nonnegative extended costs. If there is one finite $C$ such that,
for each period index $i$, $\int w_{i,k}\,d\mu\le C$ for every
sufficiently large $k$, then [common_regulators](RegulatorDiagonal.lean)
gives almost every coupling a finite $B>0$ and increasing sequences
$p,\phi$ with

$$
w_{p(i),\phi(k)}(x)<B\quad(i\le k).
$$

The cutoff at which the integral bound starts can depend on the row.
[SeparateCutoffs](SeparateCutoffs.lean) proves why a zero lower limit in
each row alone is insufficient. In the example, cutoff $k$ serves only
the row given by the first coordinate of the unpaired integer $k$.

The proof records $\inf_{k\ge N}\max_{i\in I}w_{i,k}(x)$ for each
nonempty finite set $I$ and each $N$. It takes a
[limit law](RegulatorLaw.lean) of the record together with the current
cost column on a compact product. Closed inequalities retain the
bounds of the record by the new column. [Truncation](RegulatorMoment.lean)
and Fatou give infinitely many bounded entries. The
[projection argument](RegulatorLift.lean) transfers this conclusion
to almost every original coupling with its record unchanged.
The recorded infima then yield one fine cutoff for each finite prefix.
No measurable selection of sequences as a function of the coupling
is required.

### The remaining lower-tail estimate

For each $\varepsilon>0$, [smallLowerTails](RegulatorTails.lean)
asks for one $r>0$ such that, for all sufficiently late periods in
the chosen cofinal set, and then for all sufficiently fine cutoffs,

$$
\mu^*\{x:b_{i,k}(x)<r\}\le\varepsilon .
$$

The fine threshold may depend on the period. [LowerTail](LowerTail.lean)
charges measurable hulls of the bad sets only at indices satisfying
the respective outer-measure bounds. Summable allowances give a
single cost with integral at most one. At a coupling with bounded
cost, a charge above that bound forces the corresponding positive
lower threshold. Adding the exponential shift cost preserves the
period estimates below.

[Physical cutoffs](TailCutoffs.lean) keep this bound through further
extraction for any countable set of cuts. In the resulting ordered
limit, the lower bound holds eventually in the fine cutoff at each
sufficiently late period. [MarginalPrice](MarginalPrice.lean) needs
only recurrence for a compatible local comparison. It gives
$\operatorname{Im}\xi=0$ and
$\operatorname{Re}\xi\ge r/(2\,\mathrm{profileValue}(S,f,g))>0$.

[SelectedSectors](SelectedSectors.lean) uses that same $\xi$ in the
central pairing, and retains the original tagged action, Ward readings
and dense probes. It gives $v(t)^2=\xi$ and a positive threshold in
almost every sector. A common spectral threshold still requires a
finite zero of the diagonal measurement below. Neither the microscopic
lower-tail estimate nor the construction of the compatible physical
comparison and sector data is proved here.

## Selecting periods and testing a common threshold

There are two measures. The first is on couplings. The second is the
central measure of a sector decomposition at a selected coupling. The
selection and spectral conclusions apply in that order.

### Periods at one coupling

[PeriodChoice](PeriodChoice.lean) isolates the measure argument using
the estimates in [Vacuum energy, Lemma 6(a) and Proposition 2, equation
(23)](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md)
and a cofinal list of periods as in
[the schedule argument](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
Here $D$ denotes the quantity called $H_i^{[l]}$ in Lemma 6(a).
The estimates are hypotheses of the Lean result. The argument chooses
one error subsequence by the uniform integral bound. It then uses
a weighted sum of the exponential costs with weights
$1/((j+1)(j+2))$. For almost every coupling there is a further
subsequence $p$ and a finite $B>0$ with

$$
e_{p(n)}^{[j]}\longrightarrow 0\quad\text{for each fixed }j,
\qquad
D_{p(n)}^{[j]}\le
\frac{\log B+\log((j+1)(j+2))}{\theta}\quad\text{for all }n,j.
$$

This gives simultaneous convergence for countably many fixed shifts.
It makes no pointwise estimate of the supremum of the errors over shifts.

[PeriodJoint](PeriodJoint.lean) and [PeriodMark](PeriodMark.lean)
add a separate hypothesis for marked observables. At each period the
lower limit of the cutoff integrals of the following cost must have
a common finite bound.

$$
\exp(\alpha g_{i,k})+\max(0,d_{i,k}/\varepsilon_i),
\qquad \alpha>0,\quad \varepsilon_i>0,\quad \varepsilon_i\to0.
$$

The contrast and defect share a cutoff. Two separate lower limits
could select disjoint sets of cutoffs. [CommonScalar](CommonScalar.lean)
makes the resulting `rosterLower` available before the finite probe list
is chosen. A cofinal refinement of the outer periods is allowed.
[JointRatio](JointRatio.lean) uses convergence on the full inner tail
and the following additional inequality for the actual numerators
and one positive denominator $Z$.

$$
\delta(\kappa-d) e^{-g} Z \le \sum_j P_j.
$$

If the ordered limits of $P_j/Z$ are $\xi m_j$ with $m_j\ge0$, this
proves $\sum_j m_j>0$, $\operatorname{Im}\xi=0$ and
$\operatorname{Re}\xi\ge\delta\kappa B^{-1/\alpha}/(2\sum_j m_j)>0$.
The budget and numerator inequality remain separate physical obligations.

### The same scalar in the central decomposition

[SectorPrice](SectorPrice.lean) uses the original
[central test](../mass_gap_u1_native_same_sector_scalar_20261229/NativeSectorChiralSquare947.lean)
to obtain $v(t)^2=\xi$ almost everywhere. It applies the lower bound
to $|v(t)|^2$ and feeds that same $v(t)$ into the two circles.
[SectorReadings](SectorReadings.lean) lists the remaining measurements
explicitly. The ambient space for the central test may differ from the
space carrying the sectors.

[DiagonalThreshold](DiagonalThreshold.lean) needs only countably many
diagonal probability differences on a dense set $w_j$ in each sector.
Write $P_t$ for the actual cuts and $a_n=1/(n+1)$. The observable is

$$
L_n=\int\sum_{j\ge0}
\frac{\min\{1,\|(P_t(a_n)-P_t(0))w_j(t)\|^2\}}
{(j+1)(j+2)}\,d\nu(t).
$$

[BandDiagonal](BandDiagonal.lean) identifies each squared norm with
the difference of two probabilities for unit probes, or the corresponding
unnormalized weights for general probes. [DiagonalUniform](DiagonalUniform.lean)
proves that the measure of sectors failing the threshold $a_n$ tends to
zero. Thus $L_n\to0$. A common positive threshold almost everywhere is
equivalent to $L_n=0$ at some finite $n$. The proof does not infer that
zero from convergence. [RosterThreshold](RosterThreshold.lean) gives an
alternative test using matrix entries of the bounded energy operator.
Neither test constructs the original microscopic measures or a fixed
positive threshold for them.

## Building the sector from tagged measurements

[GeneratedThreshold](GeneratedThreshold.lean) starts with a joint spectrum,
its fields labelled by $\mathsf{Bool}\times W$, and their spacetime action.
It proves the threshold for these fields on their original carrier.
When the central lift used by the
[earlier construction](../mass_gap_u1_actual_same_selected_fiber_purity_20261229/ActualTaggedOriginalSectorFromSources.lean)
is available, `generated_source_eq` identifies the two sectors by reflexivity.

[IntrinsicGrade](IntrinsicGrade.lean) first proves that a bounded action
fixing the vacuum and carrying each compact letter to a letter of the same
parity commutes with grading on finite words. Hilbert density extends the
identity to the whole space. [GeneratedSector](GeneratedSector.lean) applies
this argument to translations and Lorentz motion. The original Stone
derivatives, the time invariant vacuum, uniqueness for joint translations,
density and compact covariance remain inputs.

For a sector already constructed, [RawKinematics](RawKinematics.lean)
proves a two-way correspondence under the tagged test and separation
hypotheses. The three coordinate checks are as follows.

1. The charge columns intertwine the field action. [ChargeStep](ChargeStep.lean)
   handles each sign in the graded product. [ChargeWords](ChargeWords.lean)
   proves the law first on words. [ChargeDensity](ChargeDensity.lean) uses
   the adjoint on the common domain for the extension to arbitrary smooth
   vectors. [ChargePullback](ChargePullback.lean) recovers the column law
   by separating the compact tests.
2. Each $w\in W$ has a finite orbit expansion in spin matrix entries and
   their conjugates. The list and the coefficient vectors can depend on
   $w$. [LabelEquivalences](LabelEquivalences.lean) proves the equivalence
   with the diagonal measurements on the tagged fields.
3. [RawActions](RawActions.lean) checks the current at a diagonal element,
   an upper shear and an element exchanging the first basis direction
   with the second. Only the first two require an eigenvalue check for
   the primitive. [AnchorRepresentatives](AnchorRepresentatives.lean)
   fixes its representative by both parities of the same compact tests.

[CoordinateThreshold](CoordinateThreshold.lean) uses these laws with the
two faithful label identifications, the original full stress blocks at
$\kappa=2$, the stress Ward law, both physical circles and a nonzero
mean. [SectorConditions](SectorConditions.lean) quantifies these
measurements after the carrier has been fixed. Constructing a microscopic
model with all these properties still requires separate evidence.

### Relation to the independent odd-shell proof

The [reference-shell construction](../overlap_adjoint_20261205/OddShell/OriginalInput.lean)
proves `OriginalReferenceInput.circles`. With the cap lift and slot detection it
provides both physical circles and the nonzero mean on its chart.
[SourceThreshold](SourceThreshold.lean) takes those two conclusions as inputs.
The [other terminal](../overlap_adjoint_20261205/OddShell/OriginalGap.lean)
starts directly from the measured reference.
These are two proofs of the same conditional step.

The corresponding shell estimates are
[RawSmallShell](RawSmallShell.lean) and
[PaddedRead](../overlap_adjoint_20261205/OddShell/PaddedRead.lean).
Both allow the cutoff threshold to depend on the windows.
[DottedThreshold](DottedThreshold.lean) proves uniqueness as well as existence
for determinant-one maps. The
[second construction](../overlap_adjoint_20261205/OddShell/DottedSL.lean)
uses the shear generators for existence.
Neither comparison changes the hypotheses on the microscopic model.

## The terminal on a single tagged chart

[SourceThreshold](SourceThreshold.lean) applies the original
[packet constructor](../mass_gap_h1_E3_E4_actual_original_terminal_packet_20261229/NativeOriginalE4ActualSourcePacket948.lean)
and its [terminal theorem](../mass_gap_h1_E3_E4_actual_original_terminal_packet_20261229/NativeOriginalE4SourcePacket948.lean).
The compact-test map $E$ may be any linear equivalence realizing both
parities. Separation makes it unique. [TaggedPacket](TaggedPacket.lean)
constructs it using the even representative of each class. The same $E$
sets the label $(\mathrm{false},E v_I)$ and the pulled-back dagger.
The normalized stress uses $\kappa=2$. The hypotheses include the
physical circles and $v\ne 0$.

The proof supplies the shell estimates before invoking the terminal.

1. [OddProfileSource](OddProfileSource.lean) uses the compact Ward law
   supplied by chart exhaustion, a cap lift and the two physical circles.
   [MeasuredOddDecay](MeasuredOddDecay.lean) applies the core curl
   criterion to both chiralities. This proves $o(E^{9/2})$ in full
   compressed operator norm independently of the packet terminal.
2. [FixedWindowRate](FixedWindowRate.lean) takes a fixed pair of
   windows $j,k$ and $c=2+j+k$. For a cut sequence $e_n\to0^+$ and
   the corresponding operator $A$, the scaled norm is
   $c^s\|A(c e_n)\|/(c e_n)^s$. It tends to zero for $s=9/2$.
   [RawSmallShell](RawSmallShell.lean) applies the original Schwartz
   window bound at order three for each fixed time derivative. The
   shell constant can be one. The starting index may depend on $j,k$.
   [RawOddShell](RawOddShell.lean) handles conjugation on the same
   spectrum. [CircleShells](CircleShells.lean) feeds the two estimates
   into the original all-shell terminal.
3. [TaggedThreshold](TaggedThreshold.lean) also exposes the direct
   point-decay path. The same real labels satisfy the E1 bounds, E2
   stress inputs, strict fifth-order decay and transfer split at $1/8$.
   A single $d>0$ gives $HP(d)=0$, the vacuum projection formula and
   $p_0^2-\|\mathbf p\|^2\ge d^2$ off the origin.

A separate consequence of the same tagged orbit data is
[tagged_dotted_frame](DottedThreshold.lean). For any determinant-one
dotted matrix, [ArcFrame](ArcFrame.lean) constructs one field
equivalence acting on the tensor powers, both charges, axial slots,
the quartic and invariant scalars. The continuation in
[FieldPass](FieldPass.lean) uses finite tensor coordinates and
algebraic linear functionals. It requires no complex-rapidity
operator on the physical Hilbert space.

The physical circles, original stress blocks, ordinary Ward
normalization, covariance and nonzero scalar still need a common
physical realization. The terminal supplies no lattice existence or
uniform bound over different central sectors.

## Testing the energy error with finite exterior sums

[GramGap](GramGap.lean) gives `gap_from_exterior_rows`. It uses the
same supported probe measurements and the same coefficient array as
[SupportedGap](SupportedGap.lean). The new input on the energy side
contains only scalar inequalities. [GramRead](GramRead.lean) proves
equivalence with the weighted test.

For a fixed ordered pair and spatial direction, choose the weight
$m$, a constant $K\ge 0$ and a rate $\delta>0$ before the large time
threshold. At each later $t$, let $f_j$ be the original buffered
observation minus the local field from that table as in
[FullDifference](FullDifference.lean). Write $B_m$ for the weighted
buffer. For every finitely supported family of complex coefficients
$w$ on exterior words and every $\varepsilon>0$, there must be
arbitrarily large smoothing indices $j$ with

$$
\left|\sum_{u,v}\overline{w_u}w_v f_j(u,v)\right|
\le K e^{-\delta t}\left\|\sum_u w_u B_m u\right\|^2
+\varepsilon.
$$

[ExteriorRow](ExteriorRow.lean) identifies the right side's squared
norm with the real part of the Gram sum. All cross terms matter.
[RecurringRows](RecurringRows.lean) uses convergence of the actual
readings to pass from the separate recurring indices to the limit.
There is no uniform choice of smoothing index across rows.

[DiagonalHeat](DiagonalHeat.lean) uses density and the positive heat
multiplier on each band. [NumericalPair](NumericalPair.lean) handles
complex polarization for arbitrary bounded operators. Returning from
the diagonal estimate to the operator norm costs at most a factor of
two in $K$. [DiagonalEnergy](DiagonalEnergy.lean) preserves the weight
and the decay rate. For a specified operator,
[KernelWords](KernelWords.lean) also gives a two-way identification
using the individual buffered matrix elements.

The scalar inequalities still require all finite superpositions with
the stated common bound. The argument does not provide a numerical
cutoff on word length or establish these estimates for a lattice model.

## The same field table on actual spectator supports

[SupportedGap](SupportedGap.lean) gives `gap_from_supported_products`.
It uses one list of output fields, one coefficient array and one linear
window on the same chart for both kinds of measurement.

* [LiteralBand](LiteralBand.lean) identifies the limit of the original
  two insertions with the chart reading on every positive energy band.
  [LiteralRestore](LiteralRestore.lean) tests a **single** operator
  against all bands, with the energy weights on both vectors.
  [LiteralEnergy](LiteralEnergy.lean) passes this estimate to both
  ordered rates. The operator can depend on separation. The weight,
  exponent and prefactor may depend on the spatial direction and pair.
* [CommonEntries](CommonEntries.lean) gives both the exterior estimates
  and the sampled products from identical polynomial values. The input
  can be stated on the finite lists in `collisionSamples` or on a
  containing field window. [OrderedMeasurements](OrderedMeasurements.lean)
  and [OrderedProjection](OrderedProjection.lean) keep the same scalar
  normalization and the same shell comparisons.
* [SpectatorGap](SpectatorGap.lean) uses the finite spectator words of
  the original chart. Moving a charge uses the parity of the full word
  and of the prefix at each slot. [SupportedPairs](SupportedPairs.lean)
  and [OpenSpectators](OpenSpectators.lean) prove that for each finite row
  one time threshold works for all angles. Each later pair has a
  neighborhood on which both insertions avoid every support in the row.
  The neighborhood may depend on time and angle. Thus the
  pair error need only be estimated away from the actual supports.
  The starting time may depend on the word.

The two upstream support lemmas `freeProbePair_valid` and
`freeProbe_valid_open` were also checked by a separate import of
`XuGap.NativeOriginalFreeSpectator947` with an axiom query for each.
Their two standard-axiom reports are outside the replay counts.
The report SHA-256 is
`d4615412dfbbb2e0fa96b6bf941d6a6f8f99a62392689fc5bcfcc210a3fe90ad`.
The probe identities, separated estimates, stress law, field
transformations and periodic measurements remain physical inputs.

## Finite rotation and probe selection

[CompactRotationGap](CompactRotationGap.lean) chooses a single rule
from the compact action before the observation arrays, scale-dependent
coefficients and spectral bounds. [FiniteRotationGap](FiniteRotationGap.lean)
also accepts any explicit rule satisfying the same identities.

* [FiniteAverage](FiniteAverage.lean) proves closedness of the convex
  hull of a compact family using the finite simplex description.
  [RotationRule](RotationRule.lean) applies the result to the action on
  the whole complex coefficient space. The weights are strictly positive
  and sum to one. The cardinality is bounded by one plus the real
  dimension of the complex endomorphism space.
* [MovingRows](MovingRows.lean) fixes at most the complex dimension
  many probes in each space. [ObservedWard](ObservedWard.lean) intersects
  finitely many eventual identities before applying them to a moving
  coefficient. Its norm need not stay bounded.
* [ShellBasis](ShellBasis.lean) requires the periodic shell tests only on
  a basis of the charge image. The same basis suffices to check that
  the map into the sector preserves charge images.
* [AggregateRows](AggregateRows.lean) and [AverageSector](AverageSector.lean)
  pass from individual rotations to one averaged comparison. The periodic
  functional itself need not be rotation invariant.

This still requires exactness for neutral closed fields, genuine Ward
identities and measured asymptotic comparisons, and the same physical
sector, ordered limits and short-distance estimates as before.

## One scalar from the periodic and sector measurements

[RosterGap](RosterGap.lean) connects the tagged sector to the ordered
limits of the compensated cutoff measurements. The conclusion includes
convergence of the scalar coefficient, its identification with the
square of the original vacuum reading, a positive real lower bound and
the conditional gap for the original joint spectrum.

* [OrderedFloor](OrderedFloor.lean) uses one positive denominator and the
  same compensation for all marks. The inner limit at fixed period
  precedes the outer one. The bound is on the sum. No single mark has
  to work at every period.
* [WardParts](WardParts.lean) takes each finite part of the moving
  correction before using exactness. [PeriodicParts](PeriodicParts.lean)
  turns agreement for every finite part into an ordinary scalar limit.
* [MeanPanels](MeanPanels.lean) tests the sum of the angular mean space
  and the image of the local coefficient space.
  [CommonLabel](CommonLabel.lean) transports the charge image through
  both parity components, preserving the descent phase.
  [TransferredRing](TransferredRing.lean) produces the local relation.
  A vanishing integrated average on its own would not give this relation.
* [ExteriorEstimates](ExteriorEstimates.lean) takes the angular estimates
  on the same list of ordered products.
  [JointSectors](JointSectors.lean) records the separate almost-everywhere
  scalar comparison. The direct result uses one specified sector.

The compensated inequalities, the two physical limits with common
marks, the local exactness and Ward data, and the expansion in the same
sector are hypotheses. This proof imports the five listed sources
from the angular and scalar developments. It does not reconstruct the
earlier cutoff argument that depends on the unavailable
`NativeGWActualPairTerminalPatch947` source in that snapshot.

## Countable tests of the original heat-buffered products

[GridGap](GridGap.lean) replaces the ordered-product estimate on all
spatial directions and all late times by estimates on a countable dense
subset of the spatial equator times $[t_0,\infty)$. It uses **one** order
$m$, cost $K$, exponent $\delta>0$ and starting time $t_0$ on that grid,
and continuity of the original coefficient functions on the half-line.
Separate bounds whose costs diverge along the grid do not suffice.

* [MovingPairs](MovingPairs.lean) and [PairPosition](PairPosition.lean)
  prove joint position continuity on a fixed positive energy band away
  from coincidence. The argument uses the iterated limit of the original
  ordered products. [FullPairs](FullPairs.lean) sums the four parity
  choices in the same chart.
* [BufferCriterion](BufferCriterion.lean) compares a bound on the
  heat-buffered exterior word readings with the bounds on every integer
  energy compression. [OrderedCorners](OrderedCorners.lean) provides the
  shared limit for the actual ordered residual. The radius appears once
  for the pairs that carry it.
* [CountableAngles](CountableAngles.lean) constructs the dense set.
  [DenseProducts](DenseProducts.lean) proves both directions for fixed
  constants. The continuity argument runs separately on each finite
  band and requires no continuity in the norm of the full operator.
* [SectorGrid](SectorGrid.lean) intersects only countably many full
  measure sets before passing to all directions. The costs may vary by
  sector. They stay fixed across grid points and energy cutoffs within
  each sector.

The ordered measurements are additional physical information. A family
of exceptional sets that varies arbitrarily with the direction does
not by itself supply a common sector or a uniform rate.

## One tagged sector for the measured stress and the ordered products

[TaggedGap](TaggedGap.lean) applies the [common tagged chart](../mass_gap_actual_common_fz_chart_measured_stress_sources_20261229/ActualTaggedCommonNormalizedChart.lean)
at $\kappa=2$ to the ordered-product criterion. Its conclusion concerns the
original spectral measure. [FaithfulGap](FaithfulGap.lean) gives the
corresponding implication for a calibrated quotient at any nonzero real
normalization.

* [TestSplit](TestSplit.lean) constructs the unique linear parity
  projections from separation by real tests and one even representative
  for each class. It proves that the projections sum to the identity.
  The representative need not be chosen linearly in advance.
* [TaggedCalibration](TaggedCalibration.lean) uses these projections in
  the common-class application. The measured stress blocks and the
  finite-radius translation Ward law are inputs.
  [CurrentCalibration](CurrentCalibration.lean) uses the parity recovered
  from the same labels and the equivalence in
  [CurrentProfile](CurrentProfile.lean) to obtain the weak word limit.
* [FaithfulSamples](FaithfulSamples.lean) identifies the entire point
  form of each original label, including its zero parity component.
  [LabelSums](LabelSums.lean) extends this identity to the finite sums
  defining the axial current and the primitive.
  [LabelTransforms](LabelTransforms.lean) and
  [LabelOrbits](LabelOrbits.lean) reduce the transformation tests to
  the original matrix elements. [MeasuredOrbit](MeasuredOrbit.lean)
  assembles the resulting data.
* [FaithfulAnchors](FaithfulAnchors.lean) uses two even labels in that
  quotient for the scalar and the mass-normalized unit. The nonvanishing
  condition can be supplied through a nonzero fixed chiral coefficient
  or through the moving fit and its accompanying nonvanishing test.

The implication still requires a physical sector, the tagged class and
charge readings, the common stress and its Ward law, physical spin
covariance, separated tests, annular and angular data, the chiral
input, and the moment and ordered-product estimates. In particular,
the projection construction uses an actual even representative.
Separation alone only gives uniqueness.

Dot and Gemini suggested checking the projection and the normalization
against the newly available A2 inputs. The proofs here use Lean and the
source versions listed in [Replay](REPLAY.md).

## From ordered products to the vacuum comparison

[ProductGap](ProductGap.lean) derives the vacuum comparison and
the radial tests from one list of actual ordered products. It
requires more physical information than estimates on the signed
sums alone. In particular the uncentered scalar pair is tested.
[SampledProducts](SampledProducts.lean) keeps the correlations
between the two field labels in each sampled pair.

[SignedProducts](SignedProducts.lean) restores both orders of
the fields with their graded signs. The radius multiplies the
gradient and curl contributions once each. The current has no
radius factor. The operators in [EnergySignal](EnergySignal.lean)
must reproduce the heat-buffered exterior word measurements and
obey an exponential bound.

[SphereGround](SphereGround.lean) uses the empty word on the
equator, rotates a general direction to it and takes the angular
mean. This identifies the mean for each finite part, with no
uniformity in the direction of approach. [ProductRows](ProductRows.lean)
constructs consistent rows for interpolation. Integrable
representatives can then be chosen without imposing integrability
on the original scalar coefficients.

The hypotheses still include the physical ordered-product bounds,
the chiral relation, nonvanishing, angular data and Ward laws.

## Chiral vacuum measurements and the scalar coefficient

[RootGap](RootGap.lean) separates a prescribed finite part from
a limit statement. The first theorem takes a nonzero scalar
coefficient in one prescribed chiral relation. The second takes
a moving coefficient and a finite set of tests. Both use a
comparison with the actual separated vacuum measurement.

[ChiralPairing](ChiralPairing.lean) uses the supercharge
anticommutator on each energy band to factor the vacuum pairing.
[ScalarProduct](ScalarProduct.lean) applies it to the ordered
product of two normalized chiral smears at positive separation.
No isolation of the vacuum in the energy spectrum is used.

[RingReconstruction](RingReconstruction.lean) shows that a
moving charge correction tested on a finite set is equivalent to
the chiral relation for **every** algebraic finite part. The
tests separate the span of the unit and the constant angular
components. A relation for just one prescription is sufficient
for the first theorem and need not give this stronger criterion.

[RootReading](RootReading.lean) identifies the limiting
coefficient with the square of the scalar vacuum value. The
comparison and the nonvanishing condition are independent
physical inputs at this stage.

## Exterior words at a fixed positive heat time

[ThermalGap](ThermalGap.lean) gives two ways to verify the
surface estimates on the actual exterior words. The distinction
is in what is available before testing.

* [ThermalRead](ThermalRead.lean) allows scalar bounds. The bounds
  must hold for finite complex linear combinations of words on
  both sides, with the same constants and polynomial weights.
* [WordEnergy](WordEnergy.lean) starts with one bounded residual
  operator at each sufficiently late time. Its norm must decay
  exponentially. Its buffered matrix elements can be identified
  on **individual** word pairs. The limit in the bump index is
  taken at fixed positive separation.

[ThermalPair](ThermalPair.lean) uses polynomial growth of the
whole ordered product and the heat factors to obtain operator
norm convergence. [ThermalWords](ThermalWords.lean) uses
cyclicity for density and then undoes the heat factors on each
finite energy band. [EnergyRows](EnergyRows.lean) connects the
result back to the common radial expansion.

A physical application still has to match the buffered readings
and establish the stated bounds. Qualitative convergence on a
dense family gives no uniform energy estimate by itself.

## Recovering one radial expansion from measurements

[SparseGap](SparseGap.lean) fixes the local shapes and takes the
measured scalar rows as input. The radial coefficient functions
are constructed during the proof. Both the fixed prescription
and the partial prescription are supported.

Write $r=e^{-t}$. [ReadingTiers](ReadingTiers.lean) orders four
permitted errors. From strongest to weakest they are exponential
decay, convergence to zero, exponential decay after multiplication
by $r$, and convergence to zero after multiplication by $r$.
[ReadingPlan](ReadingPlan.lean) first extends a basis of the most
precise rows, then adds only independent rows as each weaker
precision becomes available.

For $n$ shapes, [SparseTests](SparseTests.lean) compares each row
with representations of its weights by **at most $n$ rows** of
equal or greater precision. The corresponding scalar discrepancy
must obey the precision of the target. There may be infinitely many
targets. The selected basis is common to all of them.

[PhysicalRows](PhysicalRows.lean) proves the criterion equivalent
to having one locally integrable list of radial coefficients for
the covariance, measured moments and spacetime estimates together.
The charge relation and the nonzero mean remain separate inputs.

## Testing the products with spacetime smears

[SpacetimeGap](SpacetimeGap.lean) uses actual products of two
spacetime smears on the common smooth domain. At positive separation
[CoreObservation](CoreObservation.lean) applies the two fields in
order, with one common bump index and no projection between the
factors. [MovingReadings](MovingReadings.lean) assembles the three
combinations at the moving sites.

At each fixed separation [MatchedReadings](MatchedReadings.lean)
compares the limit of the smear readings with that of the energy
cuts. The proof removes the exterior cuts on the common domain and
controls the tails by an extra energy weight. The two indices tend
to infinity independently.

[SurfaceProbes](SurfaceProbes.lean) proves equivalence with the
earlier surface estimates. For **each** smooth pair there must be
a positive exponential rate. The starting bump index may depend
on the pair and the log radius. This reduces what must be checked
about the short-distance error, while leaving its decay as a
physical input.

## Testing the surface error on smooth vectors

[SmoothGap](SmoothGap.lean) lets the exponential rate depend on
the pair of smooth vectors. At each sufficiently large $t$, the
matrix element must obey the estimate for all sufficiently large
integer cuts. The cut threshold may depend on $t$ as well as the
vectors. This applies to all three surface expressions in
[SurfaceTests](SurfaceTests.lean).

[SmoothEquivalence](SmoothEquivalence.lean) proves equivalence
with the original uniform estimate for annular cuts. The forward
implication has two steps.

1. [RapidGraph](RapidGraph.lean) realizes the inverse weights as a
   closed space of sequences satisfying $D_m u_m=u_0$ for all
   $m$. Each zeroth coordinate is smooth. For fixed $t$ the
   residual on two such sequences has a continuous limit by
   [SmoothRemainder](SmoothRemainder.lean).
2. [BaireRates](BaireRates.lean) finds a patch with a common
   constant, rate and starting time. Taking a difference in each
   vector variable cancels the center. [GraphUniform](GraphUniform.lean)
   then gives a single damping order and exponential rate for
   **all** the cuts.

The quantifier over smooth pairs matters. Pointwise convergence
on a set of spectators alone does not supply these estimates.

## Scalar identity at a prescribed finite part

[PrescribedGap](PrescribedGap.lean) uses the measured angular
average of the original scalar pair. Write $s$ for the scalar,
$\ell$ for the normalized unit, and $v$ for the vacuum mean of
$s$. We still require $v\ne 0$.

* [ObservedScalar](ObservedScalar.lean) identifies the finite part
  of each measured average with the corresponding evaluation of
  the collision. In [PhysicalIdentity](PhysicalIdentity.lean)
  the residual after subtracting $v^2\ell$ must agree on **every**
  spectator with the charge of one common field.
* [MeanSensors](MeanSensors.lean) chooses at most $n+1$ spectators
  separating the span $W$ of the unit and the $n$ scalar outputs.
  [SiteObstruction](SiteObstruction.lean) tests the measured
  difference against the annihilator of the image of
  $W\cap\operatorname{range} Q$ on this panel. This intersection
  is taken in the original field space before evaluation.
* [PrescribedExtension](PrescribedExtension.lean) and
  [ScalarTests](ScalarTests.lean) treat a prescription $c_0$ fixed
  on a subspace $D$. For a tested combination $f$ and $d\in D$,
  every ordinary limit $f(t)-d(t)\to z$ must satisfy
  $c_0(d)+z=0$. This condition is necessary and sufficient for a
  common extension satisfying the scalar identity, given the
  measured moment bounds. For $D$ equal to the entire function
  space the finite part is fixed throughout.

The rank bound in `scalar_tests` gives at most $n+1$ such
comparisons chosen independently of the values of $c_0$. It
assumes access to the full space of convergent differences and
the physical charge range. It does not decide either from
finitely many samples of the radial variable.

## Collision channels

[CollisionChannelGap](CollisionChannelGap.lean) takes an arbitrary
finite Wilson table on the original field space and checks its
covariance only on the simultaneous orbits of the ordered pairs
used in the measurements. The scalar identity, original moment
estimates and surface remainders all refer to that same table.

* [PairDomain](PairDomain.lean) forms the span of the tensors of
  required pairs, allowing a simultaneous Lorentz action and
  simultaneous parity. The order of the two factors matters.
  This span can be smaller than the tensor square of the space
  spanned by the individual fields.
* [SquareAction](SquareAction.lean), [ParityRetract](ParityRetract.lean)
  and [SquareRetract](SquareRetract.lean) supply an equivariant
  projection. [PairPlane](PairPlane.lean) continues the intertwining
  identity on scalar matrix elements.
  [PairTurns](PairTurns.lean) expresses the remaining left
  rotation by a spatial phase and the plane action at $-t/2$.
* [CollisionRetract](CollisionRetract.lean) and
  [ProjectedSlots](ProjectedSlots.lean) project **after** restoring
  both input fields from their common finite window. This gives
  exact equality on the required pairs. [ProjectedRead](ProjectedRead.lean)
  and [ProjectedSurface](ProjectedSurface.lean) carry the original
  tests to the resulting table.
* [OrbitChannels](OrbitChannels.lean) selects at most $n$ actual
  scalar comparisons for $n$ radial functions. It uses the span
  of the defect rows, independently of the values of the radial
  functions. Each selected comparison controls the **summed**
  defect with its own exponential rate. The choice uses the
  full family of rows and need not be computable from a sample.

This proves the conditional reduction with these inputs. It leaves
their realization on a common physical sector open.

## Redundant angular tables

[SlotMeasurementGap](SlotMeasurementGap.lean) admits an arbitrary
finite table on the common tensor window. The inputs are the
original slot maps, radial functions, measured defects, identity,
ordered angular integrals and surface estimates. The theorem
requires neither a monomial presentation of those maps nor
independence of the radial functions.

* [IntegralReaders](IntegralReaders.lean) and
  [AngularColumns](AngularColumns.lean) give a linear choice of
  polynomial coordinates on the whole angular input, including its
  constant component. Polynomial presentations may have a kernel.
* [ScalarGerms](ScalarGerms.lean) and [TrimGerms](TrimGerms.lean)
  choose a sublist independent modulo eventual equality to zero.
  Each chosen function keeps its own values on bounded intervals.
  Recombination gives exact equality of the summed tables on
  a common tail. This includes the case of rank zero.
* [QualifySlots](QualifySlots.lean) first transfers the tail
  identities and then repairs covariance in the original slot span.
  The detecting comparisons are fixed before the sublist is chosen.
  The output has at most the original number of terms, with the
  same finite part and the same primitive in the local relation.
  Exact agreement on a tail applies to the recombination step.
  The final repair may change that sum by an exponentially small term.

## Exponentially small errors in covariance

[DefectGap](DefectGap.lean) covers the case of a covariance error
of the order of the remainder. Fix the coefficient span and the
linear comparisons from [RowRepair](RowRepair.lean). Each of the
selected scalar defects on the **summed** radial curve must be
$O(e^{-\delta t})$ at large $t$. The rate $\delta>0$, the
constant and the threshold may depend on the comparison.
The selected set depends only on the allowed span and the
comparison family.

[LinearRepair](LinearRepair.lean) takes one linear section of the
joint evaluation map on its range. Subtracting the lifted error
projects the curve onto the common kernel. Apply that same map to
every coefficient row. This keeps the radial functions, their
independence and their local integrability. At every time the
new rows obey the exact law. The change in the sum is a finite
combination of fixed vectors with exponentially decreasing
coefficients. No norm on the whole field space is needed.

[CollisionRepair](CollisionRepair.lean) preserves the scalar
identity for the given finite part. [MomentRepair](MomentRepair.lean)
preserves the ordered moments and both displacement conventions.
[CutRepair](CutRepair.lean) and [StableSurface](StableSurface.lean)
allow stronger damping and a smaller positive rate on each ray.
The new order and rate work simultaneously on all energy windows
of that ray. An error that merely goes to zero does not supply
the exponential bound used in this step.

## Finite tests for the angular rows

[FiniteAngularGap](FiniteAngularGap.lean) uses scalar angular integrals
on the actual sphere. For each of the two displacement flags,
[CollisionSamples](CollisionSamples.lean) selects ordered pairs from
the required list whose simple tensors span the others. A span of
field labels of dimension $r$ needs at most $r^2$ pairs per flag.
The selection precedes the choice of spectators and angular degree.
[AngleSamples](AngleSamples.lean) selects independent Cartesian
monomials on the sphere up to degree $d$ in the unscaled test and
$d+1$ in the displaced test. [SampleMeasurements](SampleMeasurements.lean)
proves equivalence to the full list of moments. The estimates are
still limits for **each** spectator, with the original radial factors.

The covariance tests are finite in a different sense.
[FiniteRows](FiniteRows.lean) proves that for $n$ independent radial
germs there exist at most $n$ scalar comparisons and at most $n$
times beyond any given start. Equality of the summed rows on their
product is equivalent to the full row law. The comparisons use
actual transformation parameters, input slots, directions and
spectator evaluations. They depend on the allowed coefficient
space, while the times can depend on the radial germs. These
existence results give no algorithm for locating a privileged grid.

[SampledRows](SampledRows.lean) also derives the moment hypotheses
from the earlier pole estimates with the exterior orbit assumptions.
The new entrance uses the moments directly. It retains the local
identity, the surface errors and the physical normalization.

## Constructing the spin frame from orbit readings

[OrbitFrame](OrbitFrame.lean) gives an equivalence for the existence
of a frame on some basis. The data are label parity, the charge law
on the Hilbert space, the three primary transformations and the
diagonal point measurements in [SpinTables](SpinTables.lean).
Each measured orbit must have a finite expansion in matrix entries
and their conjugates. Length and coefficients may depend on the
field and vector. Compact detection and label coverage are retained.
[BasisCriterion](BasisCriterion.lean) gives the equivalent criterion
using spin factorization and countable covers of shear orbits.

Here are the parts that produce a basis of the actual field space.

1. [PairSqueeze](PairSqueeze.lean) isolates an extreme coordinate by
   a scaled shear. [PairSimple](PairSimple.lean) shows that an
   invariant subspace meeting a nonzero paired tensor image contains
   that whole image.
2. [ColumnMerge](ColumnMerge.lean) uses polarization and the
   determinant-one identity to combine matrix powers. The resulting
   polynomial functions are spanned by paired tensor images.
3. [HullProjection](HullProjection.lean) splits the embedded field
   space on this span. [PairOrbit](PairOrbit.lean) transfers the
   spanning statement to the original space. [SelectedSpin](SelectedSpin.lean)
   selects independent complete copies after separating the two
   parities. No global finite dimension is used.

[OrbitFrameGap](OrbitFrameGap.lean) chooses a basis by this result.
The subsequent window and collision measurements must refer to that
choice. The argument gives neither a unique tensor basis nor a
transport rule for arbitrary measurements between different windows.

## One contracted insertion for each closed field

[PartnerGap](PartnerGap.lean) needs a finite-dimensional fit only for
the explicit combination in [PartnerSites](PartnerSites.lean). For
each closed central field, the two partner rows carry weight one and
the curl terms carry the radius. Their sum is evaluated before
approximation. The earlier fixed-shape hypothesis
[implies this condition](PartnerReduction.lean).

[PartnerIdentity](PartnerIdentity.lean) keeps the charge terms in
both integrations by parts. [PartnerTest](PartnerTest.lean) works
modulo eventual equality separately for each spectator. The flux at
a spectator agrees exactly, from some index onward, with the combined
insertion at its charge-shifted spectator. The fit then uses one
finite-dimensional subspace and one coefficient sequence for all
spectators.

[PhysicalRotationFlux](PhysicalRotationFlux.lean) identifies the
flux with iκ times the flux of the trace-restored stress tensor used
for the ordinary charge. [PhysicalAnnulus](PhysicalAnnulus.lean)
shows the equivalence of the two normalization tests for nonzero κ.
The limiting rotation law remains an input.

## Stress flux on a shrinking annulus

[AnnularGap](AnnularGap.lean) removes the abstract rotation Ward
hypothesis in the preceding result. Pick one positive sequence tending
to zero. The input [measurements](AnnularMeasurement.lean) integrate
the original separated two-field response at positions (r x, 0)
against a smooth test on the unit annulus, with the volume factor
r⁴. A spectator contributes once its separation radius exceeds 2r.
There is no common threshold for all spectators.

[AnnularInputs](AnnularInputs.lean) leaves two physical tests on each
field killed by the second dotted charge.

* For each fixed annular shape and first insertion, fit the readings
  by a sequence in one finite-dimensional space of point fields. The
  sequence is common to all spectators. Each spectator error tends to
  zero at its own rate.
* The Cartan flux must tend to a nonzero multiple of the corresponding
  diagonal generator, measured by those same spectators. The multiplier
  may depend on the closed field.

[AnnularPositions](AnnularPositions.lean) and
[AnnularSpin](AnnularSpin.lean) transfer the actual position law to
the spin derivatives. [AnnularTransport](AnnularTransport.lean)
transfers the charge to the spectator. The algebra in
[TwoScaleFlux](TwoScaleFlux.lean) adapts
[RotationHomotopy](../mass_gap_formal_20261227/XuGap/RotationHomotopy.lean)
to separate readouts. Terms tested with the inverse radius cancel
before approximation. The other integration uses a bounded radius
factor. Thus the fit only needs a vanishing error on each fixed shape.
The smooth cutoff and annulus argument adapt the earlier Euclidean
test construction to the real four-dimensional momentum coordinates.

[AnnularReduction](AnnularReduction.lean) derives the original
`TensorWard`. The flux normalization and the approximation in this
argument are still physical inputs.

## Measured frames and the ordinary charge

[MeasuredContinuumGap](MeasuredContinuumGap.lean) reaches the conclusion of
[the continuum theorem](../mass_gap_formal_20261227/XuGap/ContinuumGap.lean)
on the original joint spectrum. It gives a positive cut equal to the
vacuum projection, annihilation of the vacuum by the Hamiltonian and
both supercharges, and a positive lower bound on invariant mass away
from the origin.

* [MeasuredFrame](MeasuredFrame.lean) reads the label parity, the
  Hilbert-space charge law, the parity and pure-power transformations
  of each tensor copy, and three selected transformations of the
  primary fields. The linear action on the field space, its parity,
  the quartic tensor and the basis transformation law are then
  [unique for that chart and basis](FrameUniqueness.lean). This uses
  detection by compact tests and coverage of all point labels.
* [CurrentProfile](CurrentProfile.lean) equates the ordinary charge
  limit with approximation of each vacuum-word matrix element at
  arbitrarily large radii. Conservation of the stress with the restored
  metric trace follows from the multiplet relations in
  [CurrentNormalization](CurrentNormalization.lean). The physical
  normalization of the charge still has to be supplied.
* [ContinuumCurrentGap](ContinuumCurrentGap.lean) is the intermediate
  statement for a given frame. The spectator readings are the original
  separated evaluations. Their [identification](DetectedSpectators.lean)
  preserves the specified tests.

These statements still require a tensor basis, the rotation Ward
identity, the exterior test data and the collision and surface
estimates. They leave the physical construction of those inputs open.

## Replaying against the continuum theorem

The [continuum result](../mass_gap_formal_20261227/XuGap/ContinuumGap.lean)
entered the parent library in [#1358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1358).
This replay loads the expanded `XuGap` module under its original name.
It includes all 429 additional modules and preserves their public
declarations. The earlier 296 modules of this supplement compile
unchanged. See [REPLAY](REPLAY.md) for the pinned input graph.

## Countably covered shear orbits

[CountableOrbitGap](CountableOrbitGap.lean) uses two conditions on the
action reconstructed by the chart. Equal spin matrices act identically,
and the upper shear orbit of each field lies in a countable union of
finite-dimensional subspaces. The spaces need not be invariant and can
depend on the field. [CountableShears](CountableShears.lean) proves the
equivalence with the original diagonal orbit condition.

There are two uses of the Baire category theorem. First,
[ActionBound](ActionBound.lean) covers the physical group by closed sets
on which the energy seminorms have common bounds. On the interior of
one such set, [graph interpolation](GraphInterpolation.lean) turns
Hilbert continuity into continuity for each measured field. Translation
of this neighborhood gives [continuity everywhere](ActionGraph.lean).
[ShearQuotient](ShearQuotient.lean) then descends the measurement to
the complex parameter without assuming a continuous choice of lifts.

Second, the image of a finite-dimensional space in the product of
scalar measurements is closed. [CountableTranslate](CountableTranslate.lean)
finds an open set of parameters whose images lie in one such space.
A basis of the local span stays there under all sufficiently small
translations. Subdivision gives the whole shear orbit, and
[OrbitPivot](OrbitPivot.lean) gives a finite span for the full action.

## Finite spans and continuity of the action

[FiniteOrbitGap](FiniteOrbitGap.lean) replaces the polynomial test by
three conditions on the measured action. The action factors through
the spin matrices, each field lies in a finite-dimensional
invariant subspace, and every algebraic linear functional is continuous
along its upper shear orbit. The subspaces can depend on the field.
[FiniteRestriction](FiniteRestriction.lean) passes to continuous
operators on each such subspace. [FiniteShears](FiniteShears.lean)
proves the equivalence.

For a real one-parameter subgroup, an average on a short interval
is invertible. Translating the interval gives a derivative from its
two endpoints. Conjugation by a diagonal matrix doubles the parameter.
The derivative is therefore conjugate to twice itself. In finite
dimension its nonzero powers cannot give infinitely many distinct
eigenvalues for conjugation. The exponential series truncates.
Combining the real and imaginary shear lines yields the polynomial in
$z,\bar z$ used by [ShearGap](ShearGap.lean).

## Polynomial action on one shear

[ShearGap](ShearGap.lean) only tests the orbit expansion on the
upper unipotent subgroup. For each field the action at a lift of
$U(z)$ must be a finite sum of fixed fields with coefficients
$z^a\bar z^b$. The same coefficients must work for every lift of
that matrix. In particular, $z=0$ tests the kernel of the spin map.

[ShearEquivalence](ShearEquivalence.lean) proves equivalence with
the diagonal condition in [ThreeTransformGap](ThreeTransformGap.lean).
For the forward implication the lower shear comes from conjugation.
[SpinPivot](SpinPivot.lean) factors a matrix on a chart where a
first-column entry is nonzero. Clearing the chart denominators
gives polynomial identities that hold even at the missing points.
For first column $(a,c)$, the three squared moduli of $a,c,a+c$
suffice. [PivotCover](PivotCover.lean) recovers the mixed products
using their quadratic equation and applies the determinant identity.
[SpinGluing](SpinGluing.lean) then gives a global polynomial in matrix
entries and their conjugates. Conversely one can restrict that
polynomial to $U(z)$ term by term.

## Measurements at three group elements

[ThreeTransformGap](ThreeTransformGap.lean) uses three lifts and
fourteen field equalities. At all three lifts check the four axial
entries. At the first two also check the reference field $B_*$.
Each equality is an identity of matrix elements for all test vectors
in the core. The three [matrix conditions](AxialGeneration.lean) are

1. $\operatorname{diag}(t,t^{-1})$ with $t=\exp(1+\pi i\sqrt{2})$.
2. The upper shear with parameter one.
3. Any determinant-one matrix sending the first basis vector to the second.

[SpinFrequency](SpinFrequency.lean) separates the weights $t^a\bar t^b$
for all integer pairs. Under the polynomial orbit hypothesis,
[finite interpolation](WeightInterpolation.lean) recovers the entire
diagonal law from that one element, with no bound shared by different
fields. [Conjugating the shear](UpperSpin.lean) gives the upper
triangular subgroup. The third lift supplies the other matrix chart.
[ThreeTransforms](ThreeTransforms.lean) proves equivalence with the
full axial law and the character on the reference line.

## Scalar invariance from the axial measurements

[AxialScalarGap](AxialScalarGap.lean) derives the scalar law on the
same chart. [ScalarColumn](ScalarColumn.lean) uses the polar relation
and determinant one to transport the first descendant.
Chirality and the mixed bracket then set every derivative of
$A(g)s-s$ to zero. Grading and the fixed vacuum make this difference
even and centered.

[StationaryPoint](StationaryPoint.lean) proves that an even,
centered field with zero derivatives vanishes on every energy
band. The argument uses the absence of a constant in the translated
centered field, which follows from locality and cyclicity.
[StationaryZero](StationaryZero.lean) passes through the actual
compact tests to the original field space. This proves
[scalar invariance](ScalarMotion.lean) without assuming a
separate scalar transformation rule.

## Recovering the quartic from one line

[CharacterGap](CharacterGap.lean) takes the field $B_*$ and its
character on the stabilizer of the first spinor line. If $g e_0=t e_0$,
the required factor on the field is $\overline{t}^4$.
[LineCharacter](LineCharacter.lean) proves both directions between
this test and existence of a covariant quartic with the prescribed
value, under the point-label and diagonal hypotheses.
[LineTensor](LineTensor.lean) proves uniqueness.

The two [charts](SpinCharts.lean) use first columns $(1,z)$ and
$(z,1)$. On their overlap, the field values satisfy
$h(z)=\overline z^4 k(1/z)$.
[Coefficient uniqueness](ChartUnique.lean) and the
[degree bound](ChartDegree.lean) eliminate all positive holomorphic
degrees and conjugate degrees above four.
[ChartPole](ChartPole.lean) identifies the fourth coefficient with
$k(0)$. [HighestTensor](HighestTensor.lean) thus recovers the value
on the missing line as well, including the zero-field case.

## Diagonal matrix elements suffice

[DiagonalGap](DiagonalGap.lean) needs a polynomial for each diagonal
matrix element of each field. Its degree and the list of spin entries
may depend on the vector as well as the field. The number of point
fields can be infinite.

For fixed $v$, [SpinTables](SpinTables.lean) gives countably many
possible finite lists, each spanning a closed subspace of the
function space on the group. The [smooth graph](SmoothGraph.lean)
records each weighted sequence of energy bands. It is a closed
subspace of a complete metrizable space, maps onto the physical
domain and makes the point forms [continuous](GraphContinuity.lean).

By [Baire category](QuadraticCover.lean), one of the lists works
on an open set. Subtracting twice the value at the center from the
sum of the values at two opposite displacements recovers a nonzero
multiple of the diagonal form on any given vector.
[Polarization](DiagonalSpan.lean) then handles every off-diagonal
pair, including for a non-Hermitian field.
[UniformOrbit](UniformOrbit.lean) obtains one finite list per field
and proves the converse restriction.

## Constructing the spin multiplet on the measured field space

[PointLabelGap](PointLabelGap.lean) is a specialization with explicit
coverage and separation conditions. It uses the following properties.

* The compact test slots have their indicated grading.
  For each parity, vanishing on all compact tests forces vanishing
  of that slot on all the original real tests
  ([slotDetection](ChartOrigin.lean)).
* Every field label at the origin is represented by the sum of
  the two point slots of some field in $V$
  ([pointLabels](PointLabels.lean)).
  The Lorentz transformations of the point fields have finite
  polynomial expansions in the spin matrix entries and their
  conjugates, tested by scalar matrix elements.
* The central element acts by the physical grading. The current,
  reference tensor, scalar and physical supercharges obey the
  stated transformation laws.

[Detection](PointDetect.lean) gives uniqueness, and the finite
mixing already in the sector supplies existence of the transformed
field. [PointAction](PointAction.lean) turns this into an action.
The same coverage yields compact generator coverage, including the
support condition. [PointBrackets](PointBrackets.lean),
[SpinEntries](SpinEntries.lean) and [PointCharges](PointCharges.lean)
transport both charges from the Hilbert space through the compact
smears. [PointCenter](PointCenter.lean) recovers parity.
[ScalarOrbit](ScalarOrbit.lean) lifts polynomial coefficients using
a left inverse of the injective point evaluation.
[ObservedSpin](ObservedSpin.lean) assembles the multiplet.

These hypotheses need separate justification for a given sector.
The earlier versions remain available without this specialization.

## Adjoint identities on the measured currents

[CurrentMeasurementGap](CurrentMeasurementGap.lean) needs no dagger
operation on the whole space of unsmeared fields. It retains
`C.realTests`, the condition that the imaginary part of a real compact
test acts by zero. The two versions accept Ward locality or its
derivation from compact generator coverage.

The [mixed identity](MixedPair.lean) supplies the two relations for
`StressPair` directly. For the reality of a stress reading, work on
the original common domain, separately for each real smear.
[CurrentDomain](CurrentDomain.lean) transports adjoint pairings through
the derivatives and graded descendants. The reversal sign in the
mixed current cancels the conjugation of the imaginary stress
coefficient. [StressDomain](StressDomain.lean) and
[TensorDomain](TensorDomain.lean) compare the two matrix elements
through the metric trace correction and both Cartesian changes of
basis.

[PairReading](PairReading.lean) restricts the pair to the countable
family and verifies reality on compact tests.
[PairedRoot](PairedRoot.lean) and [PairedFifth](PairedFifth.lean)
use these two identities in the gradient argument.
[CurrentCircles](CurrentCircles.lean) uses the zero auxiliary map
only in closing the countable family. It makes no assertion that
the zero map implements adjoints.

## The rotation chart from spin kinematics

[SpinMeasurementGap](SpinMeasurementGap.lean) supplies the cap lift
internally. The [measurable difference argument](MeasuredDifferences.lean)
covers the range of the observation by countably many open sets.
One preimage has positive Haar measure. On its difference set a
continuous pairing stays close to its value at the identity.

[Apply this to the spin columns](SpinContinuity.lean) and the inverse
action on a fixed spinor. This gives continuity of each orbit.
[PhysicalCap](PhysicalCap.lean) recovers the four real momentum
coordinates from the dual spin symbol, then uses the existing rotation
chart for the same action. The measurable spin action, its dual
identity and the topological group hypotheses remain in force.

## One fixed charge profile on vacuum words

[WeakChargeGap](WeakChargeGap.lean) uses one fixed time bump and one
family of spatial cutoffs. For a compact generator \(A\), direction \(j\)
and two finite vacuum words, [weakNormalization](WeakNormalization.lean)
asks for arbitrarily large radii at which the matrix element of
\(i[T^{j0}(\chi_R h),A]\) is arbitrarily close to the corresponding
matrix element of \(i[P^j,A]\). The radius may depend on the pair and
tolerance. An ordinary weak limit suffices.

[Localizing the generator](LocalStressTest.lean) and
[changing the window](OrdinaryWindow.lean) give
[eventual constancy](OrdinaryStable.lean) by compact conservation and
locality, before identifying the constant. The
[common-domain pairing for momentum](GeneratorPair.lean) comes from the
mixed supercharge relation. [Vacuum words](WordMatrix.lean) detect
equality by cyclicity and the two domain adjoints, also for
[the commutators](ProbePair.lean). This identifies the constant and
gives [equivalence to the full normalization](FixedNormalization.lean)
under `testParity C`. The value of that constant still needs physical
input.

## Building the stress system from its normalization

[OrdinaryGap](OrdinaryGap.lean) replaces the supplied stress system in
[the two FZ criteria](FZTensors.lean) by `ordinaryStress C κ`. For each
compact generator, all sufficiently large radii must give
\([T^{j0}(\varphi h)-P^j,A]=0\). Here \(h\) has unit integral and vanishes
outside \([-r,r]\), and the spatial function is one through \(2r\) and zero
from \(3r\) on. The threshold can depend on the generator.

[PhysicalStress](PhysicalStress.lean) fills in the other fields of the
structure. [Comparing the projections](NativeProjection.lean) uses skew
symmetry to reconcile the two trace conventions. The real test tensor
carries the weight \(-s_i s_j s_k\), with \(s_i\) the metric sign. It
[remains fixed by projection](SignedTests.lean), so the [transpose
calculation](ProjectionRead.lean) removes the projection after pairing.
[The axial three-form](AxialThree.lean) includes the two raised indices
and both signs from the volume contraction. With the [volume
identity](DualVolume.lean), [integration by parts](RawIdentity.lean)
and [the sum over the tests](TestedIdentity.lean), this gives the
complete hook identity with coefficient `D1.coeff true κ`. The argument
does not fix the overall translation charge.

This step brings 61 more existing sources into the replay, including
the declaration-free `XuGap` import file. The file has an empty name list.
All public declarations in this supplement are checked again through
the single entry module.

## Conservation on the original smooth domain

[The current calculation](CurrentBalance.lean) uses the ordered and conjugate FZ constraints, the mixed anticommutator and commuting derivatives. The divergence of the symmetric block is the gradient of its spin trace. [Restoring the metric term](CurrentConserved.lean) cancels that gradient. [Changing to real indices](CurrentCartesian.lean) gives the signed divergence. This part adapts the common-domain FZ calculation in #1185 to the native Pauli conventions. The proof imports the fixed native modules directly and has no dependency on the other PR.

For a real compact test, define its reading by [adding the two parity samples](ChartDensity.lean). On every finite band [the translation derivative](FieldAxis.lean) follows from the original motion. [Integration by parts](FieldParts.lean) moves it to the compact test. [Equality on the common domain](CornerDetection.lean) follows by removing the output cutoff first, then using the domain adjoint to remove the input cutoff. There is no assertion of a bounded extension of the unsmeared field.

The [measured stress](TestedConservation.lean) raises both real indices. Its divergence on compact tests vanishes. [Locality](ChartLocality.lean) follows for each even component even when its label was assigned the other parity, since the corresponding test operator must then vanish. [The residual integral](MeasuredStress.lean) reduces to a single ordinary charge profile. The value of that ordinary charge still requires a normalization law.

## Constructing the measured FZ tensor

[The FZ version](FZTensors.lean) constructs the stress tensor, its hook labels, the matching equality and the real readings in the original multiplet. The two entry points keep the choice between Ward locality and generation by compact chart samples. They use the same physical scalar and [the same collision data](PhysicalTensors.lean).

For $x=(a,b)$ and $y=(c,d)$ let $P(x,y)=Q_c\bar Q_d J_{ab}-\partial_{cd}J_{ab}$. Write
$$
S(x,y)=\frac{P(x,y)+P(y,x)}{2i\kappa},\qquad
\chi=-[S(00,11)-S(01,10)-S(10,01)+S(11,00)] .
$$
[The physical stress](CurrentStress.lean) is $S+g\chi$. The mixed block alone would omit its metric correction. [Conjugation](CurrentReality.lean) gives a minus sign on $P$, which cancels the sign on the imaginary coefficient. [Evenness](EvenStress.lean) identifies the appropriate parity sample. [The resulting hook component](StressLabels.lean) is independent of the allowed choice of imaginary phase.

A symmetric field reading need not have a literally fixed conjugate index. [Compact real tests](RealRead.lean) detect symmetry at the origin. [The new involution](RealIndices.lean) fixes just these real readings, retains the other partners and preserves all words and cyclicity. [The change of indices](MeasuredSplit.lean) takes place after obtaining the transfer split, so no collision or locality hypothesis is silently moved to a new labelling. The physical stress-system laws for the resulting stress label are still inputs to these two statements.

## From the collision tensors to Ward locality

The [collision-tensor theorem](WardTensors.lean) takes the inputs of `SpinMultiplet.gap_of_collision_tensors` except for `OperatorLocality`. Its route through [the laboratory rays](WardLaboratory.lean) and [the original physical circles](WardCircles.lean) keeps the two basis measurements on each ray and uses the same original Hilbert space throughout.

A [second theorem](GeneratedTensors.lean) derives `WardLocality` under a generation condition. For each compactly supported test $f$ and each physical label, [coverage](TestCoverage.lean) asks that the smeared operator belong to the complex span of chart samples with support inside $\operatorname{tsupp} f$. The coefficients and the contributing tests can depend on the smeared operator. Surjectivity of $(p,v)\mapsto C.\mathrm{label}(p,v)$ suffices. Coverage is an extra condition for this route.

Here is why the support restriction matters. [Tensor statistics](ChartParity.lean) identify the effect of the central spin rotation on each compact sample. Apply the projection
$$
X\longmapsto \tfrac12\bigl(X+(-1)^p\Gamma X\Gamma\bigr)
$$
to the finite expression before taking the supercharge bracket. It keeps the required parity without enlarging the region. [The chiral calculation](ChartBracket.lean) uses the two original descent laws and their phase to express the real charge action by samples of the opposite parity. [Ward locality](ChartWard.lean) follows by finite linearity. No choice of a dual label for these samples enters this argument.

Both statements remain conditional on the physical stress system and its matching, the scalar data with nonzero vacuum root, the shared collision data and the radial Wilson estimates for each direction.

## The odd estimate from Ward locality

[The estimate for the original physical circles](WardCircles.lean) needs only `WardLocality` for the local approximation step. [The operator estimate](RatioOdd.lean) derives `fineOdd`. In particular the proof no longer takes `OperatorLocality`, a uniform bound on the two enlarged input columns, or a sharp annular estimate as an additional assumption.

Fix a support radius $R>0$, the localization radius, the growth degree and its coefficient. Choose the time bump and the leading constant now. For any scale $e$ and $0<s\leq1$, take $1+n\geq1/s$. The [cone estimate](RatioCrop.lean) sends the original energy band $Ee$ into $(1+n)e$ under the adapted boost at $\tau=sE$. The [longitudinal bound](RatioTime.lean) controls the time frequency of the pushed test independently of $s$ and $e$. This justifies the same inverse time average for every choice.

The [box estimate](RatioPrice.lean) combines a spatial volume proportional to $e^{-3}$ with a Fourier volume proportional to $(\tau e)^3/\tau$. The square root costs one power of $\tau$. The [return to the original shell](RatioShell.lean) contributes $\tau^{5/2}$, giving a bound $B(sE)^{7/2}$. The threshold for $E$ may depend on the chosen enlargement and the field. The leading constant $B$ is fixed before either is chosen.

The resulting gap theorem still assumes physical circles, the field and stress identities, a nonzero root and the stated kinematic, label and ordinary-charge hypotheses.

## A uniform constant for the two input columns

[The crop estimate](JointBox.lean#L27) applies to any odd slice that admits simultaneous local polynomial approximations and satisfies a polynomial energy bound. The two smoothed columns act on inputs up to $(1+n)e$. Their outputs need no cutoff. For every fixed nonnegative integer $n$, the estimate holds for all sufficiently narrow transverse rectangles. It has the **same leading constant for every $n$**. The width threshold may depend on $n$ and the slice.

The [shell table](InputTable.lean) and [simultaneous approximation](JointClosure.lean) keep the original operator and its adjoint together. A local polynomial approximates both columns to error at most one in input operator norm. Its action on the vacuum can therefore be controlled by [the lowest energy band](JointVacuum.lean) independently of the larger input band. The polynomial may depend on that band. The [locality estimate](JointEstimate.lean#L38) absorbs its remaining error by shrinking the transverse width only after the polynomial has been fixed. This step uses the compact generator Ward identity.

For localization radius $r/e$ and time bump $b$, the squared norm is bounded by the constant `inputCost` times the squared input norm, the volume of the spatial ball of radius $6(r+b_{\rm out})/e$ and $\int |g|^2$. The result allows the input band to be chosen after a transfer ratio has been fixed. The transfer test in [the next reduction](RefinedSlices.lean#L21) still requires the boost geometry and removal of the time average.

## Reduction to an odd field on one energy scale

[The reduction](RefinedGap.lean#L49) starts with the original physical circles and the other hypotheses in the fixed-radius theorem. It replaces both profile estimates by [one odd estimate](RefinedSlices.lean#L21). On a coherent odd slice of boost weight $5/2$ the requested bound is
$$
\|\operatorname{shellRead}(d,sE,D_E)\|\le B(sE)^{7/2}.
$$
The test $d$, its support bound, the localization radius and the polynomial growth constants determine $B$. For each admissible pair of slices, each energy scale and each fixed $0<s\le1$, the bound need only hold for sufficiently small $E$. The threshold can depend on all of these choices.

The [bracket estimate](RefinedBracket.lean) combines two odd bounds after division on a transfer patch. [The even estimate](RefinedSlices.lean#L51) costs $4B E^3s^{5/2}$ and works on all the physical scales with the same constant. [The endpoint](RefinedPrimitive.lean) uses the unit scale. On a [radial line](RefinedRadial.lean#L37) the energy argument becomes $e^t E$. The fourth power from the field rescaling then leaves the integrable factor $e^{-t}$. The limit is taken at fixed $t$ and $s$ before applying the excess argument below. This reduction still requires the odd estimate.

## A fixed-radius criterion on the matched fields

The [physical profile theorem](PhysicalProfiles.lean#L35) uses the same chart, hooks, stress labels and vacuum root as the gradient theorem below. For each unit spatial direction the [circle condition](ProfileCircle.lean#L28) supplies one linear primitive, the centered scalar, the physical line frames and the matching identity. On each compact test away from the characteristic hyperplane it adds two bounds on the even fields.

* The local term $B$ has a tested norm bounded by $K E^3s^{5/2}$ for each fixed $0<s\le1$ at sufficiently small energy.
* For the actual separated term $M$, the [radial bound](FixedIntegral.lean#L18) is
  $$
  \|M(E,s,t)\|\le K E^3s^{5/2}\exp(-t)
  $$
  at each fixed $0<s\le1$ and $t>0$, for sufficiently small energy. The constant is common to all such pairs. The threshold can depend on both parameters.

The [integral proof](FixedIntegral.lean#L22) takes the positive part of the excess over the target after dividing by $E^3$. At fixed $s$, the coarse estimate already in the line frame gives an integrable majorant independent of $E$. The integrated excess tends to zero, so it eventually costs at most $s^{5/2}$. The [matching argument](FixedMatch.lean#L29) gains the missing $E^{1/2}$ from the charge and [bounds the far endpoint](FixedEndpoint.lean#L22). The [reflection argument](ReverseSharp.lean#L63) gives the second orientation from the same data.

These steps isolate the two sharper estimates on physical fields. The physical profile theorem still assumes both bounds.

## From gradients to both curls

The [fixed-gradient theorem](GradientGap.lean#L46) derives the sharp annular bounds for the two current curls from estimates on the gradient remainders. For a unit spatial direction $w$, take one linear primitive $K$ on the whole orthogonal spin circle. For each admissible spinor and transfer test, the difference $D(E,s)$ between the rooted shell and the directional gradient must satisfy

$$
\exists B\ge0,\quad\forall s\in(0,1],\quad
\exists E_0(s)>0,\quad
0<E<E_0(s)\ \Longrightarrow\
\|D(E,s)\|\le B E^{7/2}s^{5/2}.
$$

The [definition](FixedSpin.lean#L32) fixes $K$ before choosing the spinor or test. The cost $B$ may depend on both. The threshold may also depend on $s$. This order of choices allows a later application to limits at a fixed relative transfer.

The [submodule of remainders](FixedRadius.lean#L17) is closed under smoothing by a fixed multiplier. In its quotient the [inverse of the root factor](FixedSmooth.lean#L28) gives an exact gradient on each circle. [Eliminating that gradient](FixedSpin.lean#L54) leaves a remainder of the displayed size. The curl multiplies it by $isE$, adding one to each exponent. [The two hook identities](FixedProfile.lean#L32) give the required profiles on the original ring and its reflection. The proof first bounds the actual normalized norms and only then takes the limsup.

This route retains both original rooted gradient hypotheses, the fixed-radius bounds for the two gradient remainders, and the physical and stress inputs listed below.

## The two current curls

For each chirality and each fixed spinor $z$, let $X$ be the current curl in the original multiplet chart. Write $R_G(E,t)$ for its transfer measurement with the single ring $G$ defined below, at energy $E$ and relative radius $0<t\le 1$. The [curl criterion](CurlCore.lean#L31) proves

$$
\|X(E)\|=o(E^{9/2})
\quad\Longleftrightarrow\quad
\exists K\ge0,\ \forall t\in(0,1],\
\limsup_{E\downarrow0}\frac{\|R_G(E,t)\|}{E^{9/2}}\le Kt^{7/2}.
$$

The chart has axial covariance. The sector satisfies Ward locality. The two rooted gradient identities use a nonzero root and its reflected partner. Under these assumptions the proof supplies the coarse bound with $t^{3/2}$, the vanishing central piece and vacuum decay. The constant in the display may depend on $z$ and the chirality.

1. [The shell calculation](OddComponent.lean) uses the rooted identities on the original and reflected circles. [The vacuum estimate](ShellVacuum.lean) first controls just the timelike projection. The chart's local spectrum puts the curl vacuum column inside that projection. [Transfer reversal](ForwardProfile.lean) permits the use of this forward column.
2. [The criterion on a countable space](CurlCriterion.lean) uses the local spectrum and the vanishing low-frequency tail. Passing through a small word core preserves both physical columns and labels. This removes the countability condition on the original space.
3. An extra factor $\sqrt E$ from a supercharge gives [order-five decay of each Cartesian component](FifthCurl.lean#L60). The maximum is over a finite set. [The gap theorem](CurlGap.lean#L54) combines this decay with the existing outer tail and stress argument. It concludes $HP(e)=0$, a one-dimensional vacuum band, and $p=0$ or $p_0^2-\|\mathbf p\|^2\ge e^2$ on the joint support, for a common $e>0$.

The final implication uses the displayed sharp bound on both curls, the chart and gradient hypotheses, the dagger and stress identities, field matching, self-conjugate labels and the ordinary stress system. This step does not construct an instance of those physical data.

## A single annular profile in the original energy units

For $\frac32\le d\le6$, [`profile_iff`](ProfileLimit.lean#L38) proves a necessary and sufficient condition for $\|A(E)\|=o(E^d)$. Here $A(E)$ denotes one original point field compressed at energy $E$. The assumptions are Ward locality, $\|A(E)^*\Omega\|=o(E^d)$, and the two coarse bounds below. These hypotheses matter for the forward implication from a sharp annular bound to decay of the full operator.

Write $R(g,b,s)$ for [the transfer measurement](TransferUnits.lean#L16) of the original orbit of $A(b)$ with symbol $g(k/s)$. Let $L$ be the smooth low-frequency cutoff and $G(k)=L(k)-L(4k)$ as [below](#deriving-the-two-bounds-from-annular-tests). The [coarse assumptions](CoarseShift.lean#L16) for $0<b\le 1/8$ and $0<t\le1$ are
$$
 \lim_{k\to\infty}R(L,b,4^{-k}b)=0,\qquad
 \|R(G,b,tb)\|\le C b^d t^{3/2}.
$$
The first limit is in operator norm at fixed $b$. A common $C$ bounds all $b,t$. The [sharp condition](RelativeRings.lean#L19) is that one $D\ge0$ works for all $0<t\le1$ in
$$
 \limsup_{E\downarrow0}\frac{\|R(G,E,tE)\|}{E^d}\le D t^{d-1}.
$$
The limit superior is taken separately at each $t$. The proof [bounds its argument](RelativeRings.lean#L23) first. This is important for the real-valued limsup in Lean.

To recover all required outer energies, set $E=e_i n$ and $t=s/n$. [Rescaling](RelativeScale.lean#L32) gives the bound $K n s^{d-1}$ after division by $e_i^d$ for every fixed $s>0$ and positive integer $n$, eventually in $i$. Values $s/n>1$ follow from the coarse envelope. [Convolution at the same radius](SameRadius.lean#L34) bounds the divided multiplier by a constant times this same reading. At small scales $(r^2)^{d-1}\le r$ for $0<r\le1$. At large scales $s^{d-1}\le s^5$ for $s\ge1$. These are the two endpoints of the stated range of $d$. This [supplies both sharp bounds](OneProfile.lean#L29) for the argument below.

Conversely, the full little-o estimate gives the sharp condition with $D=0$ by the fixed kernel norm bound. The [finite-family result](ProfileLimit.lean#L46) uses the same $d$ and permits the constants to vary by component. Establishing the estimates for the physical theory remains open.

## A variable normalization exponent

For any fixed real $d\ge 0$, [`rate_tensor`](RateTensor.lean#L56) gives the simultaneous estimate
$$
    \max_j \|A_j(E)\|\le\delta E^d
$$
for all sufficiently small $E>0$ and each $\delta>0$. It suffices to assume `WardLocality` and the following two conditions for each label.

* [`RateVacuum`](RateAverage.lean#L19) requires $\|A_j(E)^*\Omega\|/E^d\to0$ as $E\downarrow0$.
* [`RateRings`](RateTensor.lean#L20) uses the three tests and the two groups of annular estimates [below](#deriving-the-two-bounds-from-annular-tests). Use $e_i^{-d}A_j(e_i n)$ in the orbit, retaining the same right hand sides. In particular the large-scale factor is still $s^5$. Its power comes from the six integrations by parts and summability.

The proof [rescales the compact test](RateTest.lean#L16) to $e_i^{4-d}f(e_i x)$. The scalar relating this to the fifth-order test need not be bounded as $i\to\infty$. The argument identifies the [actual smear](RateIdentify.lean) at each scale and applies the [vacuum estimate](RateAverage.lean#L23) with the new normalization. The coarse estimate at height one [controls the low bands](RateGrowth.lean#L39). The original point form controls the high bands. A natural number greater than $d$ absorbs the remaining polynomial growth. Finally, [nesting the compressions](RateSpread.lean) costs at most $2^d$ between consecutive dyadic energies. This proves the [ordinary one-field limit](RateTensor.lean#L41) and gives the maximum bound by finite intersection.

The fifth-order result below also provides alternative entry points when a point bound or a smear bound is already known.

## From one physical field to ordinary small energies

Take a single `ContinuumSector` $X$ and a nonempty finite family of its field labels $a_j$. Let $A_j(E)$ denote the physical point form at the origin compressed on both sides to the closed energy band $[0,E]$. With the hypotheses below, [`tail_tensor`](SquareTensor.lean#L52) proves that for every $\delta>0$ and every sufficiently small positive $E$,
$$
    \max_j\|A_j(E)\|\le \delta E^5 .
$$
The threshold applies to every component at once. None of the labels needs to be self-adjoint.

* For each component assume [`FifthBound`](FieldPair.lean#L26), a bound $\|A_j(E)\|\le C_j E^5$ near zero.
* Assume the original compact-test `WardLocality` and [conjugate vacuum decay](CanonicalAverage.lean#L22) $\|A_j(E)^*\Omega\|=o(E^5)$. This is a hypothesis on one vector per label.
* Use one [equal-cutoff bound](SquareTensor.lean#L31) on the original smear for each label. Put $e_i=2^{-i}$ and $f_i(x)=e_i^{-1} f(e_i x)$. For every Schwartz test $f$ with closed support inside the open unit diamond, require a constant $A_f\ge0$ such that for each positive integer $n$ and all sufficiently large $i$,
$$
  \left\|P_{e_i n}\,\operatorname{smear}(a_j,f_i)\,P_{e_i n}\right\|\le A_f(1+n).
$$
The threshold in $i$ may depend on $f$, the label and $n$. The same $A_f$ works for every $n$ at a given label. One can supply this bound directly or derive it by the annular argument below. Polynomial growth of the point field alone gives no such step in this argument.

[`square_tensor`](SquareTensor.lean#L46) also accepts a weaker selection condition. For each strictly increasing sequence of dyadic indices one may choose a single ultrafilter containing the tails of the index set. It must work for all the tests and integers for this label. The displayed bound then need only hold on a member of that ultrafilter, which may vary with $f,n$. [`regular_tensor`](RegularTensor.lean#L33) remains available with a direct bound on the two native rows.

### Deriving the two bounds from annular tests

[`ring_tensor`](RingTensor.lean#L40) gives the same conclusion from Ward locality, conjugate vacuum decay and [`FieldRings`](RingTensor.lean#L19) for the original fields. It derives both the fifth-power bound and the equal-cutoff bound. Here are the precise annular hypotheses, including the condition at transfer zero.

Fix a label and let $n=4^p$ with $p$ a nonnegative integer. Use [the orbit](MovingRings.lean#L15) of the original square $e_i^{-5} A_j(e_i n)$ under translations by $x/e_i$. Write $R_i(g,s)$ for its [transfer measurement](../mass_gap_formal_20261227/XuGap/BoostPatch.lean#L31) with symbol $g(k/s)$, suppressing $n$ in the notation. Take the [smooth cutoff](../mass_gap_formal_20261227/XuGap/TransferBand.lean#L18) $L$ equal to one through radius four and zero from radius eight. Set
$$
    G(k)=L(k)-L(4k),\qquad
    D(k)=G(k)\bigg/\sum_{\mu=0}^3 k_\mu^6 .
$$
The quotient extends by zero around the origin. Only these three fixed profiles enter the following estimates.

1. [Sharp bounds](RingBounds.lean#L16). One $C\ge0$ works for every $n$. For each fixed scale and $n$ the corresponding bound holds for all sufficiently large $i$.
$$
\begin{aligned}
  \|R_i(G,r^2)\| &\le C(1+n)r &&(0<r\le1),\\
  \|R_i(D,s)\| &\le C(1+n)s^5 &&(s\ge1).
\end{aligned}
$$
2. [Control at the center](CenterDecay.lean#L20). For each $n$ there is $B_n\ge0$ such that, for all sufficiently large $i$, one has both
$$
   \lim_{k\to\infty} R_i(L,4^{-k})=0,\qquad
   \|R_i(G,4^{-k})\|\le B_n 2^{-3k}\quad(k\ge0).
$$
Here the threshold for $i$ works for every $k$. No uniform growth bound on $B_n$ is imposed. The limit is in operator norm at each such $i$.

The low cutoffs telescope and cost at most $(8/7)B_n 2^{-3k}$. At $n=1$ the outer cutoff is already one on the transfer region. [`coarse_origin`](CoarseOrigin.lean#L41) obtains the fifth-power bound using just this case and nesting of the energy bands.

For a fixed test, [six integrations by parts](SixthTest.lean#L15) convert the second sharp bound into an estimate proportional to $C(1+n)/s$ for the tested annulus. The terms at $s=4^k$ are summable. The first sharp bound gives the summable factor $2^{-k}$ in the other direction. For each $n$, choose the inner cutoff by the center estimate and the outer cutoff by transfer support. The [finite sum](RingSum.lean#L16) only intersects finitely many eventual estimates, so the sharp bounds need no common threshold over scales. [Rounding the energy up](CofinalRings.lean#L21) costs a factor at most four in $1+n$. [`ring_orders`](RingTensor.lean#L22) then identifies the original physical smear. Verifying the annular estimates and the disappearance of the central part in the intended theory remains open.

### From one square to both rows

[PhysicalSquares](PhysicalSquares.lean#L26) identifies the displayed measurement with the sampled square on that band. Nesting recovers all rectangular compressions inside it. For a window with index $j>0$ the projection is $P_{e_i(j+2)}-P_{e_i j}$. At $j=0$ it is the entire $P_{2e_i}$, including the zero-energy subspace.

Let $B_{jk}(f)$ be the resulting rectangle between windows $j,k$ at a fixed scale. [ScreenOrder](ScreenOrder.lean#L22) integrates the actual time translation by parts and obtains
$$
  (1+|j-k|)\|B_{jk}(f)\|\le
    3\|B_{jk}(f)\|+2\|B_{jk}(\tfrac12\partial_0 f)\|.
$$
The derivative has the same support bound. Iteration in [LinearWindows](LinearWindows.lean#L21) gives a numerator linear in $1+j+k$ and any inverse power of $1+|j-k|$. Exponent three suffices for the existing row and column summation. At every finite step only finitely many sets of indices need to be intersected.

[ScaledClock](ScaledClock.lean#L19) and [RectangleTime](RectangleTime.lean#L20) identify the actual energy commutator on both band edges. [SquarePair](SquarePair.lean#L35) takes the adjoint of the same sampled square at the conjugate test and reverses the two cutoffs. Consequently [SquareRegular](SquareRegular.lean#L20) supplies both order-one bounds and their iterated time commutators on the native smooth domain. No separate physical inequality is required for the conjugate label.

### Constructing the local measurements

For a test $f$ in the diamond, take the actual field at $e_i^{-1}f(e_i x)$ and its original backward action. [PhysicalParity](PhysicalParity.lean) derives the parity of both native rows from the original grading. [LocalRows](LocalRows.lean) places their translates in the original ball centered at $y/e_i$ of radius $\eta/e_i$. The compact Ward identity supplies the charge variation in the opposite parity. The conjugate row uses the conjugate test at the original conjugate label.

[ShiftWindows](ShiftWindows.lean) and [NativeShift](NativeShift.lean) transport these translates through the original cutoff windows. [SpinRows](SpinRows.lean) handles the factor $1/\sqrt{e_i}$ in the charge variation. [PhysicalLocality](PhysicalLocality.lean) then proves the signed locality identities on the same native core for the two actions and their actual spin variation.

[LocalOrbit](LocalOrbit.lean) assembles these identities, the adjoint pairing, the native D3 data and the two regularity bounds. One seed with radii $1/32$ and $1/16$ and its slope cost work for every test and every smoothing parameter. This constructs all readings needed in [the preceding theorem](NativeTensor.lean#L39). The preceding theorem remains available for a direct measurement argument.

### Where the square average and charge data come from

[DualPower](DualPower.lean) proves the conjugate identity for every finite band and point. The adjoint norm identity gives one low-energy constant for both labels. [CanonicalRead](CanonicalRead.lean) identifies the forward action with that in [#1196](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1196) by the equality $E^{-1} f(Ex)=E^{-5} E^4 f(Ex)$ in the physical sampling integral. Pairing with all smooth vectors identifies the two backward actions on the same domain. We need no comparison of self-adjoint extensions.

[CanonicalAverage](CanonicalAverage.lean#L26) uses that backward action to transfer the positive square average on input band two from [the physical source theorem](../mass_gap_h1_physical_point_global_20261228/ActualOriginalLocalPairFromPhysicalPoint.lean). The graph in the reading still comes from the original pair. [NativeReadings](NativeReadings.lean#L30) uses the [native D3 contract](../mass_gap_h1_actual_native_d3_20261228/ActualNativeD3Contract.lean) from [#1204](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1204) on the very same ultrafilter. It supplies the Ward core, grading and energy cutoff and fixes the real part of the standard positive profile. This constructs [the data used by the earlier theorem](DyadicSector.lean#L67).

### From the selected limit to the full energy interval

[Rectangles](Rectangles.lean#L23) uses the actual left and right bands $e_i l,e_i m$ and scales the point form by $e_i^{-5}$. [FifthTest](FifthTest.lean) uses $f_E(x)=E^{-1}f(Ex)$. Changing variables in four dimensions supplies the other four inverse powers. [PhysicalRead](PhysicalRead.lean) identifies the resulting rectangular integral using the sampling law. [FieldPair](FieldPair.lean) takes the action and the adjoint from the same smearing on the smooth domain. Thus [`physical_decay`](PhysicalDecay.lean#L64) proves convergence of $\|A_j(e_i)\|/e_i^5$ to zero along this ultrafilter.

If convergence on the full dyadic sequence failed, there would be a strictly increasing selection on which the ratio stayed above some positive number everywhere. No ultrafilter on that selection could give zero. [DyadicLimit](DyadicLimit.lean) then places $E$ below a dyadic scale $d$ with $d\le 2E$. Nesting gives $\|A_j(E)\|\le\|A_j(d)\|$ and the denominator costs at most $2^5$. An alternative lemma accepts all cofinal ultrafilters on the original dyadic sequence.

The fifth-power argument remains conditional on the original field estimates, Ward locality and the stated order-one estimate on the physical smears. The normalization here is the one for a fifth-power point bound in [Xu, Appendix D.3](https://arxiv.org/html/2612.20720v2#A4.SS3). The [odd curl argument](../mass_gap_20261227/gap_curl_locality_dec27.md) uses a different exponent $9/2$. It does not supply a microscopic continuum sector or establish H1.

## The two underlying transfer arguments

For a sequence $e_i>0$, write $P_b$ for the **closed** energy cutoff of one joint spectrum and $U$ for the given ultrafilter on the natural numbers. With the global and local data described below, [`XuGap.NativeSchwartz.original_decay`](PointZero.lean#L85) proves

$$
  \lim_{i\to U}\left\|P_{e_i}\,D_{11i}\,P_{e_i}\right\|=0.
$$

This is a statement about the original operator norms. It applies to the supplied array, with its normalization. The theorem does not assert that an arbitrary family of interacting fields satisfies the hypotheses. It gives convergence along the specified ultrafilter. The dyadic argument above gives one sufficient family of selections for the physical fifth-power normalization.

### The two inputs that should be kept separate

1. **Global test data.** For every Schwartz test $f$, provide [`NativeCutBlocks`](../mass_gap_h1_native_field_energy_20261228/ActualFiniteBandUltralimitNativeCutBlocks.lean) for the same spectrum and scales. At fixed input cut, the output tails are uniformly Cauchy in operator norm over $i$. Bounds and tail thresholds can depend on $f$. In [`Tested`](BlockRead.lean), every one of these blocks is the integral
   $$
   B_f(l,m,i)=\int f(x)\,W_{e_i l}(x/e_i)\,D_{lmi}\,W_{e_i m}(-x/e_i)\,dx ,
   \qquad W_b(y)=S.U(\mathrm{splitPosition}(y))P_b .
   $$
   The same array $D$ works for every $f$. The proof here puts no common norm bound on that array.
2. **Local fields.** [`LocalSource`](PointZero.lean#L36) applies only to tests supported in the open diamond of radius $0<\eta\le 1$. It requires an [original local pair](../mass_gap_h1_native_witness_density_20261228/ActualOriginalLocalPair.lean) matching $B_f(l,2,i)$ for every $l,i$ before the limit. It also requires the positive square average on the adjoint column and the local measurement orbit for each positive smoothing parameter. The local pair includes both row estimates, the adjoint relation, cut bounds and tails. The theorem also uses the stated Ward core, energy cut, grading, short seed and positive normalized profile.

In particular one can use a bounded column for a general test without constructing its full unbounded field. The approximating local fields still carry the graph and physical average hypotheses. The [D1, D4 and D5](../mass_gap_h1_u1_progress_20261228/SCORE.md) tasks of supplying these inputs for the theory remain distinct.

## Starting with untested rectangles

[`raw_decay`](RawDecay.lean#L55) proves $\lim_{i\to U}\|D_{11i}\|=0$. It accepts a different set of initial data. The [untested array](RawBlocks.lean) must restrict on both sides under the actual cuts, and satisfy a common bound
$$
    \|D_{lmi}\|\le C(1+l+m)^p .
$$
In particular $P_{e_i}D_{11i}P_{e_i}=D_{11i}$. The price of this route is a common polynomial bound and, for a local test, identification of the forward field on **all** finite rectangles. The [short-test hypotheses](RawDecay.lean#L36) still require actions on the common smooth domain with an adjoint pairing, the source average and the measurement orbit. The last two are for the graph and column constructed from those very actions. The spectrum, scale sequence, Ward data and profile are unchanged.

* [Screen](Screen.lean) uses $P_{2e_i}$ at $j=0$ and $P_{(j+2)e_i}-P_{je_i}$ for $j>0$. This keeps the zero-energy subspace. The windows overlap. [ScreenMotion](ScreenMotion.lean) divides the time generator by $2e_i$ to obtain unit-width intervals beginning at $j/2$. The two differentiated waves give opposite signs.
* [RapidWave](RapidWave.lean) and [RapidRows](RapidRows.lean) give, for every integer $N\ge 0$, a bound on the four-term difference of tested blocks by $C_N(f)(1+j+k)^p/(1+|j-k|)^N$. The constant works for every scale. [MirrorTest](MirrorTest.lean) interchanges the original cuts, takes the Hilbert adjoint of the array and conjugates the position test. [FiniteRead](FiniteRead.lean) uses the common-domain pairing to identify the adjoint without a second field identification.
* At fixed input $m$, [ColumnDecay](ColumnDecay.lean) uses $N=p+2$ and an induction in $m$ to control each consecutive output increment by $M_m(f)/(1+j)^2$. [TestedBlocks](TestedBlocks.lean) supplies the global uniform Cauchy tail. [ColumnLimit](ColumnLimit.lean#L58) telescopes the increments, then tests under arbitrary integer output cuts tending strongly to the identity. The actual uncut column has error at most $2M_m(f)/(1+n)$ in operator norm. [RawPair](RawPair.lean#L48) constructs the original pair with these bounds for both actions.

## Proof of the common conclusion

1. **Continuity without a supplied uniform seminorm.** [BlockRead](BlockRead.lean) integrates against a fixed bounded continuous orbit at each triple of indices. For one test and a fixed input cutoff, nesting controls all small output cutoffs by a single finite one. The uniform Cauchy tail controls the rest. [TestSeries](TestSeries.lean) proves convergence of normally summable Schwartz series, including every polynomial weight and derivative. [TestComplete](TestComplete.lean) extracts a rapidly Cauchy subsequence and proves completeness and barrelledness. Uniform boundedness in [ColumnBound](ColumnBound.lean#L42) now supplies one continuous seminorm controlling the whole column for **all** tests.
2. **The signs and the factor two.** [FutureMesh](FutureMesh.lean) chooses tags on the actual future cone, including its boundary. The input cutoff in the column is $2e_i$. After halving both frequencies the negative input has energy magnitude at most one, while the positive output can be arbitrarily energetic. With Mathlib's Fourier convention the forbidden-support condition is evaluated at $-k/(2\pi)$ for a transfer $k$ satisfying $\|k_\perp\|\le k_0+2$. [Transfer](Transfer.lean) changes variables once in dimension four. The map $h(x)\mapsto h(2x)$ is onto and takes a short test of radius $2\eta$ to one of radius $\eta$ by [Rescale](Rescale.lean). This is where the auxiliary input of radius two enters.
3. **Approximation for one vector.** [Density](Density.lean) applies the existing [cone density theorem](../mass_gap_formal_20261227/LocalBounds/Cone.lean) to the continuous column map. [ShortTransfer](ShortTransfer.lean) gives, for each input vector and accuracy, a test supported in the desired diamond. The approximation is in Hilbert norm with the full output retained. The test may depend on the vector. There is no uniform operator-norm density claim.
4. **Return to the original norm.** [ColumnMatch](ColumnMatch.lean) uses equality at finite output cutoffs and uniqueness of the column limit to match a local graph on the true input band. The [original point argument](../mass_gap_h1_actual_d4_read_20261228/ActualOriginalPointZero.lean) then gives [`low_zero`](PointZero.lean#L50) for every global test. A single Fourier plateau, valid for every $e_i>0$, recovers the exact compressed operator at $l=m=1$. A positive norm lower bound along $U$ would produce [witness vectors](../mass_gap_h1_native_cone_density_20261228/ActualNativeWitnessChoice.lean) and a [nonzero true-cut readout](../mass_gap_h1_native_witness_density_20261228/ActualNativePointWitness.lean), contradicting `low_zero`.

The plateau and the vanishing readout use the same spectrum and cutoff. This last step is needed because vanishing matrix elements on a fixed list of vectors alone would not imply vanishing operator norms.
