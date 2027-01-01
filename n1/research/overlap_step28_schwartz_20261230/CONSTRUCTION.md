# A single conditional theorem for the construction

[Guide](README.md) · [Period selection](PERIODS.md) · [The cutoff threshold](THRESHOLD.md) · [Current comparison](BRIDGE.md) · [Verification](VERIFY.md)

The entry point is
[`ChargeLimit.Heat.Assembly.TrialChecks.construct`](ChargeLimit/AssemblyTarget.lean).
Its conclusion is the article's `Paper.SuperYangMills`. The theorem
takes **proofs of the inputs** in the left column below. Building
those inputs for the actual signed gauge theory remains open. In
particular the theorem is not an existence proof for the required
lattice estimates.

A separate [four-order test](SCREEN.md) gives a common-coefficient
route with scalar reconstruction and no heat carrier. Its extra
Ward statistic is built from finite signed measurements. It also
gives an exact sectorwise version for the article target.

For an alternative direct test of the signed word data, see the
[six-entry criterion](ONEFIELD.md). It derives the full forward
spectrum from local moments and small batches of vacuum readings
at four orders. It also gives a sectorwise target equivalence with
no common triple or bound on the trial coefficients.

The [four-entry test](STABILITY.md) supplies an explicit stability
bound for the calibrated coefficients, including perturbations of
the signed measurements. Its numerical nondegeneracy test is a
necessary consequence of a successful construction.

The [locality bounds](LOCALITY.md) apply to the actual overlap
and its rooted derivative in the [centered equations](CENTERED.md).
They include the unrestricted sum over the second endpoint.
[Normalized bounds](CROSS.md) retain the massless vacuum and
allow arbitrary repeated sites in the external word.
The [finite scalar moment theorem](SCALAR.md) controls normalized
minors of fixed order using only the unperturbed massless theory.
The [centered comparison](SEPARATED.md) then gives uniform
suppression of the cross contractions on separated compact tests
under finite-order growth bounds. It includes both projected
charges with unrestricted external mixing on the index window.
On that window the [scalar part of the comparison](SUSCEPTIBILITY.md)
at order two reduces to growth of one actual lattice reading,
the second moment of the unperturbed integrated scalar.
For the actual strength probes the [zero-index comparison](NEUTRAL.md)
uses only the opposite-chirality pair, including its diagonal.
It also proves an extensive lower bound for that pair. The
[complementary minor estimate](CURVATURE.md) puts only the square
root of one plus that reading in the normalized comparison.

## Equivalent input using the actual breaking

[`MicroTrials.construct`](ChargeLimit/WardTarget.lean) replaces the
elementary equations in the last row of the table below. Keep
the nonzero coefficient $w$, the comparison of currents and the
other hypotheses. On a single selected curve, it suffices to
test the [one-sided two-point readings](BREAKING.md) of the
[original signed breaking](LATTICEWARD.md). For the two bilinear
actions, use spin index zero and the empty input word. The tests
on all other word vectors and the divergence equations follow.
[`micro_iff`](ChargeLimit/WardTarget.lean) proves equivalence
with the existing input and retains the full conclusion below.

## Using the four-plaquette current

[`CloverTrials.construct`](ChargeLimit/CloverTarget.lean) permits
the [oriented four-loop current](CLOVER.md) in this same test.
[The auxiliary equation theorem](EQUATIONS.md) also permits the
symmetric two-link variation and clover gluino shift, with both
equation coefficients running, in this same separated reading.
[The sign of the second equation](ADAPTER.md) is fixed by the two actual
link turns, with a positive-density test that distinguishes both choices.
[The coarse action formula](PUSHDOWN.md) gives the same readings
by differentiating the common conditional polynomial.
[The actual constrained SU(2) paths](TREE.md) give a least quadratic
coefficient for the full cutoff weight in all three colors.
[The flat constrained problem](WHITNEY.md) has a unique minimizing
curvature. Its leading Maxwell coefficient is one and the force
error is bounded by the square of the lattice Laplacian.
[Relative gauge fixing](FOREST.md) gives a nonlinear bound on all
fine links, the uniform flat Hessian gap and the unique minimizing
velocity in that gauge.
[The nonlinear chart estimate](SMALLCHART.md) preserves a Hessian
lower bound of $1/128$ throughout a volume-independent box, including
the cutoff correction at sufficiently large inverse coupling.
[The stationary section](STATIONARY.md) exists uniquely in that box
for small coarse inputs, with uniform Lipschitz and exponential
spatial bounds for the full nonlinear equations.
[The free inverse and response](GREEN.md) have uniform absolute
row bounds with exponential tails. The derivative of the classical
stationary section at zero equals the independent tree optimizer.
[The stationary action](STATIONVALUE.md) is analytic in the classical
case and smooth with the cutoff. The Hessian has exponential row
tails and its cold value agrees with the integrated vacuum coefficient
after the Taylor factor of one half.
[The quantitative Schur expansion](CUBIC.md) controls the value,
section, response and reduced Hessian on a uniform supremum ball.
[A global fiber gap](GLOBALGAP.md) identifies every extremizer after
tree reduction and bounds the actual weight by Gaussian decay for
small **total** squared chord of the coarse field, uniformly in period.
[Conditional Haar concentration](GIBBS.md) bounds the mean squared
displacement per free link by `O(1/β)` and gives exponentially small
tails in the number of free links under the same type of hypothesis.
[The Haar exponent](VOLUME.md) gives a log cost of `(3/2) log β + O(1)`
per free link relative to the maximum.
[Translated product Haar](LOCALHAAR.md) has a continuous local
coordinate density positive at zero and common to every center.
[The compact Laplace theorem](GAUSSIAN.md) retains the Gaussian
prefactor for every continuous amplitude at fixed period.
[The fixed-boundary correction](FLUCTUATION.md) identifies the
coefficient of `1/β` for both the gauge and massless marginal costs.
[The determinant formula](DETERMINANT.md) evaluates the Gaussian
factor on the actual free axes and fixes the signs of all three terms.
[Uniform classical comparison](COLD.md) bounds the total error
between integrated log cost and global minimum by `O(N⁴/β)`.
[A varying-period Schur limit](JOINT.md) allows changing velocities
of bounded total squared norm when `N⁴/(βt²) → 0`.
[The exact tree measure](TREEHAAR.md) splits the full fine integral into
4 coarse links, 45 free links and 15 anchored vertex matrices per cell.
The conditional identities hold at every prescribed coarse field.
[Concentration at the identity](LAPLACE.md) controls all powers of
the rescaled action in the conditional gauge integral, even if the
numerator omits the cutoff. Its constants depend on the period.
[The pointwise optimization theorem](OPTIMUM.md) takes the actual
extremum first on the full nonlinear fiber. It proves the same
quadratic limit and the rooted derivative of every global optimizer.
[The integrated coarse gauge density](GAUGERATE.md) gives the same
coefficient when the zero-temperature limit is taken first. Its
logarithm is used only where the density is proved positive.
[For every twice continuously differentiable coarse curve](INTEGRATED.md),
the **actual conditional Wilson integral** has this coefficient in
the joint limit and in both orders. The proof includes the finite
fluctuation term and covers every three-color velocity at fixed period.
[The changing-period comparison](MATCHING.md) controls both true
one-loop coefficients and all probe speeds on the ordered Pauli rays
when $m^{15}/\beta\to0$, where $m=45N^4$.
[Color-balanced insertions](INSERTION.md) also have an integrated
joint response with the full cutoff denominator and a converging
fixed-temperature derivative.
[The linearized clover](CLOVERTREE.md) on every minimizing lift gives
the affine quarter with a volume-independent second-difference error.
[The integrated spin row](CONDITIONAL.md) realizes the same response
for arbitrary linear probes with the actual coarse overlap operator.
[The actual Wilson force](SCORE.md) on those same lifts gives
the symmetric Maxwell divergence with a fourth-difference error.
A nonzero minimizing example distinguishes the two proposed signs.
[The actual integrated Wilson force](INTEGRATEDWARD.md) realizes the
same nonzero sign test, with both projected responses and the fitted
coefficient combination on the full gauge fiber.
[The signed conditional ratio](SIGNEDFIBER.md) gives both rows with
the actual massless vacuum denominator, including a nonzero bare
gluino sign witness. An undivided identity pushes the corresponding
amputated expectation through all coarse fields at finite cutoff.
[The massless coarse marginal](VACUUMSCHUR.md) has the same leading
Schur form in the joint and both iterated limits, with the signed
quadratic correction retained at finite inverse coupling.
[The exact overlap mode calculation](DISPERSION.md) includes the
discrete low-momentum limit and identifies both projected equation
rows on a common centered product test at finite period.
[The fine-link estimate](FORCE.md) bounds its undivided density
derivative, retaining action suppression for distinct failed squares.
[The centered equations](CENTERED.md) identify the two remaining
cross terms and their exact charge selection at finite cutoff.
The current replacement requires an additional two-point comparison for the one
auxiliary insertion, at fixed profiles. The bare current coefficients
may depend on the cutoff. All other hypotheses and conclusions,
including the almost-everywhere assertion, are retained. For
calibration on the 24 independent curvature–gluino components,
[the current-space theorem](CURRENTS.md) proves diagonal action on
the two currents. Its [bridge](ChargeLimit/CubeBridge.lean) allows
the resulting scalars to depend on the output chirality.

The [five-reading theorem](CHANNEL.md) identifies the low
opposite-input tensor slots, the centered stencils testing them and
the two tree readings in original units. This includes the sign
obtained by periodic summation and an explicit smooth-profile error.
Application to the altered model requires estimates on its own
localized rows.

Given the raw single-step estimates, the
[inverse transport proof](TRANSPORT.md) constructs corrected
sections, controls the absolute leakage and selects a unique unit
equation pair. With an inverse bound on the two transported currents
it gives the normalized single-insertion estimate. These inputs
remain to be obtained on the actual altered return.

[Testing pairs of probes](MIXING.md) detects a common nonzero
coefficient pair directly on the original signed two-point lattice
breakings. For a fitted clover sequence it also gives a necessary
growth test on the relative normalization if the second coefficient
survives. Both statements require continuum limit inputs.

For the opposite-charge reading of Step 25, the
[reflected clover pair](REFLECTED.md) gives a quantitative free
Gram lower bound and two precise comparison criteria. The resulting
power estimate for the actual signed pair requires a marked comparison
and column controls. A source split and a separated upper bound are
further needed to eliminate the opposite reading.

## Determining the current coefficients

The [pure second column cannot be conserved](ANOMALY.md) in an
interacting supersymmetric Wightman sector. Its nonzero divergence
and a nonzero response can both be detected in a fixed countable
library. [Six derived readings](CALIBRATION.md) then determine
the coefficient triple up to one unit phase. The argument applies
to bounded common-coefficient laws across probability spaces.
The [exact word criterion](ChargeLimit/IntrinsicWords.lean) also
allows each sector to have its own triple.

For the common-coefficient route, the [fixed limit test](ChargeLimit/IntrinsicFixed.lean)
uses the normalized triple directly and retains the separated
short-distance condition on the bilinear. The [alternative with
a preassigned reference](REFERENCE.md) gives a prescribed spectator
and a direct finite-cutoff tuning formula under its comparison
assumptions. The [operator identities](NORMALIZATION.md) explain
the normalization in both approaches.
The [finite estimator](ESTIMATOR.md) uses measurements on one
chosen open patch at each of orders two and three, with explicit
order of limits and a joint subsequence theorem.

## Quantifiers of the stronger result

Consider one archive with a fixed cutoff $c$ and entries
$(N,a,\beta,Z)$ at period index $i$, offset $l$, displacement $x$
and finer cutoff index $k$. The microscopic mixing matrices are
26 by 26. Their [expansion to 66 labels](ASSEMBLY.md), the signs in
the bare weight and the actual bare coupling are used in the
lattice correlations. The array of measured frames has indices
$(i,l,x)$. The two arrays have distinct roles. Their common
calibration is required by the hypotheses described below.

For any prescribed countable list of schedules $l_j(i)$,
[`TrialChecks.realized_ae` and `TrialChecks.realize`](ChargeLimit/AssemblyTarget.lean)
give the following result for almost every $x$ in the interval and
in particular for some $x$.

1. There is **one** strictly increasing sequence $i_n$ of selected
   periods. For each $j$ the energy tends to zero and the limiting
   current has zero flux in the sense of
   [`Period.Result`](ChargeLimit/PeriodResult.lean). The Gram entries
   and the full Ward table converge together. The adjoint relations,
   spectrum and all separated Ward identities hold for those limits.
2. There is a family of [ensembles](ChargeLimit/AssemblyLaw.lean),
   one per schedule. Each has a fixed probability measure and a
   family of actual interacting Wightman theories. Each theory has
   physical supercharges in the sense of the article. The coefficients
   $(z,y,w)$ are common to every sector of that ensemble.
3. There is **one threshold** $b$ for all schedules. For every
   sequence $(n_p,k_p)$ with $n_p\to\infty$ and $k_p\ge b(n_p)$
   eventually, use exactly the archive entries
   \[
       (i_{n_p},\ l_j(i_{n_p}),\ x,\ k_p).
   \]
   After discarding a finite prefix, possibly depending on $j$ and
   the sequence, these entries give the full signed limit to the
   ensemble in item 2. This includes integrability, every order and
   every ordered joint test. In particular there exists a strictly
   increasing choice $k_n$ that uses every selected period $i_n$
   up to such a prefix.
4. The displacement and initial period sequence may depend on the
   list of schedules. The ensembles can differ among schedules.
   For a given schedule its ensemble works for **all** the fine
   sequences in item 3. This asserts neither uniqueness of the
   probability law nor uniqueness of any sector.

`TrialChecks.construct` applies the result to the constant-offset
schedules, takes one of them, and uses the actual lattice sequence,
measure and theories as witnesses for the target.

## Inputs and deductions

| What to prove on the candidate | What is proved here |
|---|---|
| Analytic scalar trials, the matched boxes and derivative law for their ratios, the [measured current sources and upper cap](MEASURED.md) | [Exponential deficit moment](DISK.md), [sign](SIGN.md) and a common zero-energy period selection |
| [Two-plane Gram bounds, eventual approximation by a countable family, local oscillation and point bounds off the diagonals](PERIODS.md) | A joint extraction with a positive limiting Gram matrix and a total family of probes |
| The finite time bands and side measurements with regularity, the two oriented mixed comparisons, discrete symmetries, grading and commutations, reflected shift, slope and cut and join tests in [`Period.Tests`](ChargeLimit/PeriodSeries.lean) | [Flat vanishing](ChargeLimit/PeriodSamples.lean), [gap induction and cone](GAPS.md), [closed generators](OPERATORS.md) and [all four closed variation forms](FORMDOMAIN.md) |
| Endpoint normalization and three diagonal spinor limits on the same Gram probes. Supply compact spatial insertion matrices with reversal and the two-sided heat bounds of [`Insertions`](GRAM.md) | The word carrier, vacuum, time evolution, point rows and homogeneous algebra. [`pure_iff`](ChargeLimit/AssemblySpin.lean) gives the exact chiral criterion |
| On this carrier the [signed grid checks](ChargeLimit/TrackHeat.lean), including a uniform estimate on chosen products and their nested limit to its heat table, scaling and [short-distance comparisons](THRESHOLD.md) | One common cutoff threshold for every ordered test and the interaction argument |
| Interior chart identities, divergence and bilinear transformation, and the [single-current comparison](BRIDGE.md) at unit separation for this very table and one common triple | Physical charge limits on the full cyclic Schwartz domain, the two algebra clauses, and [sector resolution](LAWS.md) with the common triple |

These last three rows are grouped in
[`Assembly.Fit`](ChargeLimit/AssemblyInput.lean). The quantifiers over
`EuclideanWords` and `VacuumPair` there specify which constructed
carrier to test. When the fit is applied, the first proof is supplied
by the measured gap theorem, and the second follows from the two
finite normalization limits. Those quantifiers do not allow an
alternative Hilbert representation to be substituted. The matrix
and coefficient choices need only be made for the Gram limit of
the row under test.

## Synchronization and reuse of the law

[`Inputs`](ChargeLimit/AssemblyVolume.lean) allows a further extraction
for the signed comparisons on each individual selected period
sequence. These comparisons and the measured tests can be obtained
in successive refinements. The proof invokes the former after
obtaining the latter and proves that the measured limits are retained.
The [outer tail relation](ChargeLimit/AssemblyRows.lean) preserves the
nested inner estimates, including the actual coupling, comparison
of the two short-distance words and expansion of the matrices.
[Uniqueness of a convergent Gram reading](ChargeLimit/AssemblyRetain.lean)
keeps the fit on the diagonal. This is why separate extractions for
the schedules suffice.

For each schedule, first use a reference curve to [construct the
physical charges](ChargeLimit/AssemblyInput.lean) and obtain the
probability space of theories by the bounded law theorem. Its mean
equals the prepared heat table on all ordered tests. By
[`Ensemble.keep`](ChargeLimit/AssemblyLaw.lean), the same probability
space and theories witness the limit for every other fine curve
with that table. Countable conjunction of the resulting threshold
conditions chooses a single threshold for the entire list.

## Scope of the checks

[`Audit.lean`](Audit.lean) prints the signatures and axioms of the
entry points and traverses the dependencies of the mathematical
inputs, including their constructor types. The input checks guard
against inserting a target, a physical charge record, a sector base,
or the Wightman and interaction predicates into the hypotheses.
They cannot establish that numerical assumptions hold on the
overlap-adjoint lattice. In particular, the prescribed measurements
must still be identified with the chosen bare family, with the stated
sign and normalization. A separate scope review of that identification
and of the relation to the article is needed.
