# When a two-point test controls all separated breakings

[Finite identity](LATTICEWARD.md) · [Clover](CLOVER.md) · [Combined construction](CONSTRUCTION.md) · [Single-current comparison](BRIDGE.md) · [Checker](VERIFY.md)

One countable set of **real, one-sided tests at order two** suffices
to detect conservation of the supercurrent, with one fixed pair
$(z,y)$, on almost every sector. The tests are equivalent to
conservation under the hypotheses below. If the ordinary signed
limits hold at every order, the same tests determine vanishing
of the full ordered hierarchy of breakings. No uniform analyticity
or domination across sectors enters the two-point argument.

These are conditional results. The lattice estimates needed to
make the tests pass with the physically calibrated coefficients are
open. In particular, $(z,y)=(0,0)$ is a trivial conserved current.
The construction also imposes a nonzero variation coefficient,
the action on the two bilinears and the current comparison.
Conservation alone does not fix the superalgebra.

## The hypotheses at order two

Let $L$ have [the scaling and grading of the article](ChargeLimit/LatticeLinear.lean).
Suppose its ordinary ordered two-point readings converge to a
table $D$ for every label pair and every joint compact smooth test
supported inside $x_3>y_3$. This is
[`ConvergesAt L D 2`](ChargeLimit/WardEpsilon.lean).
Assume $D$ at this order is an average of the article's Schwinger
readings over a positive measure $P$, with integrability for each
ordered test, and that almost every theory $T_s$ is Wightman.
[`Averages`](ChargeLimit/MeanRead.lean) requires no common Hilbert
space. The target uses a probability measure. This implication
also works for other positive measures.

Let $A_n$ converge entrywise to the following Euclidean rows,
zero on the bilinears, with both ordered curvature indices summed
as in the target.

\[
 E_{\mu\alpha,(\rho,\sigma,d)} =
  \big[z\gamma_\rho\gamma_\sigma\gamma_\mu+
       y\gamma_\mu\gamma_\rho\gamma_\sigma\big]_{\alpha d}.
\]

Here $\gamma$ denotes the Euclidean matrices. This $A_n$ contracts
the already mixed letters at cutoff $n$. The matrices $Z_n$ act
on the underlying bare fields. No rate is imposed on either
convergence assumption.

## A scalar to measure on the original lattice

Choose a compact complex test $g$ with closed support strictly
earlier than time $t$. Write $\theta_t g(\mathbf x,s)=
\overline{g(\mathbf x,2t-s)}$. Denote by $F_{n,\alpha}(a;q)$ the
[normalized lattice breaking](LATTICEWARD.md) at a two-variable
test $q$ with spectator label $a$ in the first position and the
current in the second. The factors $4/\beta_n$ and $a_n^7$ are
included. In the next formula $a$ is a label. Write
$\tau_a$ for `Paper.timeFactor` and $C_{da}$ for
`Paper.conjugation`. In particular, the adjoint acts on the
spin labels as well as the profiles. Define

\[
 R_n(\alpha,t,g)=\operatorname{Re}
   \sum_{\nu,d}\overline{\tau_d A_{n,\nu\alpha d}}
     \sum_a C_{da}\,
     \frac{F_{n,\alpha}
       (a;(\theta_t\partial_\nu g)\otimes g)}{\tau_a}.
\]

Differentiate **before** reflection. Both factors use the same
cutoff current. The formula above is
[`signal`](ChargeLimit/WardSignal.lean).

The countable list is defined by [`window`](ChargeLimit/WardScope.lean).
Use a fixed family dense in the Schwartz topology on each prescribed
support ball. For each compact member $f$ and direction $\nu$ take
the ordered analytic probes of
$(\overline{\partial_\nu f}, f)$ on the two integer indices of the
[deformation grid](ChargeLimit/OrderedProbe.lean). Each probe factors
as $H\otimes g$. The inverse Jacobian and the phase are assigned
to $H$. Choose a separating plane $t$ for their compact supports.
[`separate`](ChargeLimit/WardSeparate.lean) and
[`splitProbe`](ChargeLimit/WardFactor.lean) include zero factors.
These choices use only the tests. They precede the choice of a
sector and any limiting measurement.

The following three assertions are equivalent.

1. For $\alpha=0,2$, every listed $(t,g)$, every $\epsilon>0$
   and arbitrarily large $n$, one has $R_n(\alpha,t,g)<\epsilon$.
   Different thresholds and tests can use different subsequences.
2. For $P$-almost every $s$, on the given invariant domain of
   $T_s$, for every spin component and every Schwartz function $f$,
   \[
     \sum_\mu J^\mathrm{M}_{\mu\alpha}(z,y;\partial_\mu f)=0.
   \]
   This is `Physical.conserved` with the literal
   `Paper.QuantumTheory.supercurrent` and Minkowski matrices.
3. For $\alpha=0,2$, every spectator label and every strictly
   ordered two-variable test $q$, $F_{n,\alpha}(a;q)\to0$.

See [`test_iff`](ChargeLimit/WardOneSided.lean) and
[`original_mean`](ChargeLimit/WardAll.lean).
The single-sector version [`test_one`](ChargeLimit/WardOneSided.lean)
requires just convergence to that sector at order two.

## Proof of the detection step

**Positivity on each sector.** Let $M_{\mu\alpha b}$ be the
Minkowski coefficient of the current and let $d_3=i$, $d_j=1$
for $j<3$. The matrix identity
[`wick_current`](ChargeLimit/WardSpin.lean) is
$\tau_b E_{\mu\alpha b}=d_\mu i M_{\mu\alpha b}$.
Both current terms acquire the same overall phase.

Center the plane at time zero and take the cutoff
Fourier–Laplace test $W_{t,m}g$.
[Integration by parts](ChargeLimit/WardByParts.lean) gives
[`shifted_derivative`](ChargeLimit/WardFourier.lean),

\[
 d_\mu W_{t,m}(\partial_\mu g)=\partial_\mu(W_{t,m}g).
\]

In the original realization the cut-off vector is exactly
$i\,\operatorname{div}J^\mathrm{M}_\alpha(W_{t,m}g)\Omega$.
Its squared norm converges to the real part of the reflected
two-point reading [`score`](ChargeLimit/WardScore.lean).
The wave limit for the two fields uses their individual phases,
[`phase_limit`](ChargeLimit/WardApproach.lean).
The [common time offset](ChargeLimit/WardCentered.lean) is removed
before passing to the limit. The sector limit is nonnegative.
The [Cauchy inequality](ChargeLimit/WardCauchy.lean) shows that
a zero reading annihilates every later one-field spectator against
this earlier divergence. Its other factor is a finite two-point
limit for the spectator and its reflected adjoint.

**No cancellation.** The lattice signal has a limit by
[`signal_limit`](ChargeLimit/WardSignal.lean). The
[mean identity](ChargeLimit/WardBarycenter.lean) evaluates that
limit by a finite sum of integrable ordered readings.
[`no_cancellation`](ChargeLimit/WardNoCancellation.lean) applies the
zero-integral criterion to the nonnegative real part on each sector.
The one-sided condition is exactly the vanishing of this
nonnegative limit. No sign constraint on individual $R_n$ is used.
The countable intersection over the list is taken here, before
extending to arbitrary Schwartz tests. No exchange of a sector
integral with analytic continuation or a boundary limit is needed.

**From the ordered samples to the operator.** At either component
the vanished mixed readings give the differentiated Euclidean
identity on the two-index analytic probes. The contour argument
acts on the entire divergence. At fixed height and radius put

\[
 h_c(v)=c\big(\log(1+iv)-\log(1-iv)\big).
\]

The time variable of each slot is deformed with this common chart.
At a real sampling node $v_n=1/(n+2)$ one has $h_c(v_n)=i r_n$.
Differentiating the inverse affine map gives $-1/r_n$ in the
time direction. Multiplication by the chart gives
$h_c(v_n)i(-1/r_n)=1$. Thus the analytic expression has coefficient
$1$ on the time term and $h_c(v)$ on the spatial terms. All are
$1$ at the interior endpoint $h_c(v)=1$.
[`diskResponse`](ChargeLimit/WardDisk.lean) is holomorphic on a
single disk. The identity theorem at the accumulating nodes and
the [Wightman boundary limit](ChargeLimit/WardBoundary.lean) give
the corresponding Minkowski identity for the original pair of
tests. [`evaluated`](ChargeLimit/WardReading.lean) also reconstructs
a nonzero reading by the prescribed scalar continuation.

Contracting the left spectator with the adjoint divergence gives
[the squared norm on the vacuum](ChargeLimit/WardSquare.lean).
Separation for this compact local field promotes vacuum vanishing
to operator vanishing. Spin covariance supplies the other two
components. Continuity and the support exhaustion then give
the full Schwartz identity in
[`character`](ChargeLimit/WardCharacter.lean).
This argument does not require the invariant domain of an input
sector to equal the algebraic span of words.

## All orders and arbitrary positions

Suppose the ordinary signed convergence and average hypotheses
hold at the order in question. For any word of this length,
insert the divergence at any prescribed position.
[`split_cut`](ChargeLimit/WardSlot.lean) keeps the two spectator
lists on their original sides. Before taking the cut limit the
sum vanishes because the operator kills the vector formed by
the suffix. The [phase calculation](ChargeLimit/WardCut.lean)
factors out exactly the spectator phases. The result for products
extends to joint tests by local continuity on the chamber,
[`joint_zero`](ChargeLimit/WardFunctional.lean).
This is [`hierarchy`](ChargeLimit/WardHierarchy.lean).
Its [averaged version](ChargeLimit/WardAll.lean) uses ordinary
integrability only at that order.

At the lattice level the finite grading signs collapse to the
common suffix sign for $E$, since its even rows vanish.
[`all_orders`](ChargeLimit/WardRecover.lean) gives the following
consequence under `SignedLimits` and almost sure Wightman axioms.
If $A_n$ and $A'_n$ both converge to $E$, condition 1 tested
with $A_n$ is equivalent to the vanishing of the normalized
breaking with $A'_n$ at **every order, every component and every
position** on ordered tests. No rate uniform in the test, position
or order is asserted. In the other direction one can just retain
the last slot at order two. [`recover`](ChargeLimit/WardRecover.lean)
gives the same equivalence from `BoundedLimit` using its proved
disintegration. Bounded word moments across sectors are used to
supply that law when starting from this latter input.

## Input to the construction theorem

* [`word_test`](ChargeLimit/WardPromote.lean) identifies the
  two-point test with zero divergence residuals on arbitrary word
  vectors in the aggregate moment table. More generally
  [`lift_residual`](ChargeLimit/WardLift.lean) upgrades any compact
  Ward residual from the vacuum to arbitrary words in that table.
  The proof uses separation within the disintegration, avoiding
  a uniqueness-of-vacuum assumption for the aggregate.
* In the matched heat model [`first_iff`](ChargeLimit/WardFirst.lean)
  replaces the elementary Ward tests with $w\ne0$, the scalar
  divergence test and just two single-action equations at spin
  index zero, on the empty word and the support-dense profiles.
  The [second spin index](ChargeLimit/WardUnit.lean) follows by
  covariance after conservation has been established. The
  independent comparison with the closed variations is retained.
* [`Microscopic.any_curve`](ChargeLimit/WardAssembly.lean) allows
  the test to be checked along **one** selected curve of the
  matched grid. Every other selected curve passes for the same
  coefficients and any improving rows with that limit.
  [`MicroTrials.construct`](ChargeLimit/WardTarget.lean) gives
  the actual article target with this substitution, under the
  other assumptions of the [combined theorem](CONSTRUCTION.md).
  Its stronger almost-everywhere conclusion keeps the same joint
  period selection, all schedules in a prescribed countable
  family, and a common fine cutoff threshold.

The estimate on the actual gauge theory still has to supply the
one-sided readings and the normalization and comparison inputs
for the same fields. The two-point theorem concerns ordered
insertions. The [finite contact identity](LATTICEWARD.md) does
not determine the continuum counterterms at coincident points.
