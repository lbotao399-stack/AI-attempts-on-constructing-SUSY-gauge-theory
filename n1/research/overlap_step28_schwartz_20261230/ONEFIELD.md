# The forward spectrum and the charges from six-entry tests

[Construction](CONSTRUCTION.md) · [Ward identities](WARD.md) · [Four orders](SCREEN.md) · [Estimation](ESTIMATOR.md) · [Verification](VERIFY.md)

The target is the massless SU(2) statement `Paper.SuperYangMills`.
Theorems on this page are in `ChargeLimit.OneField`. The following
two uses of the criterion have different quantifiers.

* [`batch_criterion`](ChargeLimit/OneFieldBatch.lean) is an equivalence
  with the full article target. Retain the signed, ordered limits at
  **all orders** against the mean of the canonical Euclidean transforms
  of scalar word lists. Almost every list must satisfy
  [`LocalMoments`](ChargeLimit/LocalMoments.lean),
  [`Ergodic`](ChargeLimit/Ergodic.lean) and
  [`RunningTwoPoint`](ChargeLimit/InteractionNumbers.lean).
  The only further input is the countable approximation test below.
  A common mixing coefficient across sectors is unnecessary.
* [`decision`](ChargeLimit/OneFieldDecision.lean) tests for a
  **common** triple in `WardLimit` from a single signed lattice
  sequence. It uses extra assumptions on reconstruction, vacuum
  bounds and short distances, specified below. This is sufficient
  for the article target by `Screened.construct`.

Neither version requests the forward spectrum, a supercharge
operator, a short-distance four-fermion witness, or a bound on fitted
coefficients as an input. The local moment assumptions still involve
arbitrary word lengths. Neither theorem proves that the required
lattice estimates hold.

A [four-entry version with conditioning estimates](STABILITY.md)
uses a nondegeneracy test on three fixed entries and one varying
further reading. The finite search pools in the last section here
are unnecessary in that version.

The [action-restricted version](ACTION.md) keeps the same sector tests.
It permits restricting the fine integral and its vacuum to one common
event for every arity. It also quantifies the discarded contribution.

## The measurements

Fix a test family $B$ with a countable dense set of compactly
supported smearings in each prescribed ball. For a word list $m$,
write $\langle u,v\rangle_m$ for the sesquilinear Gram form using
the article adjoint recursion. At a triple $x=(z,y,w)\in\mathbb C^3$,
the [list of readings](ChargeLimit/OneFieldClause.lean) is the
following.

1. Twice the real vacuum clock number [`clockRow`](ChargeLimit/OneFieldClock.lean).
2. One vacuum squared norm for each sampled divergence, transformation,
   mixed or pure Ward equation. The inner and outer smearings have
   the prescribed finite radii. The ket in every case is the empty
   word. For example the transformation equation is the left
   action on a bilinear minus $w$ times its unit variation.
3. Four complex comparisons for each label $d$, radius $n$ and
   sampled $f$ at that radius. With
   $L_i,R_i$ the left and right graded current actions on
   $\Phi_d(f)$ applied to the vacuum, the $(i,j)$ reading is

$$
\langle R_i,R_j\rangle_m+\langle L_j,L_i\rangle_m
       -2\sum_\mu \sigma^\mu_{ij}\,a_\mu,\qquad
a_\mu=i\langle\Phi_d(f)\Omega,\Phi_d(\partial_\mu f)\Omega\rangle_m.
$$

The imaginary unit occurs in $a_\mu$. The reversed order in the
second Gram term and conjugation in the right action follow from
[the finite images](ChargeLimit/OneFieldImages.lean) and
[the coefficient splitting](ChargeLimit/OneFieldSplit.lean).
These actions have exactly two letters. The two Gram terms therefore
read words of length four and the drift reads length two. The
[grade argument](ChargeLimit/OneFieldFourth.lean) is algebraic, even
for indefinite input. The same [degree analysis](SCREEN.md) for
items 1 and 2 gives the union **2, 3, 4, 6**. Thus `read_congr`
allows all other orders to be set to zero when computing this list.
Positivity is imposed on the original full $m$.

For each set $S$ of **at most six** individual readings and every
integer $k\geq0$, require a triple $q\in\mathbb Q(i)^3$ such that

$$
   \forall c\in S,\qquad |r_c(m,q)|<1/(k+1).
$$

This is [`Approx`](ChargeLimit/OneFieldRational.lean). The triple
can change with $S$, $k$ and the sector. Within a batch it is the
same for every reading. The exceptional set in the sector version
can change with $S$ and $k$ by countability. Zero is allowed for
every coordinate of a trial. The theorem recovers a single exact
triple in each good sector and proves its response coefficient
is nonzero.

## Why the spectrum follows

The following order of proof avoids circular use of separation.

1. Use one batch with the four comparisons of a fixed label and
   smearing. Contract with an arbitrary spinor. Both Gram terms
   become squared norms. Passing to the limit of the entries proves
   the [Pauli derivative inequalities](ChargeLimit/OneFieldPositive.lean).
   The vectors used to obtain the Gram entries need not converge.
2. For each fixed label the range of $f\mapsto\Phi_d(f)\Omega$ is
   a translation-invariant linear space. Extend the inequalities by
   Schwartz continuity. Restrict translations to the Hilbert closure
   and their differentiable core to this range. The
   [restricted core theorem](ChargeLimit/OneFieldSupport.lean) gives
   forward support on each such range. No assertion about the
   translation spectrum of products has yet been used.
3. Suppose a localized homogeneous operator $A$ on the common domain
   annihilates $\Omega$. Graded locality kills the matrix elements
   against a distant translate of one compact field ket. The
   [two-line uniqueness argument](ChargeLimit/OneFieldStrip.lean)
   uses forward support on this ket only. It proves
   $A\Phi_d(f)\Omega=0$. Apply the same argument to the localized
   product $A\Phi_d(f)$ in a larger ball. Induction on word length,
   compact density and the domain adjoint give
   [`Single.separating`](ChargeLimit/OneFieldInduction.lean).
4. Once the vacuum equations hold exactly, continuity and separation
   give operator identities on the domain. Conservation, the clock
   and the mixed identity give the full forward spectrum via
   [`cone`](ChargeLimit/OneFieldUnscaled.lean). This works even when
   $w=0$. In a vacuum sector with a nonzero connected bilinear
   two-point function, the mixed and transformation laws then
   [exclude that value](ChargeLimit/OneFieldAttainment.lean).
   Running gives the required connected witness and, together with
   the exact laws, forces the odd four-point exclusion.

A second entry point, [`prior_iff`](ChargeLimit/OneFieldPrior.lean),
uses one-letter frequency quadratures in place of the Gram comparisons
at fixed nonzero $w$. In particular [`rigid`](ChargeLimit/OneFieldShort.lean)
shows that any two local lists agreeing at orders 2, 3, 4 and 6
satisfy the same Ward tests for every specified triple. They need
not be known to satisfy the spectrum condition beforehand.

## Why the approximation test gives an exact triple

The squared norms in item 2 can be tested for zero by adjoining an
arbitrary bra in the original domain. Each resulting scalar equation
is linear, pure quadratic, or mixed quadratic in the current
coordinates. The transformation coordinate enters linearly. Insert
a scalar $t$ multiplying the drift in the mixed identities and in
item 3. The physical scale is $t=1$ and the system at infinity uses
$t=0$. The clock is a mixed row after adding the conjugate.

[`Monomials.six`](ChargeLimit/Six.lean) selects at most six of these
equations which determine their entire common **zero set**, for
every $t$. Forgetting the bras gives a batch of at most six original
readings. [`budget`](ChargeLimit/OneFieldBudget.lean) proves the
exact assertion. The selection may depend on $m$. There is no
claim of a universal preselected batch or a comparison of error
sizes for all equations.

The measured squared norms control each selected matrix element
by [`controls`](ChargeLimit/OneFieldScalarLimit.lean). If the trial
coefficients escape, a limit of their unit directions solves every
equation at $t=0$. The diagonal Gram comparisons are then sums of
two nonnegative squares equal to zero. By steps 1–3 above, both
finite graded actions vanish on every supported elementary field
[as operators](ChargeLimit/OneFieldSilent.lean). The outer radius
covers the inner current and the inserted field, so adding any
multiple of this direction leaves even the nested actions unchanged.
The linear equations, clock and both Gram terms are
[unchanged as well](ChargeLimit/OneFieldInvisible.lean).

One can consequently eliminate a coordinate along the escaping
direction without changing the selected residuals. Iterating in
finite dimension yields attainment by
[`unbounded_iff`](ChargeLimit/OneFieldEscape.lean). This argument
requires no compact trial box. [`Approx.spectral`](ChargeLimit/OneFieldAttainment.lean)
uses only local moments and these approximate tests.

## Finite searches on the original signed lattice

Fix one open patch at each order, with the usual all-order
[`Sampled` bounds](ChargeLimit/CountedEnvelope.lean). Require local
moments and [`VacuumBounds`](ChargeLimit/VacuumBounds.lean) on the
decoded list. The extra searches use the four patches at orders
2, 3, 4 and 6 only. For the same $S,k$ as above, require a **finite**
set $Q\subset\mathbb Q(i)^3$ such that for arbitrarily large
resolutions, at arbitrarily large regulator indices for that
resolution, some $q\in Q$ passes the batch. Each reading uses
[finite sums of signed correlations](ChargeLimit/ScreenPanel.lean)
at that one stage.

The winning triple may vary between stages. The order of the two
limits is essential. The finite set $Q$ is fixed within a given
batch and tolerance, and can change freely between them.
[`search_iff`](ChargeLimit/OneFieldPanel.lean) proves equivalence
to the limiting approximation test by moving finitely many readings
and using a smaller tolerance. In the reverse direction a singleton
suffices. This argument gives no a priori search radius or finite
stopping rule.

With `Before g`, $\int g\ne0$ and `SeparatedSD L.table g`, these
conditions are equivalent to existence of some `WardLimit B L z y w`.
The proof first derives the full spectrum of the aggregate. It
then disintegrates the law. Positivity transfers the vacuum residuals
and a positive-measure set of components with a nonzero connected
two-point function suffices for [`law_nonzero`](ChargeLimit/OneFieldLaw.lean).
The separated estimate supplies this condition almost everywhere.
This last argument uses no ergodicity assumption on the aggregate.
