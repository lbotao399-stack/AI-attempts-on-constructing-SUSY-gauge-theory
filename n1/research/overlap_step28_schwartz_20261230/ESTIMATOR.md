# Coefficients from finite signed measurements

[Six readings](CALIBRATION.md) · [Local reconstruction](RECONSTRUCTION.md) · [Signed measures](LAWS.md) · [Checks](VERIFY.md) · [Finite Ward readings](SCREEN.md)

**Result.** Choose one open patch $U$ at order two and one
$V$ at order three. Each must meet its open time-order chamber.
Fix a countable test library $B$. There is a finite estimator at
each resolution and lattice cutoff. For every signed interacting
[charged law](ChargeLimit/WardModels.lean) with common triple,
the estimators converge in the specified order to
\[
 \left(\frac{\bar w z}{|w|},\frac{\bar w y}{|w|},|w|\right).
\]
See [`estimate_signed` and `shared_schedule`](ChargeLimit/IntrinsicEstimator.lean).
All three denominators used by the estimator are eventually positive.
The estimators take no selected reference slot, unknown coefficient
or lower bound for a signal as an input.

The [independent stability estimate](STABILITY.md) controls every
fitting rule on three selected entries. It uses orders two, three
and four and gives an error bound under thirty scalar discrepancies.

## What is sampled?

A [patch](ChargeLimit/PatchSampling.lean) carries a dense sequence
of centres in the intersection with the time chamber. Use compact
mollifiers around these centres, with zero in place of a test that
does not fit. Each [stencil](ChargeLimit/IntrinsicStencil.lean)
is a finitely supported complex weight on pairs
$(\text{field list},\text{centre and width})$.
At a fixed resolution every term uses the same cutoff and the
original signed, normalized correlation. The weights are chosen
in function space independently of the theory. The relevant
density argument is [`Patch.formula`](ChargeLimit/PatchFormula.lean).
It gives mathematical existence of the weights.

For each index $j$ the [six stencils](ChargeLimit/IntrinsicFiniteSix.lean)
approximate $(s,t,H,E,C_S,C_T)_j$. The first two come from
Euclidean ordered tests. The next four use finite linear combinations
of boundary words. [`accessible_test` and `accessible_words`](ChargeLimit/IntrinsicPatch.lean)
handle the two cases. In both cases the inner limit at each
resolution is a finite sum of ordered limits. The outer limit
uses the tempered continuous functional supplied by the
spectral estimates. Applying a boundary reconstruction directly
to the finite table has no role in this proof.

## Pooling noisy readings

Put $\Delta=tC_S-sC_T$. For each of the following pairs $(x_j,y_j)$,
the exact equations are $y_j=x_j u$ with the indicated common value.

| $x_j$ | $y_j$ | $u$ |
| --- | --- | --- |
| $\Delta_j$ | $t_j H_j$ | $z/w$ |
| $\Delta_j$ | $-s_j H_j$ | $y/w$ |
| $H_j$ | $E_j$ | $|w|^2$ |

These [three identities](ChargeLimit/IntrinsicRegression.lean)
also hold when the individual denominators vanish.
[`good_exists`](ChargeLimit/IntrinsicSignal.lean) ensures at least
one nonzero $x_j$ for each equation. For arbitrary complex $x,y$
define
\[
 d=1+|x|^2+|\bar x y|,\qquad
 a=\frac{|x|^2}{d},\qquad b=\frac{\bar x y}{d}.
\]
Both $a$ and $b$ have modulus at most one. Exact readings satisfy
$b=au$ and $a>0$ if $x\ne0$. Evaluate these [continuous functions](ChargeLimit/IntrinsicShare.lean)
on the finite data, even where the equations fail. For each
column of the table above use
\[
 \widehat u_N=
 \frac{\sum_{0\le j<N}2^{-j} b_j}
      {\sum_{0\le j<N}2^{-j} a_j}.
\]
This formula divides only after summation. At a vanishing total
weight Lean's division returns zero. [`Ready`](ChargeLimit/IntrinsicPool.lean)
separately checks positivity of the three totals and the fitted
$w$. Compute $\widehat w=\sqrt{\operatorname{Re}\widehat u^{(3)}}$
and multiply the first two fits by $\widehat w$.

[`subtotal_limit`](ChargeLimit/IntrinsicSeries.lean) dominates
each triangular array by $2^{-j}$ after padding by zero. Thus
coordinatewise convergence at each fixed $j$ suffices for
arbitrary growth $N\to\infty$. The limit denominator is positive
by [a single nonzero contribution](ChargeLimit/IntrinsicTotal.lean).
The [scalar estimate](ChargeLimit/IntrinsicEstimate.lean) then
gives the joint [triple limit](ChargeLimit/IntrinsicPool.lean).
There is no uniform rate in the patch approximation and no
lower bound uniform in the law.

## Order of the limits

* `estimate_signed` takes $N$ equal to resolution. For every error
  tolerance, for all sufficiently high resolutions, every sufficiently
  fine cutoff **depending on that resolution** works.
* [`schedule`](ChargeLimit/IntrinsicLibrary.lean) extracts a single
  strictly increasing sequence in both indices along which every
  library entry converges. `shared_schedule` allows any diverging
  number of terms along it. Existence of such a sequence gives no
  computable cutoff threshold or guarantee for the equal-index
  diagonal.
* [`identify_patches`](ChargeLimit/IntrinsicPatches.lean) compares
  possibly different regulator sequences on $U,V$. For every list
  and local probe it suffices that the absolute difference be
  arbitrarily small infinitely often, separately for that probe.
  Both signed realizations are assumed to exist. This forces equality
  of their triples up to a unique common phase.

## What the estimator leaves to prove

[`Numerical`](ChargeLimit/IntrinsicNumerical.lean) takes the nested
limit, requires convergence and eventual readiness, and tests the
decoded triple in the [sampled all-order criterion](ChargeLimit/DecodedLaw.lean).
With the stated separated bilinear estimates, `numerical_iff` makes
this equivalent to the existence of coefficients in `WardLimit`.
The six estimates alone are insufficient. Proving the remaining
bounds and all-order identities for a sequence of the original
lattice theories is still a construction problem.
