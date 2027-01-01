# From a connected gauge response to the ordered reflection leaf

The comparison uses the [strict shifted words](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/fields.md)
and the true massless overlap denominator. Fix a physical period,
a reflection direction and a finite family of words with support a
positive distance from both faces. At each sufficiently fine cutoff
write $P_{xy}$ for the corresponding ordered doubled packet.
The shift is half a lattice spacing towards the reflection plane.
Let $A$ be the normalized physical matrix on the shifted plane and
$Y$ the normalized heat matrix at auxiliary coupling $\beta'\ge0$
and time $u\ge0$. Under the [coefficient hypotheses](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/PhysicalHeat.lean)
the latter is positive semidefinite, simultaneously in all entries.

## Exact path

Write $f_P={\rm Ber}_{CD_u}(P)$ and $g=f_1$. Use $L,L_d$ from
[locality](locality.md) and let $E=L-L_d$. Define

$$
 M_s(f)=\int dU\,w_\beta(U)e^{E+sL_d}f(U),\qquad
 Q_s(P)=M_s(f_P)/M_s(g) .
$$

The gauge collar stays in the measure. All exponents are real
and finite and [the vacuum integral is positive](PositivePath.lean).
The endpoint $Q_1(P_{xy})=Y_{xy}$ follows from the exact heat
identity. At $s=0$ the density already includes the residual.
[Compact differentiation](CompactDerivative.lean) and
[the endpoint identity](LocalComparison.lean) give

$$
 I(P)=\int_0^1\left(
   \frac{M_s(L_d f_P)}{M_s(g)}-
    Q_s(P)\frac{M_s(L_d g)}{M_s(g)}
 \right)ds=Q_1(P)-Q_0(P).
$$

This formula needs no division by the original local fermion
vacuum. Inserting the site decomposition of $L_d$ in the two
marked positions gives an [exact sum of responses](InsertionCells.lean).
[Constants in the marked observable cancel](Scaling.lean).
The exponential in $M_s$ uses the same full action for every
term of the sum.

## A common tolerance at the original endpoint

Let $D_0$ be the integrated sharp vacuum. For an error
$0<r\le1$, put $\eta=r|D_0|$. Take $d\ge1$, $d\ge16u$ and
for **every** packet and the vacuum take

$$
 u\ge\max\left(0,\log\left(1+10p+
 \frac{11p}{\eta}\int w_\beta(U)\sum_w|p_w(U)|\,dU\right)\right).
$$

Here $p=6n^4$ and $p_w$ are the raw free coefficients of the
packet, including its contact terms. [A common choice exists](Resolution.lean)
at each finite cutoff. These thresholds may depend on the
cutoff and on the actual denominator.

Indeed $|E|\le5pe^{-u}\le1/2$, so
$|e^E-1|\le10pe^{-u}$. Combining this with the
[minor bounds](minors.md) costs at most $11pe^{-u}$ per unit
of coefficient mass. [The integral estimate](Tally.lean)
bounds the unnormalized error by $\eta$. Put
$\alpha=M_0(g)/D_0$. Then $\alpha>0$, $|\alpha-1|\le r$ and

$$
 |A_{xy}-\alpha(Y_{xy}-I(P_{xy}))|\le r
$$

by [the common grid comparison](GridResidual.lean). In this
application positivity of $D_0$ is available from the trajectory.

## A sufficient one-sided estimate

For each direction $c$ in this finite word space, require

$$
 \exists t\ge0,\qquad |c^* I c+t|\le r .
$$

This includes control of the imaginary part. It allows a large
negative real response. The parameters $\beta',u,d$ may depend
on $c,r,N$ but must work together for the full matrix at that
cutoff. Multiplying the entry estimate by the coefficients,
using $\alpha\le2$ and positivity of $Y$, puts $c^* A c$
within $((\sum |c_j|)^2+2)r$ of the nonnegative real axis.
See [the direction lemma](DirectionTest.lean).

[`OneSided`](DirectionalReflection.lean) asks for this test for
every strict finite family and every tolerance at all sufficiently
fine cutoffs, at each sufficiently large period and in every
direction. It also asks for eventual bounds on shifted physical
pair readings so the [return to the original plane](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/Return.lean)
applies. It does not require a cutoff-independent bound on $Y$.

Alternative sufficient hypotheses in [`WordTransfer`](Result.lean)
are as follows.

* [`LoopTest`](LoopCriterion.lean) uses a bound on the positive
  diagonal and small signed integrals entry by entry. This implies
  the pair bounds and the one-sided estimate.
* [`SignedTest`](SignedCovariance.lean) uses the exact full $L$
  path, the direct coefficient errors and a diagonal bound.
* [`ResponseTest`](GaugeCriterion.lean) uses the integral of
  the norm of the response and separate size bounds.

Each conclusion requires `NumberData D z` and `Conventions D`
for the notes to which `ReflectionPositiveO` is applied.
In the open lattice problem these must hold on the **ordered**
notes. Data only on the initial notes do not supply that step.
No test is shown to hold uniformly for the interacting trajectory.
In particular exponential locality of a marked insertion gives
no bound by itself on its connected expectation with a smeared
field after normalization.
