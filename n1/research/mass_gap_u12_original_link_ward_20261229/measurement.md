# Borel readings on a history with the original link marginal

[Results](README.md) · [Whole spaces](levels.md) · [Two changed ends](comparison.md)

## 1. Which probability is used

Let $(\Omega,\lambda)$ be a history space. A [`History`](SeaHistory.lean)
supplies a measurable link map $U$ with $U_*\lambda$ equal to the original
product Haar measure. Taking the links themselves gives `literal`.
In an extended history the auxiliary coordinates need no independence
from $U$.

For even side count and $m>0$ define

$$
 \mathcal Z_m=\int g_\beta(U)p_m(U)\,d\lambda,\qquad
 d\mu=\frac{g_\beta(U)p_m(U)}{\mathcal Z_m}\,d\lambda .
$$

[SeaLaw](SeaLaw.lean) uses the actual real weight, its sign, the
positivity of the integrated denominator and the cast back to the
original complex coefficient. [`History.project`](SeaHistory.lean)
shows that weighting the full history and projecting gives exactly
the same law as weighting the links. In particular $\mu$ is a
probability and $g_\beta(U)\ne0$ almost everywhere for it.
The measured rows and marks may depend on the whole history.

The identity `History.original` applies to any $F$ which equals
$p_m G$ on the admitted set. Integrating $g_\beta F$ on the base
and dividing by $\mathcal Z_m$ gives the tilted integral of $G$.
The corresponding [integrability equivalence](SeaDensity.lean)
is used separately. This matters in Lean, where equality of two
integral expressions alone would allow both integrals to be assigned
zero in the nonintegrable case.

## 2. Variable finite grids

On the open set where $g_\beta\ne0$, [SeaSupport](SeaSupport.lean)
proves continuity of $D,B,Z^{-1}$ and $K$. We need measurable
functions of the **distinct** values of the spectrum of $B$,
including at collisions. All matrix events use the Borel structure
of the ordinary finite product topology.

* [SeaClosed](SeaClosed.lean) identifies the active levels of any
  resolution with the real zeros of $\det(B-x1)$. The condition
  that this zero set hits a fixed $[a,b]$ is closed in $B$.
  It is the projection from the matrix space times a compact interval
  of a closed set.
* [SeaScan](SeaScan.lean) reads off the largest active point, using
  $-1$ for the empty set. After removing the largest point, a hit on
  $[a,b]$ is equivalent to a hit of the old set on
  $[a,\min(b,q)]$ for some rational $q$ strictly below the old maximum.
  This countable union gives the next measurable scan.
* [SeaEnumeration](SeaEnumeration.lean) sums over finitely many such
  steps and takes a pointwise eventually constant limit. The result
  works whenever reading the summand at any measurable moving point
  gives a measurable function.

## 3. Reading a moving projector

For $0\le x\le1$, the pointwise polynomial limit

$$
  \lim_{k\to\infty}\big(1-(B-x1)^2\big)^k=E_x
$$

holds even if $x$ is absent. On the eigenspace for $y$ the scalar
factor is $1$ for $y=x$ and lies in $[0,1)$ otherwise.
[SeaLimit](SeaLimit.lean) proves the formula and
[SeaMeasurable](SeaMeasurable.lean) applies it to measurable $x$.
Outside the interval the projector is zero. No uniform convergence
near a collision is asserted.

The resulting `spectral_sum` integrates the two constructions.
A summand depending on $E_x$ must vanish when $E_x=0$, so that
dropping inactive labels does not change the sum. For example,
[`History.observe`](SeaHistoryRead.lean) treats
$\sum_x\phi(z,x,M_x(u(z),v(z)))$ for $\phi(z,x,0)=0$
and measurable readings at moving arguments. Values outside the
admitted set may be filled in arbitrarily for the almost everywhere
statement under $\mu$.

## 4. Tests of the marked entries

[SeaSample](SeaSample.lean) assumes measurability of each elementary
row and birth and of $w_{ij}(z,x(z))$ on the live history for each
measurable $x$. This follows, for example, from joint measurability.
Apply the previous result with $\phi=w r$ and $\phi=|w r|$.
The pairing recurrence gives the grouped low word. Independence of
height **indices** in the finite sums gives a product of sums of
absolute marked lines times the norm of the grouped low remainder.
This identity in [SeaStatistics](SeaStatistics.lean) requires no
probabilistic independence of the lines.

[SeaSelector](SeaSelector.lean) supplies either strict or inclusive
high tests of $\sqrt{x}$ or $d(x)$ at a fixed threshold. At equality
the two tests differ and the same estimate holds for both. More
generally, for $s(x)$ either coordinate, a bound
$|w|\le L\min(1,s(x)/(ab))$ with $a,b,L>0$ gives
$|w|\le L$ and $(ab/L)|w|\le d(x)$. Only the displayed inequalities
and measurability enter the following estimates.
