# Finite scalar moments control the normalized minors

[Guide](README.md) · [Mass comparison](MASS.md) · [Centered rows](CROSS.md) · [Construction](CONSTRUCTION.md) · [Audit](VERIFY.md)

The main theorem is [`ScalarMass.normalized`](ChargeLimit/ScalarNormalized.lean).
It removes the positive comparison mass from the final bound. At any
fixed order it only uses finitely many scalar readings in the original
massless theory. The constant in the polynomial argument is independent
of the number of links or components.

## What must be measured

Use the same cutoff, period, bare coupling, antiperiodic cut and
expectation as `Paper.Target`. Put $S=\tfrac12\lambda^TC\lambda$
where $C$ is the full charge matrix. The
[literal lattice identity](ChargeLimit/ScalarBilinear.lean) is

\[
 S=\tfrac12\sum_x
   \left(\mathcal B_+(x)+\mathcal B_-(x)+12\mathbf1\right).
\]

Both $\mathcal B$ fields include the subtraction in `Paper.latticeField`.
The sum uses coarse sites, no mesh-volume factor and no field mixing.
Define

\[
 M_j=\left\langle S^j/j!\right\rangle_0,\qquad
 C_q=4(q+1)\sum_{j=0}^{q+1} M_j.
\]

[`measure` and `mean_nonneg`](ChargeLimit/ScalarMean.lean)
prove $M_0=1$ and $M_j\in\mathbb R_{\ge0}$, with equality of the
actual complex expectations to these real quantities. Powers include
all repeated sites. Estimating them from strictly separated Schwinger
functions alone would require an additional argument about contacts.

Consider any link-dependent exterior polynomial $Y$.
[`Priced`](ChargeLimit/ScalarMinor.lean) asks, on the Wilson support,
for the [ordered insertion bound](ChargeLimit/MinorCover.lean)
at every $0<t\le1$ with price $1/t$ and total at most $t^{-2q}b$,
where $b\ge0$. Then

\[
  |\langle Y\rangle_0|\le C_q b .
\]

For [any ordered mixed word](ChargeLimit/ScalarLetters.lean)
of $k$ fields this gives $q=k$ and $b=B_1(Z,l)$, the
[unit-price cost](MASS.md). In particular a bilinear costs 12
and an off-diagonal strength costs $1/1000$ before mixing. The
estimate applies to arbitrary mixing and arbitrary sites. For
a general $Y$ the inequality uses the article integral with its
Lean convention. Integrability can be checked separately. The
mixed words are smooth, and for the internal equations the
[exact balance theorem](CENTERED.md) supplies integrability.

## Why the coefficients are nonnegative

Work on a single regular coarse gauge background. Write $D$ for the
physical overlap and $\kappa_N$ for `Paper.massIntegral`. Introduce
an **additive** source $z$ and the polynomial

\[
 Q(z)=\kappa_N^{-1}\operatorname{Ber}
     \left(e^{\lambda^T CD\lambda/2} e^{z S}\right).
\]

The [finite exponential identity](ChargeLimit/ScalarSource.lean)
and [coefficient theorem](ChargeLimit/ScalarOriented.lean) identify
each coefficient with the corresponding unnormalized massless
insertion divided by the fixed orientation. Nilpotence handles
arbitrarily large indices. For $z>0$ the
[change of mass](ChargeLimit/ScalarScale.lean) gives
$Q(z)=(1+z)^{n/2}P_{z/(1+z)}$, where $n$ is the number of
components and $P$ uses the article's *interpolated* mass.
The sign at positive mass fixes the orientation. The imaginary
polynomial vanishes identically by evaluation on the positive axis.

If $x_i$ are the eigenvalues of $(CD)^\dagger CD$, the
[same spectrum](ChargeLimit/ScalarLift.lean) at all masses gives

\[
 Q(z)^4=\prod_{i=1}^n (z^2+2x_i z+x_i).
\]

This is [a polynomial identity](ChargeLimit/ScalarProduct.lean).
For $0<x_i<1$ the quadratic is irreducible over $\mathbb R$.
For $x_i=0$ it is $z^2$ and for $x_i=1$ it is $(z+1)^2$.
[`quadratic`](ChargeLimit/ScalarQuadratic.lean) even allows
$x_i>1$. In that case both linear factors have nonnegative
coefficients. For a prime factor of the product, remove it from
$Q$ or its cofactor according to divisibility. Each has positive
value at 1. The residual unit of $Q$ is a positive constant.
[`Extend.prime`](ChargeLimit/ScalarFactor.lean) and
[`divisor`](ChargeLimit/ScalarDivisor.lean) carry out this induction
directly for the coefficient and boundary inequalities. This
establishes positivity without inferring signs of coefficients
from pointwise positivity of a function.

## The two boundary coefficients

Write $P=\sum a_i z^i$ for any of the polynomials obtained in this
induction. For $z\ge0$ set
$F_q=\sum_{i<q}a_i z^i$ and $D_q=F_{q+2}-F_q$.
The key estimate, [`Balanced`](ChargeLimit/ScalarBalance.lean), is

\[
 F_q(P-F_q)\le(q+1)P D_q .
\]

It holds for constants. When adjoining a nonnegative factor $G$
of degree at most two, multiplication by its monomial of degree
$j$ [shifts the cutoff](ChargeLimit/ScalarShift.lean) by $j$.
Set $r=\max(0,q-j)$. For $0<j<q$, start from the bound at $r$
and add $(F_q-F_r)(P-F_r)\le P(F_{r+2}-F_r)$. Since $q\le r+2$
and $r+2\le q+1$, the resulting constant is at most $q+1$.
For $j\ge q$ use $F_r=0$ and $q+2-j\ge q$. For $j=0$ the old
bound applies directly. The [linear summation step](ChargeLimit/ScalarStage.lean)
uses $F_q(GP)\le G F_q(P)$ on the first factor and sums the
shifted estimates on the second. This explains why two adjacent
coefficients suffice.

Suppose $z^q b'\le P(z)$ for every $0<z\le1$. If $F_q=P/2$
at such a $z$, the [boundary estimate](ChargeLimit/ScalarChoice.lean)
gives $P\le4(q+1)D_q$ and
$D_q\le z^q\sum_{i\le q+1}a_i$. Otherwise the same conclusion
for $b'$ follows by continuity. Indeed if $b'$ exceeded the claimed
bound then $2F_q(1)<P(1)$, while
[the extra power in the tail](ChargeLimit/ScalarTail.lean)
would give $2F_q(z)\ge P(z)$ at some small positive $z$.
[`Balanced.truncate`](ChargeLimit/ScalarTruncate.lean) therefore proves

\[
 b'\le 4(q+1)\sum_{i=0}^{q+1}a_i .
\]

The proof does not divide by $P(0)$ and works for any number of
zero modes.

## Returning to the signed theory

For $0<z\le1$, each factor in $P_z^4$ is
$z^2+(1-z^2)x_i\le z^2+2x_i z+x_i$. Hence
$P_z\le Q(z)$. Apply the [ordered minor estimate](MASS.md)
at $t=\sqrt z$ and use the [finite truncation](ChargeLimit/ScalarMinor.lean)
*before* integration. Each coefficient, multiplied by the Wilson
weight, is [integrable and nonnegative](ChargeLimit/ScalarDensity.lean).
Integrate the [pointwise bound](ChargeLimit/ScalarEnvelope.lean)
and divide by the strictly positive integrated vacuum. This is why
the cost is a finite sum of actual $M_j$, with no rare-sector
denominator or optimization over a volume-dependent positive mass.

The proof supplies no uniform-in-period upper bound on the $M_j$.
Growth along a scaling sequence is a separate question.
For the [centered breaking comparison](SEPARATED.md) at two
points the sufficient growth test uses only $M_0$ through $M_3$.
On the index window [only $M_2$ needs a separate estimate](SUSCEPTIBILITY.md).
For one and two priced pairs, [the complementary determinant argument](CURVATURE.md)
removes the extensive contact terms from the price.
