# An inverse estimate from a subtracted pair

[Guide](README.md) · [Finite minors](MINORS.md) · [Massless coefficients](SCALAR.md) · [Opposite chirality](NEUTRAL.md) · [Separated tests](SEPARATED.md) · [Verification](VERIFY.md)

## Normalized statements

Fix the finite lattice, a real coupling, the article cutoff and the
[index window](ChargeLimit/IndexWindow.lean). Use $m=6N^4$ and the
literal massless expectation. Write

\[
 R=\Big\langle\Big(\tfrac12\sum_x\mathcal B_+(x)\Big)
               \Big(\tfrac12\sum_y\mathcal B_-(y)\Big)\Big\rangle_0,\qquad
 T=M_2-\tbinom m2 .
\]

The two sums include equal sites. Both bilinears use their original
lattice subtractions. $M_2$ is the second [additive mass coefficient](SCALAR.md),
including the factor $1/2!$. In particular $0\le R\le T$.
If `ScalarMass.Priced` with order $q$ and nonnegative budget $b$
holds for $Y(U)$ on the Wilson support, then

\[
 |\langle Y\rangle_0| \le
 \begin{cases}
   \sqrt{1+R}\ b & q=1 ,\\
   (1+T)b & q=2 .
 \end{cases}
\]

See [`Curvature.normalized` and `Curvature.fourth`](ChargeLimit/CurvatureNormalized.lean).
The first inequality needs no separate degree bound or axial
eigenvector assumption on $Y$. The requirement on $Y$ is a bound on
inserting it into the exterior algebra, at every price $1/t$ per
linear factor, $0<t\le1$. The price paid for $Y$ can be $t^{-2q}b$.
For instance, ordered products of two or four linear factors,
including complex linear combinations and mixed spin, use the
product of the vector norms.

The [centered strength comparison](ChargeLimit/NeutralEstimate.lean)
now uses the first constant all the way to the
[fitted joint test](ChargeLimit/NeutralFitted.lean).
Since $R$ is extensive from below, an upper estimate on it is still
needed. These bounds do not supply such an estimate.

## A pointwise spectral formula

Put $A=C D$ for the charge-conjugated massless overlap on a regular
background with the actual antiperiodic cut. Use $x_i$ for the eigenvalues
of $A^\dagger A$ with multiplicities. Let $P$ be the real oriented
Pfaffian of $A+zC$ divided by the mass-one Pfaffian, and write
$p_j=W[z^j]P$ for its coefficients with the Wilson weight $W$.
[The eigenvalues](ChargeLimit/CurvatureSpectrum.lean) belong to
$[0,1]$ and [the same list](ChargeLimit/CurvaturePhysical.lean) gives

\[
 P(z)^4=\prod_i g_{x_i}(z),\qquad g_x(z)=z^2+2xz+x .
\]

For $p_0>0$ set $d=p_0$ and $r=p_2/d-\binom m2$.
[Then](ChargeLimit/CurvatureDensity.lean)

\[
  4r=\sum_i\frac{1-x_i}{x_i}, \qquad
  0\le r,\qquad 1\le(1+r)x_i\quad\text{for every }i .
\]

The last inequality saves a factor of four compared with bounding
one summand by the whole sum. Here is the polynomial argument.
For a polynomial $F$ with nonzero constant coefficient write
$\lambda_F=F_1/F_0$ and

\[
 c(F)=F_2/F_0-\tfrac12\lambda_F(\lambda_F-1).
\]

This quantity [adds under multiplication](ChargeLimit/CurvatureJet.lean).
The exact finite identity $p_1=m p_0$ gives $c(P)=r$.
Each $g_x$ with $0<x<1$ is prime over the reals and
$c(g_x)=(1-x)/x$. At $x=1$ its linear factors have zero rate.
Every divisor of the full product has
[nonnegative rate](ChargeLimit/CurvatureFactor.lean).
In particular $g_{x_i}\mid P^4$ implies $g_{x_i}\mid P$ in the
interior, and $c(P/g_{x_i})\ge0$. This proves
[the individual bound and the sum](ChargeLimit/CurvatureRoots.lean)
without assuming an eigenvalue multiplicity rule.

## Complementary determinants

For a chosen coordinate list of distinct entries let $E$ project
onto the unchosen coordinates and put $Q=1-E$. If $AB=sI$ then

\[
 \det(I+E(A-I)E)\,s^{\# Q}=\det A\,\det(E+BQ).
\]

Here $\# Q$ denotes the number of chosen coordinates.
[The proof](ChargeLimit/JacobiColumns.lean) multiplies $AE+Q$ by
$E+sQ$ and uses $\det(I+XY)=\det(I+YX)$.
When $\|B\|\le1$, [$E+QBQ$ is contractive](ChargeLimit/JacobiBlock.lean)
and has the same determinant as $E+BQ$.
The signed pair replacements for the ordered word factor as
$[I+E(A-I)E]$ times the replacement matrix at the identity,
whose norm is at most one. The [row identity](ChargeLimit/JacobiRows.lean)
and [word proof](ChargeLimit/JacobiSection.lean) cover repeats and odd lengths.

Set $t=(1+r)^{-1/4}$. The spectral bound gives
[a contractive $B$ with $AB=t^2 I$](ChargeLimit/CurvatureInverse.lean).
Taking square roots of the determinant estimate and making the
[unitary change of generators](ChargeLimit/JacobiBasis.lean)
gives [the relative Hadamard bound](ChargeLimit/JacobiTest.lean).
For every priced order $q$, on $d>0$, the absolute weighted numerator
in mass-one units is therefore
[at most](ChargeLimit/CurvaturePrice.lean) $d(1+r)^{q/2}b$.

## The singular set and the integral

Write $H$ for the absolute weighted numerator in mass-one units, and put
$g=\mathbf1_{\{\operatorname{index}=0\}}p_2-\binom m2 d$ even when $d=0$.
On $d>0$ the index is zero and $g=dr$. On $d=0$ both $p_0$ and $p_1$
vanish, and for any $0<z\le1$ the massive comparison gives

\[
 z^q H\le b\sum_j p_j z^j .
\]

Taking $z$ down to zero [at fixed background](ChargeLimit/CurvatureZero.lean)
gives $H=0$ for one pair, and $H\le b p_2$ for two pairs.
Thus [everywhere](ChargeLimit/CurvaturePointwise.lean) $g\ge0$ and

\[
 H\le b\sqrt{d(d+g)}\quad (q=1),\qquad
 H\le b\left[d+p_2-\tbinom m2 d\right]\quad(q=2).
\]

In particular the two-pair bound retains contributions from zero
vacuum backgrounds of nonzero index. The [normalized integral](ChargeLimit/CurvatureMean.lean)
of $g$ is $R$. For the first inequality use
$2s\sqrt{d(d+g)}\le(s^2+1)d+g$ and
[choose $s=\sqrt{1+R}$](ChargeLimit/CurvatureYoung.lean)
after integration. The denominator throughout is the strictly positive
integral of the original $d$. No estimate on the Haar size of a
zero-mode set is used.
