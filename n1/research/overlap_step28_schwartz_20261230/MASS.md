# Comparison at a positive mass

[Guide](README.md) · [Numerators](MINORS.md) · [Pressure estimate](PRESSURE.md) · [Audit](VERIFY.md)

The observable and its normalizing denominator stay at **zero mass**.
A positive mass is used only to bound their ratio. This distinction
matters on topological sectors with zero modes, where the massless
Pfaffian vanishes but a numerator with insertions can be nonzero.

Let $D$ denote the article's overlap operator, $C$ its charge
conjugation and $\kappa_N$ the nonzero Berezin orientation.
For a regular background $U$ let

\[
 P_m(U)=\frac{\operatorname{Pf}(C[mI+(1-m)D])}{\operatorname{Pf} C},
 \qquad Z_m=\int w_{\beta,c}(U)P_m(\operatorname{links} U)\,dU,
 \qquad R(m)=Z_m/Z_0.
\]

Here $w$ includes the cutoff, $dU$ is the fine-link probability
measure and the seam in $Z_m$ is the one used by `Paper.expectation`.
The formula for $Z_m$ only needs to hold on the support.
For $0\le m\le1$, $P_m$ is real and nonnegative there.
[`oriented`](ChargeLimit/MassDensity.lean) gives the equality with the
norm-based density, extended by zero wherever the weight vanishes.
[`partition_continuous`](ChargeLimit/MassContinuous.lean) proves
continuity on the closed interval. The Wilson weight dominates even
near singular links. At the endpoints $Z_0>0$ and $Z_1=\int w\,dU$.

## Ordered linear insertions

At a fixed regular background, take $0<t\le1$ and $m=t^2$.
For arbitrary complex vectors in the component space,

\[
 t^k \left|\kappa_N^{-1}\int d\lambda\,
 e^{\lambda^T CD\lambda/2}\prod_{i=1}^k(v_i^T\lambda)\right|
 \le P_{t^2}\prod_{i=1}^k\|v_i\|_2 .
\]

No separation, inverse propagator, spectral gap or nonzero
massless determinant is assumed. The following steps are checked
in the namespace `ChargeLimit.MassBound`.

1. Set $G_m(A)=m^2I+(1-m^2)A^\dagger A$ and $W_m(A)=|\det G_m(A)|$.
   [Determinant monotonicity](ChargeLimit/MassMonotone.lean)
   gives $|\det A|^2\le W_m(A)$ for contractions.
   The [compression argument](ChargeLimit/MassCompression.lean)
   gives $W_m(LAR)\le W_m(A)$ for two contractions $L,R$.
   The right inequality uses Sylvester's determinant identity
   to replace $A$ by its adjoint.
2. For distinct coordinates $p,q$, let $H$ be $A$ compressed off
   both axes and $J$ the unit alternating pair on them. The
   [exact rescaling](ChargeLimit/MassScale.lean) is
   $m^4 W_m(H+J)=W_m(H)$. Iterating the [ordered insertion identity](ChargeLimit/MinorInsert.lean)
   costs $m^4$ per pair on the fourth power of the numerator.
   [`word_weight`](ChargeLimit/MassWord.lean) includes repetitions,
   odd words and singular compressed operators.
3. A unitary substitution and Gram–Schmidt give
   [`hadamard` and `products`](ChargeLimit/MassHadamard.lean).
   The triangularized word has length at most $k$ and the
   excess factors of $t$ can be discarded. For $A=CD$ the
   [exact identity](ChargeLimit/MassPhysical.lean)
   $G_m(CD)=D_m^\dagger D_m$ gives $W_m(CD)=P_m^4$.
   It follows from $D=(I+V)/2$ with $V$ unitary.

## Mixed words and smearing

At price $\rho$ per linear vector put

\[
 p_\rho(\mathcal B_\pm)=6\rho^2+6,\qquad
 p_\rho(\mathcal F_{ij\alpha})=\mathbf 1_{i\ne j}\rho/1000,\qquad
 B_\rho(Z,l)=\prod_{i=1}^k\sum_h|Z_{l_i h}|p_\rho(h).
\]

$Z$ without a mass subscript is the article's field mixing matrix.
The second six in $p_\rho(\mathcal B)$ is the constant subtraction.
[`words`](ChargeLimit/MassLetters.lean) and
[`normalized`](ChargeLimit/MassIntegral.lean) give, for all locations,

\[
 |\langle O(Z,l,x)\rangle_0|\le
 H(Z,l):=\inf_{0<t\le1} R(t^2)B_{1/t}(Z,l)
 \le R(1)B_1(Z,l).
\]

The rightmost expression is the [pure Wilson comparison](MINORS.md).
[`labels` and `improves`](ChargeLimit/MassOptimal.lean)
prove both inequalities. [`correlation` and `uniform`](ChargeLimit/MassStrong.lean)
multiply $H$ by a fixed Schwartz bound for the whole joint test.
They apply on bounded sets in the strong dual topology, including
coincident points. If $H$ tends to zero the corresponding functionals
converge strongly to zero.

## How much can optimization save?

For $N\ge3$, write $a_N=3N^4/98$. For each $0\le s\le m\le1$,

\[
 R(m)\ge R(s)\exp\big((m^2-s^2)a_N\big).
\]

To see the source of this bound, let $x$ run through the eigenvalues
of $A^\dagger A$. The [common spectral formula](ChargeLimit/MassSpectrum.lean)
for $W_m$ multiplies $f_m(x)=m^2+(1-m^2)x$. With
$u=(m^2-s^2)(1-x)$ one has

\[
 f_m(x)(1-u)-f_s(x)=(m^2-s^2)(1-m^2)(1-x)^2\ge0.
\]

Since $1-u\le e^{-u}$, this gives
[`weight_gap`](ChargeLimit/MassGap.lean) without taking logarithms of
possibly singular determinants. Use the [Frobenius deficit](PRESSURE.md),
take fourth roots and integrate against the positive Wilson weight.
The [pointwise](ChargeLimit/MassPressure.lean) and
[integrated](ChargeLimit/MassRatio.lean) proofs hold for every
coupling and allowed cutoff. In particular the ratio is strictly
increasing. [`unique_mass` and `required_scale`](ChargeLimit/MassInverse.lean)
give a unique positive comparison mass at any prescribed ratio
in $(1,R(1)]$ and the necessary bound

\[
 R(m)\le B\quad\Longrightarrow\quad mN^2\le\sqrt{(98/3)\log B}.
\]

For $k>0$ set $\gamma_k=(3e/(49k))^{1/4}$.
Even after optimizing the mass,

\[
 B_{\gamma_k N}(Z,l)\le H(Z,l)
 \le R((bN)^{-2})\, b^{2k} B_N(Z,l)
 \qquad (b\ge1).
\]

For the [lower inequality](ChargeLimit/MassFloor.lean) take
$d=\exp(t^4a_N/(2k))$. The tangent inequality $ex\le e^x$ at $x=1$
gives $\gamma_k N\le d/t$. Each insertion costs at most $d^2$ times
as much at $\gamma_k N$ as at $1/t$. The factor $d^{2k}$ is at most
$R(t^2)$. For the [upper inequality](ChargeLimit/MassWindow.lean)
choose $t=1/(bN)$. The formulas permit arbitrary mixing, zero rows
and exact zeros on diagonal directions.

## A scalar criterion along one regulator sequence

[`window_iff`](ChargeLimit/MassCriterion.lean) proves the following
equivalence for any scaling sequence, $k>0$ and any fixed label word
with $B_N(Z,l)>0$ eventually. All quantities use the same varying
$N,\beta,Z$ and fixed cutoff as the signed readings.

* There is a fixed $D\ge1$ with $H(Z,l)\le D B_N(Z,l)$ eventually.
* For some fixed $b\ge1$, $R((bN)^{-2})$ is bounded eventually.

The second condition suffices for **all** label words, including zero
rows. For necessity take a trial value below $2D B_N$. At prices at
least one, increasing the price by a factor $\lambda\ge1$ increases
every row bound by at least $\lambda$. Thus the trial must have
$t\ge(2DN)^{-1}$. Transfer the exponential gap from $(2DN)^{-2}$ to
$t^2$ and use the same tangent inequality as above.
[`window_necessary`](ChargeLimit/MassConverse.lean) bounds
$R((2DN)^{-2})$ by
$2D\exp(3/98)\max(1,\gamma_k^{-1})^{2k}$.

This criterion characterizes one **absolute upper bound**. A lower
bound on $H$ gives no lower bound on a signed correlator. Existence
of the bounded mass ratio on a proposed trajectory, control of
cancellations, the required short-distance asymptotics and the
continuum construction remain distinct problems.

The same comparison at mass $t^2$ gives [normalized estimates for
the actual centered equations](CROSS.md), including charged projections.

A [fixed-order alternative](SCALAR.md) replaces comparison at a
positive mass by finitely many measured scalar powers in the
original massless theory, including coincident insertions.
