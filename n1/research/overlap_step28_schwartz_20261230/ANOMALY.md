# Why the second current cannot be conserved by itself

[Construction](CONSTRUCTION.md) · [Six measurements](CALIBRATION.md) · [Fixed reference](REFERENCE.md) · [Verifier](VERIFY.md)

**Theorem.** If $R$ satisfies `Paper.IsWightman`,
$A$ realizes `Paper.Supersymmetry R` and $R$ satisfies
`Paper.Interacting`, then `Physical.conserved R 0 1` is false.
See [`Anomaly.nonconservation`](ChargeLimit/AnomalyLimit.lean).
Only the nonzero and running clauses of the connected bilinear
are needed from interaction.

Write $S,T$ for the current columns with $(z,y)=(1,0),(0,1)$.
The result applies even when the given supersymmetry uses a linear
combination $zS+yT$. It permits $y=0$. No perturbative matching,
asymptotic expansion or value of a beta function enters.

## From conservation to the wave equation

Use indices $0,1,2$ for space and $3$ for time. Put
$m_i=\eta_{ii}$, so $m_3=1$ and $m_i=-1$ for the spatial indices.
Let $u(g)=B(g)\Omega$ be the upper bilinear vacuum vector.
The transformation law gives $Q_\beta u(g)=w v_\beta(g)$
and $Q_\alpha^* u(g)=0$, with $v$ the
[field response](NORMALIZATION.md). The lower-left block of
the Dirac matrix in the target is $\bar\sigma^\mu=m_\mu\sigma^\mu$.

Assume $T$ conserved. Its lower two rows, applied to the vacuum
and multiplied by $w$, imply
\[
  \sum_{\mu,\beta}\bar\sigma^\mu_{\alpha\beta}
          Q_\beta u(\partial_\mu g)=0 .
\]
Take the inner product against $Q_\alpha b$ for $b$ in the original
field domain. The mixed algebra and translation derivative give
\[
 \langle Q_\alpha b,Q_\beta u(h)\rangle
     =2i\sum_\nu \sigma^\nu_{\beta\alpha}
                \langle b,u(\partial_\nu h)\rangle
\]
for compact $h$. Taking the sum in $\alpha$ gives the trace
$2m_\mu\delta_{\mu\nu}$, with a total factor $4i$. Density yields
\[
              \sum_\mu m_\mu u(\partial_\mu^2g)=0.
\]
The proof never needs $Q_\beta u(h)$ to belong to the domain of
a second charge. See [the block calculation](ChargeLimit/AnomalyWeyl.lean),
[trace](ChargeLimit/AnomalyTrace.lean), [matrix elements](ChargeLimit/AnomalyLink.lean)
and [wave equation](ChargeLimit/AnomalyWave.lean).

The [extension](ChargeLimit/AnomalyCentered.lean) uses compact
approximants converging in Schwartz topology. Apply the continuous
projection $1-|\Omega\rangle\langle\Omega|$ and call the resulting
vector $b(g)$. The real bilinear form
$C(f,g)=\langle b(f),b(g)\rangle$ is conjugate-linear in the first
complex argument. The target's connected function is $C(\bar f,g)$.

## The two constants in the Euler identity

On tests put $x_i f(u)=u_i f(u)$ and $d_i=\partial_i$.
On real bilinear forms let $L_a$ and $R_a$ denote precomposition
by $a$ in the first and second arguments. Products in a single
slot reverse order. Set
\[
 P_i=R_{d_i},\quad X_i=R_{x_i}-L_{x_i},\quad
 A_{ij}=L_{x_i d_j}+R_{x_i d_j},\quad H=\sum_i X_iP_i,\quad
 E=\sum_i A_{ii}.
\]
Translations annihilate $C$ under $L_{d_j}+R_{d_j}$. Thus
$X_iP_j C=A_{ij}C+2\delta_{ij}C$ and $HC=(E+8)C$.
The translation equations also hold for $HC$.
The sign in $[P_i,X_j]=-\delta_{ij}$ follows from the
[order of precomposition](ChargeLimit/AnomalyPull.lean).
See [the relative coordinate calculation](ChargeLimit/AnomalyRelative.lean)
and [the radial identities](ChargeLimit/AnomalyRadial.lean).

Scalar covariance gives $(A_{i3}+A_{3i})C=0$.
The [rapidity sign](ChargeLimit/AnomalyVelocity.lean) comes from
`Paper.hat`. A [spatial spin lift](ChargeLimit/AnomalyAxes.lean)
transfers the axis-two calculation to each spatial direction.
Commutators yield the spatial rotations, hence
$m_jX_iP_jC=m_iX_jP_iC$ for every $i,j$.
Differentiate by $P_i$ and sum over $i$. The right hand side
reduces by $\sum_i m_iP_i^2 C=0$, leaving
\[
 m_j(HP_j C-4P_jC)=-m_jP_jC.
\]
Consequently $HP_jC=3P_jC$ and $P_jHC=2P_jC$.
It follows that $H^2C=2HC$, or
\[
                 (E+6)(E+8)C=0.
\]
The [contraction](ChargeLimit/AnomalyContract.lean) and
[factorization](ChargeLimit/AnomalyEuler.lean) hold on the whole
test space. There is no division by a Minkowski radius and no
excision of the light cone or the origin.

## Exact scale dependence

For $U_t f(x)=f(e^t x)$ the vector-valued derivative follows
from pointwise differentiation, continuity of the test orbit in
Schwartz topology and the integral identity for a continuous
linear image in a Banach space. See [`Flow.derivative`](ChargeLimit/AnomalyFlow.lean)
and [the radial flow](ChargeLimit/AnomalyRescale.lean). Thus for
$F(t)=C(U_t\bar f,U_tg)$ the derivatives are given by $EC$ and
$E^2C$ on that pair. Write $J=F'$. Then $J+8F$ and $-J-6F$
satisfy scalar first-order equations with exponents $-6,-8$.

At $t=-\log s$, $s>0$, the [exact formula](ChargeLimit/AnomalyPowers.lean)
is
\[
 F(-\log s)=s^6\,\frac{J(0)+8F(0)}{2}
             +s^8\,\frac{-J(0)-6F(0)}{2}.
\]
The tests satisfy $f_s(sx)=f(x)$, with no volume prefactor.
If the first coefficient is nonzero for any pair, multiplication
by $s^{-6}$ has a nonzero functional limit on **all** pairs.
If it vanishes identically, nontriviality at $s=1$ gives the
same conclusion with $s^{-8}$. [`running_iff`](ChargeLimit/PowerLimit.lean)
covers the target quantifiers over every family of scaled tests.
Both alternatives contradict running.

## Consequence on the original field domain

[`Intrinsic.z_ne`, `unique_phase` and `normalized`](ChargeLimit/IntrinsicSector.lean)
now require no separate reference. The argument uses the nonvanishing
ordered divergence, then the mixed algebra and adjoint relation to
fix a common unit phase. For two realizations on $R$, the same
phase $p$ gives $Q'=pQ$, $Q'^*=\bar pQ^*$ and
$(z',y',w')=p(z,y,w)$. There is exactly one realization with
$w=|w|$. Positivity follows from the target condition $w\ne0$.
