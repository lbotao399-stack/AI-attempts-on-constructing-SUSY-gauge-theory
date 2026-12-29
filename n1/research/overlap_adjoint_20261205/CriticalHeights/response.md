# The retained inverse row on the positive sea

Use the [actual regulator and input commitments](README.md). At a fixed
plateau, period and observing level $s$, let $a=a_N$ be the fine spacing.
Keep the mass $m=a\rho$ and the positive history of
[Start (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
We sharpen [Physical (8)](../PositiveHistory/physical.md) to

$$
 \mathbb E_m\|fD_m^{-1}\|^2\le C\beta_N/a .                         \tag{1}
$$

Here $\beta_N$ is the actual inverse coupling, the norm is the counting
norm and the expectation uses one $p_m=\operatorname{Pf}(CD_m)$.
First take a chiral coordinate $f=lB$ of the actual retained column
$B=B_{s,N}$. Its paired row is the other output coordinate up to sign,
including the real wave and seam factors, as checked in Physical §2.
The base gauge and auxiliary measure $d\mu$ precedes the Pfaffian and
$\mathcal Z_m$ is the integral of that Pfaffian against $d\mu$.

## 1. The coefficient at the origin

For a variable $z$ at the fixed cutoff let
$D_{az}=D+az(1-D)$ and $K_{az}=(1-D)D_{az}^{-1}$ when $z>0$.
Take the **unscaled** signed complete output pair
$P_{az}(f)$ of [Source §2](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md),
using its undivided polynomial at zero. With $b_N(z)$ the numerical
exponent extracted in
[Analytic §3](../../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md),
the empty and paired coordinates are

$$
 \begin{aligned}
 Z(z)&=e^{-b_N(z)}\mathcal Z_{az}/\mathcal Z_0,\\
 Y(z)&=\frac{e^{-b_N(z)}}{\mathcal Z_0}\int P_{az}(f)\,d\mu,\\
 Y(\rho)&=Z(\rho)\,a\rho\,\mathbb E_m\|fK_m\|^2.
 \end{aligned}                                                     \tag{2}
$$

The coordinate $P_0(f)$ is zero on every admitted field by
[Chirality (1)](../../mass_gap_d01_common_residual_trajectory_20261229/chirality.md)
with its index hypothesis. The excess is $2$ or $-2$ and the index
belongs to $4\mathbb Z$. Thus $Y(0)=0$ and the derivative of the
numerical exponential multiplies zero in $Y'(0)$.

One derivative in $z$ inserts the signed complete microscopic pair
with coefficient $a$. Write $P(e\cup f)$ for the resulting two
compulsory complete lines at zero mass, with $e$ indexing microscopic
lines as in [Probe §1](../overlap_window_probe_dec28.md).
Its sign is the product of the two line signs. The lines commute
as even blocks. This is one nonnegative summand of $P_s(e)$, the
sum over all subsets of output lines. Consequently

$$
 0\le Y'(0)
   =\frac{a}{\mathcal Z_0}
        \sum_{\substack{e\\\mathrm{microscopic\ lines}}}
            \int P(e\cup f)\,d\mu
   \le a\sum_{\substack{e\\\mathrm{microscopic\ lines}}}[P_s(e)]
   \le C_{s,d,J,L}\beta_N .                                      \tag{3}
$$

The final inequality uses the
[unmarked estimate §1](../../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-actual-probe-sharp-unmarked-mass-and-Holder-height-concentration-dec28.md).
In [Probe §2](../overlap_window_probe_dec28.md) the single constant
mass column at level $k$ costs $C a L^{N-k}\beta_N/\beta_k$.
At $k=s$, $a L^{N-s}=a_s$ is fixed, the denominator is bounded
below and the anchored evaluation and finite output cost are fixed.
The single numerical scalar is absent by charge. The extra two
comparison labels in Probe §3 are absent here. In particular (3)
uses no inverse at zero and no mass-dependent change of gauge law.

## 2. Uniform control of the remainder

Write $Y_j$ for the Taylor coefficients of $Y$. Apply the absolute
Taylor estimate of Analytic (1)–(4) at radius $\sqrt\rho$, still to
the same series. Here is why the larger radius is allowed. In that
proof take $h_k=2P_N^0\sqrt\rho\,a_k$ in place of
$2P_N^0\rho\,a_k$, with $P_N^0$ its fixed polynomial and $p$ its
one-step polynomial bound. Since $16p h_s\le1/2$ eventually by
Start (2), the induction gives $G_k\le16p h_k^2$. The sum at the
fixed output of terms of positive degree after scalar extraction
costs at most
$C_{s,d}(\exp(C_{s,d} V_s P_N\sqrt\rho\,a_s)-1)$,
where $V_s=(d/a_s)^4$ and $P_N$ is polynomial in $1+N$.
The degree-by-degree extraction is unchanged. The paired coordinate
is a fixed linear reading on the pushforward, so

$$
 \begin{aligned}
 \sum_{\substack{j\ge2\\\mathrm{Taylor\ orders}}}
     |Y_j|(\sqrt\rho)^j&\le P_N\sqrt\rho\le1,\\
 |Y(\rho)-\rho Y'(0)|
    &\le\rho\sum_{\substack{j\ge2\\\mathrm{Taylor\ orders}}}
              |Y_j|(\sqrt\rho)^j
      \le P_N\rho^{3/2}.
 \end{aligned}                                                     \tag{4}
$$

Only the series estimate uses this larger radius. On the physical
law, Analytic §3 gives $|Z(\rho)-1|\le P_N\rho$, so
$\operatorname{Re}Z(\rho)\ge1/2$ eventually. Take real parts in
(2) before dividing. The paired expectation is real, (3) is
unchanged and $|\operatorname{Re}Y_j|\le |Y_j|$ preserves (4).
The real hypotheses of CriticalResponse therefore apply even
without a reality convention for the extracted exponent.
Equations (2)–(4) yield

$$
 \begin{aligned}
 a\rho\,\mathbb E_m\|fK_m\|^2&\le2\rho(C\beta_N+1),\\
 \mathbb E_m\|fD_m^{-1}\|^2
   &=\mathbb E_m\|f\|^2+(1-m^2)\mathbb E_m\|fK_m\|^2\\
   &\le a P_N+2(C\beta_N+1)/a .
 \end{aligned}                                                     \tag{5}
$$

The identity is [Finite (5)](../PositiveHistory/finite.md).
This proves (1) by [Weights (1)](../overlap_deletion_product_dec28.md)
and the exponential decrease of $a$. We did not bound
$\mathcal Z_m/\mathcal Z_0$ by itself.
[CriticalResponse](CriticalResponse.lean) checks the tail, division
and actual positive measure implication with the series bounds and
coefficient identity as explicit hypotheses.

## 3. Transfer and the inner value

For $F=B-T$, the difference from the comparison column $T$, use
[Physical (2)](../PositiveHistory/physical.md). For a coordinate of
$F$ or a measured ordinary row $g$ the squared inverse cost times $a$
is at most $P_N(a^2+(L^{-u/4}+a^{4/5})/\rho)$. This tends to zero
faster than any fixed inverse power of $1+N$. Hence (1) holds for
$T=B-F$ by the squared triangle inequality. Fixed bounded combinations
of a fixed finite roster obey (1) by pointwise Cauchy–Schwarz, with
a changed constant. Coefficients on this roster may depend on the
history. For $g$, keep the prescribed internal path sum before
making the estimate.

For opposite Weyl rows $f,h$ of this family and $A\ge0$,
[Physical (6)](../PositiveHistory/physical.md), (1) and Cauchy–Schwarz
on the original draw give

$$
 \mathbb E_m\!
 \sum_{\substack{0\le c\le aA/\beta_N\\\mathrm{distinct\ heights}}}
       |fE_cD_m^{-1}C^{-1}h^T|
 \le (1-m)CA .                                                     \tag{6}
$$

Here $E_c$ is the entire original singular space projector of height $c$.
The kernel is included. For the same chirality the off-diagonal Weyl
part of $K_m$ drops out. Since
$\operatorname{Re}K_m=mK_mK_m^*$ and $K_m^*=\Gamma K_m\Gamma$,
the centered absolute sum is at most
$m\|fK_m\|\|hK_m\|$ by Parseval. Its mean is at most
$C\rho\beta_N$ by (5) and the same transfer. A marked unit costs
at most $aP_N$ separately. These statements concern one pair.
Saturation of several pairs is a separate issue.
