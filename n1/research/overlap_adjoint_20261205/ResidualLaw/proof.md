# Physical source calculation

[Input and replay](README.md). Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.

## 1. Original measure and signs

Use [Finite §1](../PositiveHistory/finite.md) and [Source (1)–(3)](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md).
For spacing $a$, physical residual mass $\rho$ and bare mass $m=a\rho\in[0,1]$,
the half-overlap $D$ gives $D_m=m+(1-m)D$. The ordered vacuum $p_m$
uses $C=-J_{\rm spin}\Gamma$ and $C^{-1}=-C$. For the whole original singular
height $c$, each eigenvalue $c^2$ of $D^*D$ lies in $[0,1]$. Thus

$$
 D_m^*D_m=D^*D+m^2(1-D^*D),\qquad
 |\det D_m|^2=\prod_{\substack{c\\\mathrm{with\ multiplicity}}}
    (c^2+m^2(1-c^2)).
$$

[SeaSquare](SeaSquare.lean) uses the ordered charge Pfaffian at unit
mass in the square identity. [SeaOrder](SeaOrder.lean) uses the
original sign theorem and continuity at zero. Integrating the resulting
monotonicity against the unchanged nonnegative gauge law $d\mu$ gives
$0<\mathcal Z_0\le\mathcal Z_m$, with $\mathcal Z_m=\int p_m\,d\mu$.
This argument never cancels $p_0$ at a singular configuration.

[SeaDiagonal](SeaDiagonal.lean) applies compactness separately at each finite
regulator to the normalized original densities and the bounded affine rows of
[SeaAffine](SeaAffine.lean). Degrees exceeding the slot dimension vanish
by [SeaDegree](SeaDegree.lean). Intersect the finitely many remaining
neighborhoods, including those for the other periods at that depth. The
result permits arbitrarily small positive masses under any positive tolerance
sequence tending to zero. It gives no lower bound on the radii that would
admit a prescribed mass.

For $0<m\le1$, [SeaInverse](SeaInverse.lean), [SeaResolvent](SeaResolvent.lean)
and [SeaBlocks](SeaBlocks.lean) give, at the complete projector $E_c$,

$$
\begin{aligned}
 K_m&=(1-D)D_m^{-1},&
 D_m^{-1}&=1+(1-m)K_m,\\
 K_m+K_m^*&=2m K_m K_m^*,&
 K_m K_m^* E_c&=\frac{1-c^2}{c^2+m^2(1-c^2)} E_c.
\end{aligned}
$$

At each first deletion the partner at zero-based position $j$ of the remaining
list contributes $(-1)^j$. [SeaWick](SeaWick.lean) keeps all positions with
multiplicity. [SeaExpansion](SeaExpansion.lean) proves that the original
normalized degree-$k$ field density times $(-i)^k$ is the signed sum of
independent spectral assignments times the single normalized vacuum density.
In the [last-deletion convention](../PositiveHistory/SeaStage.lean),
`spectral_density` already includes the conversion to field order.
Use one expansion at a time. For physical field $f$ followed by equation
test $g$, [SeaStage](SeaStage.lean) gives exactly $a^4(gC^{-1})f^T$.
The higher contact recursion keeps the other hits with their original order.

## 2. Paired insertions and joint variation

The probability law for $\mathbb E_m$ is $p_m\,d\mu/\mathcal Z_m$ with
the auxiliary draws retained. [SeaDraw](SeaDraw.lean) begins with product
Haar. For any subsequent Markov kernel the original density depends on the
preceding coordinates. The composition-product integral therefore commutes
with this weighting, and its first marginal is unchanged.

For a chiral row $f$ and its paired row of [Source §2](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md),
$P_m(f)=p_m m\|fK_m\|^2$. The **physical** `Line.put` reading has the extra
factor $1-m$ by [SeaProbability](SeaProbability.lean). Including the gauge
density once, `sea_original_pair` integrates to $(1-m)[P_m(f)]_m$ in the
source normalization. [SeaOriginalMoment](SeaOriginalMoment.lean) proves

$$
\begin{aligned}
 \|fD_m^{-1}\|^2
 &=\|f\|^2+\big(2m(1-m)+(1-m)^2\big)\|fK_m\|^2,\\
 \mathbb E_m\|fD_m^{-1}\|^2
 &=\mathbb E_m\|f\|^2+\frac{1+m}{m}(1-m)[P_m(f)]_m .
\end{aligned}
$$

This includes $m=1$. [SeaStrength](SeaStrength.lean) proves integrability
from the admitted row bound and $m>0$. [SeaHistorySpectrum](SeaHistorySpectrum.lean)
identifies the native whole heights with the square roots of the Borel
squared heights including zero. [SeaHistorySweep](SeaHistorySweep.lean)
sums over changing finite spectra. To sum over cells, for each assignment
divide the norm of its entire cell by the number of assignments in that
cell, then sum over assignments. Each occupied cell contributes exactly
once by [SeaClasses](SeaClasses.lean). The only label tests in
[SeaFlagBorel](SeaFlagBorel.lean) compare two labels on the same draw.
The output set can include unused labels.

Take the [prescription](../PositiveHistory/physical.md) at fixed observing
level $s$, ratio $L>1$, exponent $0<\theta<1$ and terminal depth $N$,

$$
 u=\lceil N^\theta\rceil,\quad v=\lceil\sqrt u\rceil,\quad
 \rho=L^{-v},\quad a=a_s L^{s-N},\quad a_s>0.
$$

Use $d$ for the number of ordinary pairs in `Plan d`. Let
$P=C_0(1+N)^M\ge0$ bound the joint multiplier and let $R=\sqrt a P$
bound both families of rows. Assume each difference is a chiral row $f$
and that its integrated physical insertion satisfies

$$
 (1-m)[P_m(f)]_m\le P^2(L^{-u/4}+a^{4/5}).
$$

The bound is on the original insertion before any exterior multiplier.
For $T=L^{-u/8}+a^{2/5}$ and $a\le1$,

$$
\begin{aligned}
 a&\le T,\qquad L^{-u/4}+a^{4/5}\le T^2,\\
 \mathbb E_m\|fD_m^{-1}\|^2
 &\le (2R)^2+\frac{1+m}{m}P^2 T^2
 \le \left(\frac{3PT}{\sqrt m}\right)^2.
\end{aligned}
$$

One changed position costs $3RPT/\sqrt m$. Each other line costs
$R^2/m$. The [incidence identity](../PositiveHistory/SeaIncidence.lean)
charges every original position once. Write $Y,\widetilde Y$ for the
two readings in [Physical (4)](../PositiveHistory/physical.md), with the
same cells, flags and multipliers. For $d\ge1$ this gives

$$
\begin{aligned}
 \mathbb E_m\sum_{\substack{b\\\mathrm{joint\ cells}}}
 |Y(b)-\widetilde Y(b)|
 &\le |\mathrm{plans}(d)|\,2d\, P\,
 \frac{3RPT}{\sqrt m}\left(\frac{R^2}{m}\right)^{d-1}\\
 &=|\mathrm{plans}(d)|\,6d\,P^{2d+1}\rho^{-(d-1/2)}T.
\end{aligned}
$$

At $d=0$ both empty products agree. [SeaRateLimit](SeaRateLimit.lean)
proves convergence of the displayed error to zero after multiplication
by $(1+N)^J$ for every fixed real $J$. All input equalities and estimates
may begin at a finite onset. The spaces, flags and cells can vary with $N$.

## 3. Absolute value on the inner opposite event

For opposite Weyl rows $f,h$ the projected unit vanishes. On any admitted
draw the [opposite estimate](../PositiveHistory/SeaOpposite.lean) and
[SeaWindowLaw](SeaWindowLaw.lean) give for physical width $\kappa\ge0$

$$
\begin{aligned}
 \sum_{\substack{0\le c\le a\kappa\\\mathrm{distinct\ heights}}}
 |fE_cD_m^{-1}C^{-1}h^T|
 &\le (1-m)a\kappa\|fD_m^{-1}\|\|hD_m^{-1}\|\\
 &\le (1-m)a\kappa\frac{R^2}{m^2}
 =(1-m)\kappa\frac{P^2}{\rho^2}.
\end{aligned}
$$

This needs only the deterministic row sizes. [SeaInnerLine](SeaInnerLine.lean)
allows both orders and every raw, centered, unit or zero flag.
Require each nonzero assignment weight to contain at least one such
opposite line in the window. For each matching, set every qualifying
entry to zero. The weighted product of the resulting table vanishes.
Telescope from the original table to that table. Each of $d$ possible
changes pays the window bound, and the remaining factors pay $P^2/\rho$
on the same draw. [SeaSupport](SeaSupport.lean) and
[SeaInnerValue](SeaInnerValue.lean) yield, for $d\ge1$,

$$
 \sum_{\substack{b\\\mathrm{joint\ cells}}}|Y(b)|
 \le |\mathrm{plans}(d)|\,d\,P^{2d+1}\kappa\,\rho^{-(d+1)}.
$$

At $\kappa=L^{-\lceil u^{3/4}\rceil}$ this is rapid. Indeed for any
fixed real $K$, eventually $v\le2\sqrt u$ and $2(|K|+1)\le u^{1/4}$, so

$$
 (K+1)v\le\lceil u^{3/4}\rceil,\qquad
 (1+N)^J\rho^{-K}\kappa\le(1+N)^J\rho\longrightarrow0.
$$

[SeaInnerLimit](SeaInnerLimit.lean) proves the integrated result with
only $L>1$, $\theta>0$ and the prescribed $\rho$ at sufficiently large
depth. No geometric spacing hypothesis is needed here.

For the separate all-width bound, assume $a\le1$ and the paired reading
of each row is at most $P^2\rho$. Section 2 then gives

$$
 \mathbb E_m\|fD_m^{-1}\|^2\le aP^2+\frac{1+m}{a}P^2
 \le\frac{3P^2}{a}.
$$

The same estimate for $h$ gives the integrated one-line bound
$3(1-m)\kappa P^2$ by [SeaWindowPair](SeaWindowPair.lean).
Neither argument sets a same-chirality kernel term to zero or discards
a possible nonzero grouped low value.
