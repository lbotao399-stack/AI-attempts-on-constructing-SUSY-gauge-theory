# Rank in a shrinking regular interval

Use the [fixed-period hypotheses](README.md) and the
[retained probes](readings.md). The fine spacing is $a=a_N$,
$D$ the original massless overlap and $D_m=D+m(1-D)$ at
$m=a\rho>0$. Expectations $\mathbb E_m$ use the positive
normalized measure with **one** $p_m=\operatorname{Pf}(CD_m)$
on the full gauge and auxiliary history. Each expectation
$L_m$ of a list of rows refers to the centered reading of
[Readings §4](readings.md).

## 1. Four slots with their charge partners

Use [Source (1)–(4)](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md).
Write $K_m=(1-D)D_m^{-1}$ and, for the two rows $f,g$, put
$$
 A(f,g)=(1-m)f K_m C^{-1}g^T,\qquad
 P(f)=m(1-m)\|fK_m\|^2.
$$
The first is the physical centered pair divided by the vacuum
on that draw. Denote by $W(f,g,h,l)$ the Pfaffian of the four
rows with entries $A$, in this order. In particular
$L_m(f,g,h,l)=\mathbb E_m W(f,g,h,l)$. For
$f'=\bar f J_{\rm spin}$ the partner of $f$ one has
$$
 A(f',g')=\overline{A(f,g)},\qquad
 A(f',g)=-\overline{A(f,g')}.
$$
Indeed in the paired frame of [Words §1](../overlap_occupied_words_dec24.md)
the real skew matrix $J_{\rm spin}$ squares to $-1$, commutes
with $\Gamma$ and carries the conjugate of $D$ to $D$.
It therefore carries the conjugate of $K_m C^{-1}$ to that
matrix too. Apply this twice and use $g''=-g$.
For rows of the same chirality $\sigma$, use
$C^{-1}(g')^T=\sigma g^\dagger$,
$K_m^\dagger=\Gamma K_m\Gamma$ and
$\operatorname{Re} K_m=mK_m K_m^\dagger$ to get
$$
 A(f,g')=\sigma m(1-m)(fK_m)(gK_m)^\dagger,\qquad
 |A(f,g')|^2\le P(f)P(g).
$$

Use the negative rows $f_i$ and positive rows $g_j$ of Readings.
Write $Z_{ij}=A(f_i,g_j)$ and $Y_{ij}=A(f_i,g_j')$.
The charge signs in the complete reading give
$$
 \begin{aligned}
 P_{ij}&=-W(f_i,f_i',g_j,g_j')\\
 &=P(f_i)P(g_j)+|Z_{ij}|^2+|Y_{ij}|^2,\\
 W_{ij}&=W(f_i,g_i,f_j',g_j')\\
 &=Z_{ii}\overline{Z_{jj}}
     -A(f_i,f_j')A(g_i,g_j')+Y_{ij}\overline{Y_{ji}}.
 \end{aligned}                                                       \tag{1}
$$
Here the Pfaffian in upper-triangle order $12,13,14,23,24,34$
is $a_{12}a_{34}-a_{13}a_{24}+a_{14}a_{23}$.
The two cross terms in the last line obey
$$
 \begin{aligned}
 2|A(f_i,f_j')A(g_i,g_j')|
     &\le P(f_i)P(g_j)+P(f_j)P(g_i),\\
 2|Y_{ij}\overline{Y_{ji}}|&\le |Y_{ij}|^2+|Y_{ji}|^2 .
 \end{aligned}
$$
Hence $2|W_{ij}-Z_{ii}\overline{Z_{jj}}|\le P_{ij}+P_{ji}$.
These identities are for the centered four slots. In $Z_{ij}$
itself the raw unit contact vanishes by opposite chiralities.
Thus $Z_{ij}=f_i D_m^{-1} C^{-1}g_j^T$ **without** a factor
missing from the raw reading.

Write $S=\sum_{\substack{i\\\mathrm{centers}}}Z_{ii}$,
$\mu=\mathbb E_m S$ and
$H=\sum_{\substack{i,j\\\mathrm{centers}}}|Z_{ij}|^2$.
The letter $H$ in this calculation denotes a scalar cost.
Summing (1) on the same draw and taking expectations yields
$$
 \begin{aligned}
 \mathbb E_m H
   &\le \sum_{\substack{i,j\\\mathrm{centers}}}\mathbb E_m P_{ij},\\
 \mathbb E_m |S-\mu|^2
   &\le\left|\mathbb E_m\sum_{\substack{i,j\\\mathrm{centers}}} W_{ij}
                                      -|\mu|^2\right|
           +\sum_{\substack{i,j\\\mathrm{centers}}}\mathbb E_m P_{ij}.
 \end{aligned}                                                       \tag{2}
$$
By the partner relation,
$L_m(f_j',g_j')=\overline{L_m(f_j,g_j)}$. Each right side
is bounded by $C_d p_q^C x_q^C M^C V_t$ by Readings (6), and
$|\mu|\ge 2k/\pi^4$. The estimate on the quadratic cost used
the **signed linear coefficient** of the complete word. There
was no comparison of squared sharp masks or of two independent
gauge histories.

## 2. A rank test with an error in first moment

For a spectral projection $E$ of $D^\dagger D$ let
$$
 Z^E_{ij}=f_i E D_m^{-1} C^{-1}g_j^T,\quad
 R=\sum_{\substack{j\\\mathrm{columns}}}\|(Z-Z^E)_{\cdot j}\|_2,\quad
 D_0=\sum_{\substack{j\\\mathrm{centers}}}|Z_{jj}|.
$$
Use the counting inner product on the $k$ outputs.
Project by $\Pi$ onto the image of $\operatorname{ran}E$ under
the map $x\mapsto(f_i x)_i$. Every column of $Z^E$ belongs to
this image. For the coordinate vectors $e_j$,
$$
 \begin{aligned}
 |Z_{jj}|
 &\le \|\Pi e_j\|\,\|Z_{\cdot j}\|+
             \|(Z-Z^E)_{\cdot j}\|,\\
 \sum_{\substack{j\\\mathrm{outputs}}}\|\Pi e_j\|^2
 &=\operatorname{rank}\Pi\le \min(k,\operatorname{rank}E).
 \end{aligned}
$$
In the first line use $(1-\Pi)Z_{\cdot j}=(1-\Pi)(Z-Z^E)_{\cdot j}$.
Consequently for every $u\ge0$,
$$
             2u(D_0-R)\le H+u^2\min(k,\operatorname{rank}E).        \tag{3}
$$
In particular if $b>0$ is a lower bound for
$\mathbb E_m(D_0-R)$ and $h>0$ an upper bound for
$\mathbb E_m H$, choosing $u=h/b$ after integration gives
$\mathbb P_m(\operatorname{rank}E>r)\ge(b^2/h-r)/(k-r)$ when
$r<k$. This uses no covariance estimate.

For the stronger statement, on $\{\operatorname{rank}E\le r\}$
take $u=|\mu|/(2(r+1))$ in (3). Then
$$
 \begin{aligned}
 |\mu|(D_0-R)&\le(r+1)H+|\mu|^2/4,\\
 |\mu|^2&\le |\mu|D_0+|\mu||S-\mu|
      \le |\mu|D_0+|\mu|^2/4+|S-\mu|^2.
 \end{aligned}
$$
Combine, multiply by the event indicator and enlarge the
nonnegative terms to the full space. This proves
$$
 \frac{|\mu|^2}2\mathbb P_m(\operatorname{rank}E\le r)
 \le \mathbb E_m|S-\mu|^2+(r+1)\mathbb E_m H+|\mu|\mathbb E_m R .       \tag{4}
$$

## 3. The regular band

For $0<\epsilon<1$ take
$$
 E=\mathbf1_{[(a x_N^{-1-\epsilon})^2,\,(a x_N^{-1+\epsilon})^2)}
                                     (D^\dagger D).                  \tag{5}
$$
At fixed $q,t,d$ all $2k$ rows are bounded combinations of the
finite retained roster. Their coefficients may depend on the draw.
When the frozen plateau stop $s$ is finer than $t$, write
$B_{t,N}=B_{t,s} B_{s,N}$ before using the one-row estimates.
Expand the finitely many coordinates of $B_{s,N}$ with the
bounded prefix factors, absorbing this fixed-plateau cost at
the common onset as in [Readings §4](readings.md).
The projections are on whole heights $c$, the singular values of
$D$, with both endpoints taken exactly. For the lower tail apply
[Response (1),(6)](../CriticalHeights/response.md) at
$A=\beta_N x_N^{-1-\epsilon}$. The absolute sum of the deleted
entries of a given opposite pair below the band has expectation
at most $C_{q,t,d,J} x_N^{-\epsilon}$ by $\beta_N\le C x_N$.
This includes the original kernel, whose opposite entry vanishes.

For the upper tail use [Values (4)](../CriticalHeights/values.md),
with terminal index $J$ and $\eta=1/(4J)$. Replace the retained
columns by their comparison columns by
[Physical (4)](../PositiveHistory/physical.md) at degree two.
The total absolute error is rapid. For $c\ge a x_N^{-1+\epsilon}$
the inverse has norm at most $x_N^{1-\epsilon}/a$ on that
height, since $d_c^2=c^2+m^2(1-c^2)\ge c^2$.
Orthogonality on both ends and the squared comparison-row bound
$C a x_N^{-1+\eta}$ give an absolute sum at most
$C_{q,t,d,J}x_N^{\eta-\epsilon}$, including equality at the cut.
Since the column norm is at most its absolute sum,
$$
 \mathbb E_m R \le k^2 C_{q,t,d,J}
       (x_N^{-\epsilon}+x_N^{\eta-\epsilon})+\text{rapid error}
       \longrightarrow0 .                                         \tag{6}
$$
Use the common permitted choices of Values §§2,4 and
[Selection §3](../../mass_gap_d01_vanishing_sea_mass_20261229/selection.md).
At step $J$ include the first $J$ fixed periods and observing levels,
with their finite basis pairs, and the first $J$ positive rational
exponents below one. Take the onsets after the estimates hold
with constants absorbed by $x_N^{1/J}$ and rapid errors below
$x_N^{-J}$. Each fixed finite linear combination then has (6).
The powers in this estimate use the terminal index, distinct
from the earlier index in the interior $q$ window. The rule is
independent of $r$ and of future rosters. Smaller rational
$\epsilon$ give the result for every real $0<\epsilon<1$
by inclusion. With any fixed upper height $a\delta$, $\delta>0$,
one can also use [Sharp (4)–(5)](../../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md).

At fixed cutoff all rows, inverses on the positive law and
observables are bounded and measurable. One can order the
eigenvalues, split by their equalities and use the full spectral
projections on each stratum as in Physical §1.
[ObserverBorel](ObserverBorel.lean) checks the rank event directly:
an orthonormal family of $p>r$ eigenvectors is a witness, with
a nonnegative multiplier times the strict upper slack equal to
one for each vector. The closed finite-dimensional witness set
has a sigma-compact projection. No measurable basis is needed.

## 4. The cutoff limit

For every fixed rank cap $r$ and every sufficiently large
interior $q$, (2),(4),(6) give
$$
 \begin{aligned}
 \limsup_N\mathbb P_m(\operatorname{rank}E\le r)
 &\le C_d(r+2)\frac{p_q^C x_q^C M^C V_t}{k^2}\\
 &\le C_d(r+2)\frac{p_q^C x_q^C M^{C+4}}{V_q}.
 \end{aligned}
$$
The left side does not depend on $q$. The right side tends to
zero by the logarithmic bounds in Readings §1.
This proves
$$
             \lim_N\mathbb P_m(\operatorname{rank}E>r)=1 .           \tag{7}
$$
The test level has been chosen **before** taking each cutoff
limit. No estimate uniform in a moving retained level was used.

Let $B$ be any linear observer with at most $r$ complex outputs,
possibly chosen on the draw. Its uncut Gram normalization is
$Q=(BB^\dagger)^{+1/2}B$, using the positive square root of the
Moore–Penrose inverse. On the event in (7) the restriction of
$B$ to the band has a nonzero kernel. Every nonzero $v$ there
satisfies
$$
 Qv=0,\qquad x_N^{-2-2\epsilon}\|v\|^2
 \le a^{-2}\|Dv\|^2 < x_N^{-2+2\epsilon}\|v\|^2 .
$$
One and the same event works for **all** such observers. Taking
the cap $r+j-1$ in (7) gives at least $j$ independent missed
directions for the original cap $r$. At a fixed level $\sigma$
one can take $r=12 V_\sigma$ for the actual $B_{\sigma,N}$.
The range of the original low projection below any fixed physical
$b>0$ contains the band eventually. Its compression of
$Q^\dagger Q$ therefore has a zero eigenvalue.
The same vector contradicts
[Sprint07 HiddenGap](../../mass_gap_physical_observer_and_spectral_boundary_20261229/XuGap/Sprint07ActualWindow.lean)
for the regular lower cutoff in (5) and any fixed positive upper
kinetic threshold in physical units.

The conclusion holds under every uniformly integrable nonnegative
source weight on this law in the following sense. If $F_N$ is
such a weight, truncating it at a fixed height and using (7) gives
$\mathbb E_m[F_N;\operatorname{rank}E\le r]\to0$.
In particular each fixed opposite retained entry has a uniformly
bounded second moment by (1) and
[Analytic (5)](../../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
on its two complete lines, pushed to its own fixed level as in
[Readings §4](readings.md). First use coordinate rows. At zero
mass the normalized complete reading is bounded by the fixed-level
total output estimate of [Variation §4](../overlap_joint_schedule_variation_dec26.md)
at that level, independently of the finer stop. Bounded multipliers and finite sums
preserve this conclusion. It applies to the absolute weight of
one fixed nonzero probe in (1) of Readings, even if the observing
stage is chosen **after** that probe. Hence the exceptional event
cannot have vanishing weight for that probe, even with an
arbitrarily fine but fixed observer. The proof does not assume
uniform integrability for every saturated or spectrally cut word.
