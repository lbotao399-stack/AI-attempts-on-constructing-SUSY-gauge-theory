# Physical source matching through the uncut Gram

Use the actual $B_{t,N}$, $P_t$, $Q_t$, $h$, $E$ and event
$\mathcal G$ of [Angle](angle.md). The physical start and the
terminal plateau stop are below $t$. All products below are on
one draw. We give a common map without using sharp projectors
to form any test row. It fixes every earlier retained row,
and gives a quantitative comparison on all other ordinary rows.
Spectral calculus gives $\|A\|\le1$ even
when $H+h^2$ has small eigenvalues. The compression $QAQ$ on
$\operatorname{ran}Q$ has the uniform bound below on $\mathcal G$.
The uncut Gram normalization allows rank loss without a
uniform lower bound on its positive eigenvalues.

## 1. A single reading rule

Write $H=D^\dagger D$, $Q=1-P_t$ in this section only, and use
the positive contraction
$$
                         A=H(H+h^2)^{-1}.
$$
On $\mathcal G$ and for $\varepsilon\le1/2$, [Angle (6)](angle.md)
gives
$$
 QAQ\ge \tfrac12 Q(1-E)Q\ge(1-\varepsilon)Q/2\ge Q/4.
$$
Take its inverse on the range of $Q$, extended by zero on
the orthogonal complement. On $\mathcal G$ use the row action
$$
                 T(f)=f-fQ(QAQ)^{-1}QA.                             \tag{1}
$$
On $\mathcal G^c$ use $T(f)=fP_t$. At fixed history the action
is linear. These formulas are Borel by finite Hermitian
calculus with the stated inverse conventions, and intertwine
the two chiralities separately and the paired spin reality,
since $H$ and the Gram projection do. Gauge rotations act
on input and output frames as in the original product.

Direct multiplication gives $T(f)Q=0$ and $\|T(f)\|\le5\|f\|$.
For every earlier retained stage $l\le t$, including the original
physical start and the terminal stop, one has exactly
$$
 \begin{aligned}
 B_{l,N}&=B_{l,t}B_{t,N}
       =B_{l,t}(B_{t,N}B_{t,N}^\dagger)^{1/2}Q_t,\\
 f&=fP_t=T(f) \qquad(f\text{ a row of }B_{l,N}).
 \end{aligned}                                                     \tag{2}
$$
This is the [same-history product](../../mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/U13/U13-actual-moving-observer-fixed-physical-source-chain-registration-dec30.md)
with the actual lower matrix, all signs, weights and waves.
A measured row need not obey $f=fP_t$. Its new reading is
$(T(f)Q_t^\dagger) Q_t$ with
$\|T(f)Q_t^\dagger\|\le5\|f\|$. In particular no inverse of
a small positive Gram eigenvalue is charged to that coefficient.
For each original height $c$, the compressed covariance for
two such readings is
$$
 (T(f)Q_t^\dagger)
   \left[ Q_t E_c K_m C^{-1} Q_t^T \right]
                           (T(g)Q_t^\dagger)^T .
$$
This equals $T(f) E_c K_m C^{-1}T(g)^T$. Insert the physical
factor $1-m$ once, or use the corresponding unit entry as
prescribed. Keep the height split at the **original** $E_c$
even when the compressed blocks are singular. This identity
does not move a projection through a spectral cut.

## 2. Cost at independently specified heights

On $\mathcal G$ the omitted row obeys
$$
 \begin{aligned}
 \|(f-T(f))K_m\|&\le4\|f\|\,\|A K_m\|\le 2\|f\|/h,\\
 \|(f-T(f))D_m^{-1}\|&\le 2\|f\|/h .
 \end{aligned}                                                     \tag{3}
$$
Indeed $d_c^2=c^2+m^2(1-c^2)\ge c^2$. For either inverse
multiplier the price of $A$ times its norm is zero at the
kernel and otherwise at most
$$
                  \frac{c^2}{(c^2+h^2)d_c}
                 \le\frac{c}{c^2+h^2}\le\frac1{2h}.
$$
This uses the kinetic estimate via the uniform inverse in (1).
The replacement also fixes every row on the original kernel
on this event.

For a centered line use
[Source (4)](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md).
The sum of absolute errors over **all** heights, with both ends
changed and the physical factor included, is at most
$$
                         12\|f\|\,\|g\|/h .                         \tag{4}
$$
In fact telescope one end at a time, using skew symmetry in
the second term and (3) followed by Parseval and Cauchy–Schwarz.
The unchanged other end costs $\|g\|$ and the already changed
one at most $5\|f\|$. The same estimate holds for a raw line.
For a separately marked unit use $\|f-T(f)\|\le4\|f\|$ on
$\mathcal G$ and cost at most $24\|f\|\|g\|$. On every draw,
both original and new absolute sums are bounded by
$25\|f\|\|g\|/m$ per line, including a raw line. Any
fixed additional bounded masks can be applied after these
estimates.

In particular take every ordinary retained or measured row
of [Sharp §§1–3](../../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md),
with the row bound $\sqrt a P_N$ of
[Columns (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/columns.md)
and [Paths (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/paths.md).
In these units (4) costs $P_N a^{1/512}$ on $\mathcal G$.
Every other line costs at most $P_N/\rho$.
Moreover a line restricted to $c>h$ costs at most
$P_N a^{1/512}$ **on every draw** even without taking a
difference. One such line pays for arbitrary subdivisions of
every other line at any fixed degree.

## 3. Weights of the exceptional event and the full coefficient

Use [PositiveHistory §§1–2](../PositiveHistory/finite.md)
and Sharp §1 with all ordinary occurrences distinct until the
last extraction. Write $Y(b)$ for the actual coefficient in a
joint cell $b$ with its one $p_m$ removed, so the expectation
uses $\mathbb P_m$. Use $\widetilde Y(b)$ for the same expression
using (1)–(2) on the designated ordinary spectral slots.
Leave exact equation incidences, shared births, prescribed
unmarked contacts and local operator subtractions alone.
Keep the two terms of a centered and unit split in their
original order. There is no new determinant in these readings.

For a fixed matching the independent sums factor after
majorization, with at most one changed pair in each summand
of the telescope. This bound still applies if the mask couples
all heights or uses the draw and the matching. Products with
the exact incident entries, including $F_{\rm eq}C^{-1}B^T$,
cost only $P_N$ by Paths §§2–3 and Sharp §1.
With $K$ fixed by the degree, this gives
$$
 \begin{aligned}
 \sum_{\substack{b\\\mathrm{joint\ cells}}}
      (|Y(b)|+|\widetilde Y(b)|)&\le P_N\rho^{-K},\\
 \mathbb E_m\!\left[\mathbf1_{\mathcal G^c}
      \sum_{\substack{b\\\mathrm{joint\ cells}}}
         (|Y(b)|+|\widetilde Y(b)|)\right]&\le P_N\rho^{-K}a^{1/128},\\
 \mathbb E_m\sum_{\substack{b\\\mathrm{joint\ cells}}}
                  |Y(b)-\widetilde Y(b)|
          &\le P_N\rho^{-K}(a^{1/512}+a^{1/128}).
 \end{aligned}                                                     \tag{5}
$$
The second line uses [History (3)](history.md). These bounds
sum over all matchings with their original signs inside the
cell. They apply coordinatewise and hence to the whole retained
exterior vector by summing its fixed number of coordinates
at $s$, with the fixed prefix to the desired observation.
No statement of bounded dimension or uniformly bounded exterior
cost at the moving stage $t$ is used. The coefficient costs of
the full physical operator expansion at a fixed physical start
are bounded as in Sharp §3, so (5) includes the same fixed
patterns, both signs, contacts and repeated positions.
It applies as well to an uncut remainder by summing its finitely
many matching types. The second line controls the original
absolute weight of failure of the kinetic bound, without
conditioning on a particular low mode or dividing by a
massless Pfaffian.

For clarity, $P_N\rho^{-K}a^{1/1024}\to0$ for every fixed $K$
on a plateau by [Start (2)](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
Thus the last two lines tend to zero even with the full
unrestricted absolute sum on the exception. The first line
need not be uniformly bounded. In particular (5) does not
supply a constant bound on the absolute value **inside**
the critical interval.

## 4. The common selection

Use the same sequence choices and timing as
[Selection §§2–3](../../mass_gap_d01_vanishing_sea_mass_20261229/selection.md)
and [Limits §§1–2](../../mass_gap_d01_common_residual_trajectory_20261229/limits.md).
The additional ratio requirements in [Tilt §3](tilt.md) and
[History §1](history.md) use constants before $L$.
After choosing the plateau parameters and freezing the lower
prefix through $s$, all mass, observation, period and test
budgets then in use are finite. Increase the candidate onset
so that $s<t$, the last $N-t$ steps are constant, (6)–(7)
of Angle hold on $\mathcal G$, the output fraction is at most
$y^{-3\gamma}$, $\mathbb P_m(\mathcal G^c)\le a^{1/256}$ and
the last two lines of (5) are at most $a^{1/1024}$ on the
basis lists then imposed. Include the same bound on the
part with a required height $c>h$. Take these finitely many
requirements together with the prior onsets **before**
selecting the common cutoff. For the later delayed physical
start, at each of its fixed values include the finite
coefficient costs at the next onset, for example retaining
$a^{1/2048}$ after summing them. The stage $t$ of History
is already determined by the candidate and stays above this
start. All estimates are uniform in the sharp partitions.
Take the fixed-period cutoff limit first, then the prescribed
local period limit. No period-uniform lower bound on the
original finite-volume partition function is assumed.
