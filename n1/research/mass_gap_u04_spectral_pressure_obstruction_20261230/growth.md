# Many low modes under the same law, including zero mass

This is the analytic input to the [pressure](pressure.md)
and [row](rows.md) applications. It uses the hypotheses of
[Start §§1–3](../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
and [ObserverRank](../overlap_adjoint_20261205/ObserverRank/README.md).
These include the cited
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
at PDF blob `693327be07b624cd7c98344da10f6c6bab533fbb`,
§§7–16, 48 and 118–127 under the stated adjoint hypotheses,
the uncut massless reference, actual marked integration,
the chirality and index input, and the fitted step and window
bounds. We use the same
[delayed trajectory](../mass_gap_d01_common_residual_trajectory_20261229/limits.md)
and unchanged reference coupling. The rank assertion is
conditional on these analytic inputs.

## 1. Precise event

Use the full periodic adjoint $SU(2)$ link system with
one Majorana, trivial imposed center, angle zero, the original
Wilson factor with collar, even side $n$, and four AP spin
signs. Keep a selected period $d=na$ fixed. Write $a=a_N$,
$x=x_N$, $q=a/x$, $D$ for the original massless half-overlap,
$D_m=D+m(1-D)$, $p_m=\operatorname{Pf}(CD_m)$.
Let $\pi_m$ use the density $g_\beta p_m$ divided by its own
positive integral. The base on the full history pushes to
product Haar **before** multiplying by this density, by
[PositiveHistory §1](../overlap_adjoint_20261205/PositiveHistory/finite.md).
We write $\pi_m$ also for the link marginal.
Keep the fitted data fixed as $m=az$ varies,
$0\le z\le\rho$ on the candidate cutoff. On a terminal plateau
of ratio $L$ use $\rho=L^{-\lceil\sqrt{u_*}\rceil}$,
$u_*=\lceil N^\theta\rceil$, with $\theta>0$ as in
[Values §2](../overlap_adjoint_20261205/CriticalHeights/values.md).

On a common permitted selection, for $0<\zeta<\gamma$ and
$0\le\sigma<4\zeta$, set $v=q x^\gamma$. Then

$$
 \sup_{0\le z\le\rho}
 \pi_{az}\!\left(\operatorname{rank}_{\mathbb C}
    \mathbf 1_{[0,v^2)}(D^\dagger D)\le x^\sigma\right)
 \le x^{\max(\sigma-4\zeta,\,\zeta-\gamma)+o(1)} .                 \tag{1}
$$

In particular every $\sigma<4\gamma$ with $\sigma\ge0$
is allowed with a suitable $\zeta$. The event uses the whole
projection and includes the kernel. Under $\pi_0$ the kernel
is empty almost surely, since there the Pfaffian vanishes
on every singular background. The bound does not discard
the contribution of these backgrounds to the lifted integral.
Neither a general transfer of spectral events along a change
of cutoff, nor a comparison of normalized divided words at
singular links, follows from (1).

We give the proof with moving probes to quantify the growth.
For only qualitative divergence, the original fixed probes of
[Rank §4](../overlap_adjoint_20261205/ObserverRank/rank.md)
suffice. Use the same uniform extension in $z$ below and let
the fixed probe level increase **after** the upper limit in $N$.
At $m=a\rho$ even that extension is unnecessary for qualitative
divergence, by direct inclusion of the regular interval of Rank (7).

## 2. Placement and uncut moments

Work first at one terminal plateau $J$ with fixed initial
level $b$ and with $N$ increasing on that plateau. Write
$V_i=(d/a_i)^4$, $M_{i,j}=a_i/a_j$. For the second increasing
schedule of [Common §1](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md)
choose the first level $l\ge b$ with $a_l^{-1}\ge x^\zeta$.
Set $K_*=\lceil\sqrt{\log x_l}\rceil$, $j=l+2K_*$. Then
$l-b=O_J(\log x)$, $x_l\asymp_J\log x$, the interval
from $l-K_*$ through $j$ lies inside this plateau,
$M_{l,j}=L^{2K_*}=x^{o(1)}$, and $j<\lfloor u_*/2\rfloor$
eventually. Indeed $a_i^{-1}$ is geometric here and $x_i$
is affine in $i$. The overshoot at $l$ is at most $L$.

Use [Readings §§1–3](../overlap_adjoint_20261205/ObserverRank/readings.md)
at $l,j$ in place of its $q,t$. In particular take its
integral-one smear and reflection, the same free comparison
factor per test and raw masked clover with a single centered
slot at $j$. Pack the disjoint balls of radius $a_l$ inside
the fixed period. Denote the two rows at each center by
$f_i,g_i$ of respective chirality $-,+$ and their partners by
$f_i',g_i'$ using $w'=\bar w J_{\rm spin}$. The coefficient
arrays multiplying $B_{j,N}$ are evaluated on the retained
data. The $4k$ distinct odd letters start as a **linear**
exponent on the same input. All coincidences use the original
left action. There is no additional subtraction between two
test labels. Thus

$$
 k\asymp_d V_l=x^{4\zeta+o(1)},\qquad
 V_j=x^{4\zeta+o(1)},\qquad a_j^{-1}=x^{\zeta+o(1)}.              \tag{2}
$$

Write $p_l^{\rm err}=\exp(C(1+\log\log x_l)^3)$,
distinct from a Pfaffian. All the per-label costs
$(p_l^{\rm err})^C x_l^C M_{l,j}^C$ are subpowers of $x$.
This includes the number of sites of each stencil and
the numerical coefficient norms on the masked supports.
A site meets a bounded number of labels. In particular the
two coefficient matrices over the retained roster have
operator norms $x^{o(1)}$, by their absolute row and column
sums. Multiplication by the charge partner preserves the
same supports and estimates.

Use source order for the normalized linear readings $L_m$.
The absolute mean of the diagonal sum at $m=0$ is at least
$3k/\pi^4$. Here the uniformity in $l$ matters. In Readings §1
the comparison with the separated free entry bounds the error
at each center by the sum of

$$
 C_d p_l^{\rm err} M_{0,l}^{-29/10},\quad
 p_l^{\rm err}(M_{l,j}^{-1/40}+L^{-29K_*/10}+L^{-2K_*}),\quad
 (p_l^{\rm err})^{C K_*} x_l^{-1/2}.
$$

They vanish since $\log p_l^{\rm err}=o(K_*)$ and
$K_*\log p_l^{\rm err}=o(\log x_l)$ at a fixed plateau.
The estimates in [Window §1](../overlap_adjoint_20261205/overlap_current_comparison_window_dec26.md)
and [Pairs §§1–3](../overlap_adjoint_20261205/overlap_current_comparison_pairs_dec26.md)
are interval estimates with the actual finer integration.
Both margins, the fixed-period geometry onset and the upper
margin through $N$ hold here. No pointwise convergence in $N$
with an unknown dependence on $l$ is used.

For the complete and interlaced degree-four sums, the
per-root induction of Readings (3)–(4) bounds each degree
$h=1,\ldots,4$ at $i\le j$ by
$x^{o(1)}M_{i,j}^{3h/4}$. In particular the sum of
scalar births is bounded by
$x^{o(1)}V_j\sum_{i<j} M_{i,j}^{3h/4-4}$.
The exponent is at most $-1$. Keep the label-set sum
inside each rooted norm. At the fixed terminal level the
logarithm uses a bounded number of products at each degree.
The crossed products use a single pair maximum times the
absolute pair sum in Readings (2). The complete word
has no disconnected same-chirality pair at zero mass
by charge two modulo four. The interlaced word retains
the product of its two diagonal means. This is exactly
[Readings (5)](../overlap_adjoint_20261205/ObserverRank/readings.md),
with cost $x^{4\zeta+o(1)}$.

## 3. Rank price before removing the mass

Let $0<z\le\rho$. The
[transfer proof](transfer.md) shows that these **uncut**
moments change by rapid errors uniformly on this interval.
The factors $\sqrt{1-m}$ for centered slots are included.
Now put

$$
 Z_{ih}=f_iD_m^{-1} C^{-1}g_h^T,\quad
 S=\operatorname{tr}Z,\quad \mu=\mathbb E_m S,\quad
 H=\|Z\|_{\rm HS}^2 .
$$

The raw unit contact of opposite chiralities is zero.
For $A(f,g)=(1-m)f(1-D)D_m^{-1} C^{-1}g^T$ write $W$
for the four-row Pfaffian of $A$. By
[Rank (1)–(2)](../overlap_adjoint_20261205/ObserverRank/rank.md),
$-W(f_i,f_i',g_h,g_h')$ dominates $|Z_{ih}|^2$ and
the absolute error of
$W(f_i,g_i,f_h',g_h')$ from $Z_{ii}\overline{Z_{hh}}$
is bounded by half the two corresponding complete words
with their positive signs. Consequently

$$
 |\mu|\ge 2k/\pi^4,\qquad
 \mathbb E_m|S-\mu|^2+\mathbb E_m H\le x^{4\zeta+o(1)}.            \tag{3}
$$

In particular this uses linear readings of **one** history.
A product of two independently sampled gauge histories
would give no such second moment.

Let $E=\mathbf 1_{[0,v^2)}(D^\dagger D)$. Write $Z^E$
for $Z$ with $E$ on the left of $D_m^{-1}$ and let
$R=\sum_h\|(Z-Z^E)_{\cdot h}\|_2$. By
[Transfer §3](transfer.md) we have
$\mathbb E_m R\le k x^{\zeta-\gamma+o(1)}$.
Project onto the span of the columns of $Z^E$. If the
rank of $E$ is at most $r$, the diagonal entries obey
$\sum_i |Z_{ii}|\le\sqrt{r H}+R$ by Cauchy–Schwarz.
Using $|\mu|\le |S-\mu|+\sum_i |Z_{ii}|$ gives
[Rank (4)](../overlap_adjoint_20261205/ObserverRank/rank.md),

$$
 \tfrac12|\mu|^2 \pi_m(\operatorname{rank}E\le r)
 \le \mathbb E_m |S-\mu|^2+(r+1)\mathbb E_m H+|\mu|\mathbb E_m R.
$$

Take $r=\lfloor x^\sigma\rfloor$ and use (2)–(3).
This proves the asserted bound uniformly for positive $z$.
There is only an upper deletion, so no small-$z$ lower
spectral inverse estimate enters this proof.

## 4. The zero-mass endpoint and selection

At **each fixed** $N$, the event in (1) depends only
on the original links. It is Borel by
[ObserverBorel](../overlap_adjoint_20261205/ObserverRank/ObserverBorel.lean)
or by Borel functional calculus in this finite dimension.
Use [Vacuum](Vacuum.lean) and [Quota](Quota.lean).
The numerator on this event and the total vacuum are
continuous in $m$ through zero. For example multiply its
fixed indicator by $g_\beta|\operatorname{Pf}(CD_m)|$,
use the admitted extension and domination on the compact
mass interval at that $N$. The denominator is positive.
Pass the **same numerical bound** for all $0<z\le\rho$
to $z=0$ and only then increase $N$. This does not require
a rate of continuity depending on $N$.

Use [Selection §3](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md)
at the original reference fit. At step $J$ include the first
$J$ periods and positive rational exponent choices with the
strict margins above, allowing also $\sigma=0$. Use the ratio
and comparison power of Values §2 and the interior windows of
Common. With fixed prefix, constants and ratio, take a late
candidate so that (2)–(3), the displayed window errors and
the two uniform estimates of Transfer hold, paying fixed
factors and subpowers within $x^{O(1/J)}$ and rapid remainders
within $x^{-J}$. All estimates with the moving $l,j$ were
given at that candidate. Decrease the small loss in Values if
needed. The common delayed physical start is unchanged.
For arbitrary real exponents use stricter rational exponents
with arbitrarily small slack, increasing the rank cap and
decreasing the upper height. Equivalently take the upper
limit of the logarithmic bound divided by $\log x$. This
proves (1) and explains the $o(1)$ convention. We take the
cutoff limit at fixed $d$ before any period limit.
