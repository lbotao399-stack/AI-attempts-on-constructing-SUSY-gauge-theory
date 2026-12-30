# Polynomial lower bounds in shrinking bands

Use the two original tagged measures of [Moments (1)](moments.md)
at the same fixed $s,d$. Use $x=x_N$, $q=a/x$, $m=a\rho$
and the tests at exponent $\zeta$ from [Probes](probes.md).
All powers have positive base $x$, tending to infinity.

## 1. Upper edge with all the probes at once

Take $v=q x^\gamma$ with $0<\zeta<\gamma$. Then with the
definition in [Trace (6)](trace.md) we can arrange, for either
$\nu_e$ or $\nu_o$,

$$
                   \int\delta\,d\nu
                         \le k x^{\zeta-\gamma+o(1)}.               \tag{1}
$$

Here the number of probes is part of the assertion.
We give the two input bounds explicitly. At their actual
retained level $t$ let $\widetilde B_t$ be the comparison
column called $T_t$ in the
[stopped moving calculation](../mass_gap_actual_slow_dense_profile_and_protected_noise_occurrence_20261230/D01/U08-1716-actual-stopped-moving-column-difference-local-mark-inverse-square-source-dec30.md).
Form $A,B$ from $F,G$ respectively, replacing $B_{t,N}$
by $\widetilde B_t$ in those rows only, and keeping all
numerical, clover, partner and mask coefficients.

First,

$$
       \|\widetilde B_t\|^2 \le q\,x^{\zeta+o(1)},\qquad
       \|A\|_{\rm HS}^2+\|B\|_{\rm HS}^2
                              \le k q\,x^{\zeta+o(1)}.              \tag{2}
$$

In [Values §2](../overlap_adjoint_20261205/CriticalHeights/values.md)
take the same upper comparison beginning at $u_*=\lceil N^\theta\rceil$.
The squared upper product norm there is at most
$C_J(a/a_{u_*})(x_{u_*}/x)^{1-\eta/2}$,
$\eta=1/(4J)$. For the prefix from $u_*$ to $t$ use the
cell and wave count of
[Interval §4](../overlap_adjoint_20261205/overlap_window_interval_dec28.md).
Starting at $t$ gives
$\|B_{t,u_*}\|^2\le C_J (a_{u_*}/a_t)(1+u_*)^p$.
Indeed the spacing factors in that count telescope to this
ratio and the sum of the wave upper bounds over the shorter
range is bounded by the same constant plus
$p\log(1+u_*)$, using the absolute step majorants there.
This argument takes no inverse of the omitted lower product.
The choice $\theta(p+1)\le\eta/2$ thus gives
$C_J(a/a_t)x^{-1+\eta}$, proving the first estimate.
Each test is a combination costing $x^{o(1)}$ by Probes §1.
The partner conversion commutes with the paired substitutions.
Sum the squared estimates over the $k$ rows at each end.
The analogous **uncompared** row norms are at most
$\sqrt a P_N$ each by the same raw prefix count through $N$.
Here and below $P_N$ denotes a fixed polynomial on this plateau.

Second,

$$
   a\int\big(\|(F-A)K\|_{\rm HS}^2+
                  \|(G-B)K^\dagger\|_{\rm HS}^2\big)\,d\nu
               \le L^{-u_*/4}\exp(C_J\log^2(1+N))\,\rho^{-C_J}.    \tag{3}
$$

Use the stopped estimate cited above, §§1–3 and (A), with
$j=t$ and the terminal prefix stop at the beginning of this
plateau. Its hypotheses allow $t$ up to a fixed multiple of
$\log x$ beyond that stop and $t<\lfloor u_*/2\rfloor$.
The true coordinate difference squared times the inverse is
paid by its single compulsory line at mass $m$. The
$L^{-u_*/4}$ price precedes evaluation at the moving stop.
Propagation of those two labels from there to the fixed
prefix, keeping their connected and separate terms, costs at
most $\exp(C_J\log^2(1+N))$ since the step costs are polynomial
and there are $O_J(\log x)$ steps. There are at most
polynomially many coordinates. This gives (3) first under
$\pi_m$. For the two measures in (1), the full fixed
roster bound is $P_N\rho^{-C}$ on each draw by the
rank of $B_s$, the raw norm and $\|K\|\le1/m$. The additional
odd division is at most $\rho^{-1}$ eventually. All these
factors are included in (3), along with the test coefficients.
Use normality of $K$ on the right. Since $|\log\rho|=O_J(\sqrt{u_*})$,
(3) beats every fixed power of $N$ and every fixed inverse
power of $\rho$.

Equation (2) bounds the first term of Trace (6) by
$k x^{\zeta-\gamma+o(1)}$ on every draw. The total masses
are $x^{o(1)}$. For each error term use (3) and the raw
or compared Frobenius bound on its other end, followed by
Cauchy–Schwarz. This proves (1). In particular we have not
summed a separate upper error over $k^2$ ordered pairs.

## 2. The two lower edges

Set

$$
 u_e=q x^\delta,\qquad u_o=m x^\kappa,\qquad
    \delta<\zeta,\quad \kappa<2\zeta .
$$

The two lower heights and $v$ are in $(0,1/2)$ eventually,
with $u_e,u_o<v$. For $b=e,o$, let
$E_b=\mathbf1_{[u_b^2,v^2)}(D^\dagger D)$ and
$M_b=F E_b K G^\dagger$. This is the original
unconditioned two-ended matrix on the band, common to
all old tags of its parity on a given history.
Let $A_b(r)$ be the event that $M_b$ admits a rank-$r$
or lower approximation in the sense of Trace (4), with
the ordinary vacuum center $\mu$ of Probes (2).
In particular

$$
               \{\operatorname{rank}E_b\le r\}\subset A_b(r).      \tag{4}
$$

The event is Borel. The whole spectral projections are
Borel with the stated endpoint convention by
[ObserverBorel](../overlap_adjoint_20261205/ObserverRank/ObserverBorel.lean).
All rows at this finite cutoff are Borel. In a finite
matrix space the set of rank at most $r$ is closed by
minors, distance in trace norm to that nonempty set is
continuous, and its infimum is attained by restricting
to a bounded closed ball. Thus one needs no measurable
singular vectors of the best approximation. The formal
inequality also works under the weaker hypothesis on any
measurable subevent admitting the approximation almost
everywhere.

Let $r\le x^\sigma$ with $0\le\sigma<4\zeta$. Then

$$
 \begin{aligned}
   \nu_e(A_e(r))&\le
       x^{\max(\sigma-4\zeta,\ \zeta-\gamma,\ \delta-\zeta)+o(1)},\\
   \nu_o(A_o(r))&\le
       x^{\max(\sigma-4\zeta,\ \zeta-\gamma,\ 2\kappa-4\zeta)+o(1)} .
 \end{aligned}                                                       \tag{5}
$$

Indeed in the first case apply the second price in Trace (5).
Divide by $|\mu|^2/16$. By [Moments (2)](moments.md) and
Trace (7), the variance and complete reading terms cost
$(1+2h+r)x^{4\zeta+o(1)}/k^2$. The upper error costs (1)
divided by order $k$. The lower error costs at most

$$
  \frac{C u_e}{k}\frac{x\rho}{m}x^{3\zeta+o(1)}
                   = x^{\delta-\zeta+o(1)}
$$

by Probes (1). No derivative of an odd conditional
inverse has been used. On the odd measure take instead
the first price of Trace (5) with $j=2x^\kappa$.
The additional term costs $j^2 x^{4\zeta+o(1)}/k^2$.
This proves (5) after summation over the finitely many
old subsets. It works directly on their joint measure
with the padded common row count $h$.

[Events](Events.lean) gives the two original rank inequalities
and [Rates](Rates.lean) gives the finite power estimates with
an explicit slack in (1), the moments, the rank budget and
the probe count. For example on the odd side take a positive
saving strictly less than
$\min(4\zeta-\sigma,\gamma-\zeta,4\zeta-2\kappa)$
and a sufficiently small positive slack. The resulting
constant times that inverse power tends to zero.

## 3. Consequences and common selection

For a fixed $0<\gamma<1$ the two bands are below the
physical height $v/a=x^{-1+\gamma}\to0$. The even band
can start at any exponent $\delta<\gamma$. The odd band
can start at $m x^\kappa$ for any $\kappa<2\gamma$,
including positive $\kappa$. For each $\sigma<4\gamma$,
$\sigma\ge0$, take $\zeta$ sufficiently close to $\gamma$
from below. Equations (4)–(5) show that under the respective
measure the event of original rank at most $x^\sigma$
has mass tending to zero with a power saving. The even
bound applies in particular under $\pi_m$ by the empty
old subset. A rank-$r$ observer misses at least $j$
independent vectors from this band whenever its dimension
is at least $r+j$, simultaneously for every observer
of that rank. This is the finite-dimensional kernel
bound [Capacity](../mass_gap_u07_complete_source_rank_20261229/Capacity.lean).
The missed vectors have Rayleigh quotient for
$D^\dagger D/a^2$ strictly less than $x^{-2+2\gamma}$.
There is no full-space low Gram bound at a fixed rank.
The stronger statement on $M_b$ also excludes a rank-$r$
reconstruction on these particular pairs with trace-norm
error at most $|\mu|/2$, regardless of who chooses it.

All estimates are at fixed physical period before any
local period selection. Use the choices of
[Selection §3](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md)
including the original reference, the true bare equalities,
and the unchanged delayed start for physical operators.
The auxiliary probes here are finite additional readings
for the proof, with no change to that start or the fitted
operators. At step $J$ include the first $J$ periods, old
stops and rational tuples $(\gamma,\delta,\kappa,\zeta,\sigma)$
with the strict margins above. The pre-ratio constants for
the fixed degrees in Probes §2 can be made at most $L^{\eta_J}$
by the ratio choice of Common, also retaining the requirement
in Values §2. Choose the comparison power and the initial
prefix, then increase the candidate depth until the stated
per-input factors and fixed constants fit the subpower
budget and the rapid errors after all named costs fit
$x^{-J}$. For fixed $J$, growing $l,t$ are determined by
the candidate itself. Equations (1)–(3) of Probes, (7)
of Moments and (2)–(3) above justify taking this late
candidate without fixing those two test levels first.
As $J$ increases the loss $O(\eta_J)$ tends to zero.
One may use an expanding finite list with all its constants
and small powers at cost $x^{o(1)}$ by increasing the
onsets and decreasing $\eta_J$ further when needed.

For the **native rank** conclusion at arbitrary real
exponents sandwich by strictly narrower rational bands
and larger rational rank powers. Inclusion is in the
correct direction since enlarging a whole spectral band
only increases rank. For the **test matrix** conclusion
one may keep the named rational tuples or prescribe any
countable list before selection. No monotonicity of the
test matrix under enlarging a band is assumed.

The conclusions leave the mass of a particular odd
sector free to tend to zero. They give a lower estimate
on the number of contributing modes, with no upper
density estimate, lower bound on each individual
singular reading, or Hamiltonian spectrum assertion.
