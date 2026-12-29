# A short gain on the isolated coordinates, beside summed local rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

Use [Trajectory](trajectory.md), with the fixed ratio $l$ of
the original calculation, $y=x_n$ and
$t=\lfloor(\log_l\log y)/8\rfloor$ in
[Radius (1)](../overlap_adjoint_20261205/overlap_ap_radius_dec25.md).
The role of this $t$ is internal to the AP estimate.
All onsets below permit fixed $d$ first. Write $Q$ for a
polynomial in $1+y$ and $K_t=\exp(C(1+x_t+w_0)V_t)$.
Increasing either by any fixed powers is harmless.
In particular $K_t Q=a^{-o(1)}$, and $K_t\le y^\epsilon$
for any fixed $\epsilon>0$ after delay.

Use $T^m_{I,t}$ of [Source (5)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md), with
unscaled centered arguments, the full output vector at
$t$ and the bracket $[\,\cdot\,]_m$ of [Start](../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
One can also include the factor $(1-m)^{1/2}$ on each
centered argument. The estimates do not use a comparison
of the two microscopic probability densities.

## 1. The short distance needed here

Set $R=\lceil a^{-1/8}\rceil$, $H=\lceil a^{-1/20}\rceil$.
Take $b$ local odd rows of
[Hybrid §1](../overlap_adjoint_20261205/overlap_spectrum_hybrid_dec25.md), with the same
deterministic site envelopes $Q a^{5/2}$, and $j$ unscaled
coordinates at specified sites, counting repeated occurrences.
The local rows may be restricted to arbitrary deterministic
sets of sites. A designated collection $A$ of these $j$
coordinates is at distance at least $R$ from **every other**
specified coordinate. The summed local rows are not part of
this separation test. Put $k=b+j$. Then, for $1\le k\le a^{-10^{-6}}$,

$$
 [\,\|T^m_{I,t}\|\,]_m
 \le K_t [Q(1+k)^2]^k
                  a^{2b/5+|A|/10}.                                  \tag{1}
$$

The same estimate includes evaluation by the signed complete
row $\xi_t$ on the output at cost $2^{3V_t}$, absorbed in
$K_t$. This is much less gain than the site estimate at
mass zero at physical distances. The distinction matters.
An isolated bilinear can produce a scalar against the mass
even before it has joined another site.

**Positive reduction.** Use [Source (5)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
on the whole list and Cauchy on the bracket, retaining the
same $A$ designations on the two sublists. Each selected
coordinate in a positive factor requires **one** complete
line. Increase a single color to the sum over colors, which
is allowed even in the presence of the other complete pairs
by expanding on the same mass subsets. The row and its
partner in a local positive factor are two odd summed
directions. It suffices to pay $a^{4/5}$ per local pair
and $a^{1/5}$ per designated site in either factor. No
operator on a spectrally cut propagator is being differentiated.

## 2. The site estimate

Use [Local (1)](../overlap_adjoint_20261205/overlap_spectrum_local_dec25.md),
[Connected (2)–(3)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md),
[Hybrid (1)–(2)](../overlap_adjoint_20261205/overlap_spectrum_hybrid_dec25.md)
and the support records of
[Sites §§3–5](../overlap_adjoint_20261205/overlap_division_sites_dec24.md).
Adjoin the pure mass inputs of [Trajectory §2](trajectory.md).
They have per-anchor and hit bounds at most $Q\rho a l^r$
after $r$ steps, up to increasing $Q$. For the nonlinear
part this follows from the second-degree estimate there
and $a_{n-r}^1=a l^r$. Extract their numerical exponents
before evaluation. The other increments are majorized as
follows, with the radii included.

1. Give each local odd label radius $a^{-2/5}/(1+k)$.
   With no site marks, count the terms of positive local
   degree, including arbitrary mass spectators. Their
   per-anchor cost is bounded by
   $D_r=Q a^{21/10}l^{6r/5}$, and the cost with two or more
   local labels, including the scalar on the step, by
   $Q^3 a^{21/5}l^{12r/5}$. Indeed the raw bounds of
   Hybrid use the same bounded multipliers, and every
   additional input in a nonlinear term linear in a
   marked increment is a mass hit. The sum of these
   terms costs $\le Q'\rho$ times that increment by
   differentiating the geometric majorant, with $Q'$ a
   fixed polynomial. This is absorbed in the slack of
   the multiplier $l^{6/5}/2$ there. Forcing with two
   positive local degrees keeps its old quadratic bound
   up to a fixed factor. One odd direction with any
   number of masses cannot yield a scalar. Thus the
   total numerical cost and the sum over final roots
   are bounded, as in Hybrid, by a polynomial times
   $d^4 a^{1/5}$ and $V_t a^{9/10}$ respectively.
2. For a site use initial radius $1/(Q_0(1+k))$, with
   $Q_0$ a sufficiently large polynomial. On each
   **designated** label increase this after step $r$
   by the cumulative multiplier
   $l^{2\min(r,r_*)}$, where
   $r_*=\lfloor\log_l(a^{-1/10})\rfloor$.
   Thus the terminal multiplier is at least
   $l^{-2}a^{-1/5}$. Do not increase any other site
   radius. A step moving to these radii costs at most
   $l^2$ per incoming designated label. The following
   details justify using that statement when arbitrarily
   many labels are present.

For a term with just one site label the sum over anchors
has linear multiplier at most $C l^{-3}$, since the input
already uses the sum. The geometric derivative for the
other inputs costs at most $Q'(D_{r-1}+\rho a l^{r-1})$
after absorbing scale polynomials. The entire multiplier,
including the change of radius, is at most $1/2$, after
the original large fixed ratio and delays. The first step
uses the distinguished position of Local (1) and the
sum of initial radii $\le 1/Q_0$. There is no multiplier
$k$ in that sum. Thus the total cost of single-site
terms at their current radius is at most
$(Q'/Q_0)2^{-(r-1)}$.

Here is a convenient way to handle multiple sites **and**
the final radii on numerical terms. In the part containing
an isolated site and another site, at all steps up through
$r_*$ each isolated position has separation at least
$R/l^r$ in output units up to the fixed placement rounding.
Use the connected-support argument of
[Sites (6)](../overlap_adjoint_20261205/overlap_division_sites_dec24.md)
on the labels at the specified sites, ignoring the other
marks when choosing the separated balls.
In detail, in a connected cover joining those positions,
disjoint balls of radius $R/(4l^r)$ at the isolated
positions each require a path to the boundary of their
ball. For a nonempty collection of $p$ such positions
the total cover length, including the recorded paths in
coarsening, is at least $c p R/l^r$ up to the bounded
placement factors of that argument. A scale polynomial
in $1+y$ in the denominator also suffices. The recorded
roots cannot be forgotten before charging this cost.
This applies at the first meeting with another site,
including another marked group. It pays all of the
remaining radius of each such singleton at that meeting,
since
$$
       (a^{-1/5})^p
       \exp(-c p a^{-1/40}/Q')\le 1.
$$
Use the reserved exponential in the support estimate
only once for a label. In a later meeting charge only
the new singleton labels, whose balls are still disjoint.
This is precisely the separated-position use of the spare
cover in Sites, with a shorter terminal length.
Equivalently one may keep a site group at its final radius
from the first meeting onwards. Two terms with no
designated sites need no such gain. After $r_*$ no
increase is left. These rules also cover two labels
in a single raw entry. A designated position cannot be
coincident with another site.

At a scalar with just one designated site there is
a different payment. If no mass or local direction
has met this site, the scalar vanishes by charge.
Otherwise a term with a first such meeting arose at
some $i\le r$. Up to $r_*$ its forcing has the extra
factor $Q'(D_{i-1}+\rho a l^{i-1})$ in the above
distinguished-site derivative. At the raw end use the
same two input costs. The later linear descent of this
part still has multiplier at most $1/2$. Consequently
even the cost with the *whole* missing multiplier on
these scalars is bounded by a constant times
$$
       (Q'/Q_0)Q' a^{-1/5}
           \sum_{i=0}^{r_*}(D_i+\rho a l^i) =o(1).
$$
In particular the scalar due to a single mass spectator
was not set to zero. A scalar formed without a second
site cannot have descended from a group with two sites.

For clarity, the remaining sum over anchors is the
same scalar recurrence as in Hybrid §1. Use the
distinguished input containing a site in the connected
bound and sum that input over anchors. Other site inputs
are bounded by that total. Once the radius payments just
described are made, the linear multiplier on site
terms is at most $C l^{-3}$, or $C l^{-1}$ on a
still growing singleton. The remaining nonlinear bound
at input cost $A$ is at most
$Q'(A+D_{r-1}+\rho a l^{r-1})A$ by the derivative
of the geometric majorant. This applies also to the
numerical cost at the current step, with the preceding
separate sum for isolated scalars. Starting with
$Q'/Q_0$, choose $Q_0$ so the total contracts
geometrically, with multiplier for instance $3/4$.
All these majorants are independent of the degree
truncation. Constants on a first raw failure are those
of Local, since adding the bare quadratic mass cannot
increase the number of occupied letters at a site.

At $t$ evaluate the full coefficient, using
[Retained §3](../overlap_adjoint_20261205/overlap_division_retained_dec24.md)
and [Trajectory (3)](trajectory.md). The pure vacuum
has its own extracted exponent. The extra scalar and
site sums cost a bounded factor. Remove the radii and
sum the positive assignments. This proves (1).
