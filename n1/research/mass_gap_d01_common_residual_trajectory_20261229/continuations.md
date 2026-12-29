# The physical-radius and continuation norms on the common sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

Use the two schedules of [Trajectory](trajectory.md).
Here $n,l,y,t,K_t$ are as in [Probes](probes.md). This
note is about the original AP physical-radius experiment
of [Radius §1](../overlap_adjoint_20261205/overlap_ap_radius_dec25.md) and
[Continuation §§1–2](../overlap_adjoint_20261205/overlap_ap_continuation_dec25.md).
For its enlarged, delayed physical hierarchy use
[Selection](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md) at its own levels. The
auxiliary starts in the estimates are not changes
of the bare action or of the period sequence.

## 1. The two AP births

Keep the 24 current and six pair orientations with
their original inverse matrices, two-label preimages,
smooth profiles and scalar convention. For a microscopic
birth at $n$ use the Taylor subtraction on the **full**
logarithm as in [Ball §3](../overlap_adjoint_20261205/overlap_charged_ball_dec25.md).
This includes the jets involving mass and external
profiles. For the current and pair labels alone the
rule is unchanged. This is important for a one-pair
reading. An unrenormalized derivative of the vacuum
energy with respect to the sea mass need not tend to
its zero-mass value. In the auxiliary experiment born
at $t$ keep the deterministic masked operators of
Radius, including their reference scalar terms,
acting on the incoming massive vector. They have
their original incident subtractions. The positive-sea
prescription at a delayed birth and its comparison
with the reference are exactly as in Selection §1.

For every fixed $s,d$ the variation difference from
the respective reference on the complete output at
$s$, with history from $s$ down, tends to zero in
the absolute, all-label norm, for either birth.
Here are bounds proving this with radii independent
of $s,d,n$ on the current and pair labels.

* At $n$, use [Ball (1)–(4)](../overlap_adjoint_20261205/overlap_charged_ball_dec25.md)
  with a fixed fraction of the local radius reserved
  for these labels, and sum on the mass degree in the
  remainder. In particular the mixed numerical remainder
  is bounded at step $i$ by $C_B r^2 l^{-37i/50}$
  including the term with constant mass across the
  whole period. Its root need only reach the compact
  tests. The denominator at zero has a fixed-period
  lower bound and a zero-free disk independent of $n$.
  For the output form of this assertion stop the
  estimate at $s$, extract the pure mass numbers there,
  and keep all lower placements of the scalar Taylor
  coefficients. The latter have bounded sums at fixed
  $s,d$. The final absolute packing bound at $s$ is
  $e^{C_s V_s}$ before division, by the last evaluation
  of [Retained §3](../overlap_adjoint_20261205/overlap_division_retained_dec24.md).
  The residual denominator at this stop is bounded
  below on a possibly smaller disk by Ball (4) and
  the finite lower sum of (3) of Trajectory. Thus
  Cauchy in $U$ costs $C_{s,d}|U|$ in the difference.
  This applies with arbitrary bounded multipliers on the
  retained arguments, since they enter after the estimates.
  Equivalently take the coefficient norm of the convergent
  series before evaluating any of those multipliers.
* At $t$, the absolute cost of the masked operators,
  all external label sums included, is at most $e^{C V_t}$
  by [Radius §3](../overlap_adjoint_20261205/overlap_ap_radius_dec25.md). Stop the pure
  mass expansion here. The sum of its nonscalar
  increments on a fixed mass disk is at most $C V_t$
  by Trajectory §2. Its difference at the chosen $U$
  costs at most $C V_t|U|$. The unmarked bound,
  division at zero and completion of the exponential
  cost at most a fixed power of $K_t$. In the
  denominator, (3) of Trajectory and the Cauchy
  estimate at zero give
  $|\log(R_t(m)/R_t(0))|\le C_d|U|+C V_t|U|^2$.
  Scaling all output degrees by $\sqrt{1-m}$ costs
  at most $12V_t m$ in the difference of these
  contractions. Hence after the original lower
  substitutions the difference costs
  $C_{s,d}K_t^C(|U|+m)$.
  This argument on the unmarked output uses no
  absolute comparison at the **fine** scale.

Both differences are rapid on the plateaux. For
compact auxiliary data and the arbitrary auxiliary
radii allowed in Radius use its finite coordinate
evaluation after projection. The volume cost just
paid is used on the **difference**, which can be
made less than $2^{-n'}$ for the $n'$-th selected
cutoff and any finite list of periods and budgets
at this choice. The zero-mass terms use the uniform
Radius (1), including its replicated bound. Thus both
bounds there hold, with the difference of births
bounded by
$C l^{-(t-1-s)/40}$ after delaying. This last delay
is possible since $t=O(\log\log y)$ and the new
error is rapid. The full output difference at fixed
$s,d$ also holds before restriction to compact
coordinates.

## 2. Shared noise, the mixed table and the actual raw rows

Use [Measured §1](../overlap_adjoint_20261205/overlap_ap_measured_dec25.md) including
the same signed maps and shared noise. At every stop
the equation subtraction is built with $D_m$ on the
whole list. Then the mixed pair, all cross-birth
entries and the action of an equation on an output
are exactly those of [Paths §2](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md).
For the ordinary output and retained rows use
$w=\sqrt a\,V^T\eta+B_t^T\zeta$ in
[Source (1)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md). The unit contact on $w$
is unchanged. Only the centered degrees have the
factor $\sqrt{1-m}$. In the resulting joint
exponential one can keep or remove the three
incident terms of [Raw (5)](../overlap_adjoint_20261205/overlap_ap_raw_dec25.md)
in precisely the allowed lists.

For estimates put
$d\nu_m=P_{m,t}(\varnothing)d\mu/\mathcal Z_m$,
a positive majorant of mass at most $K_t$ by
[Source (5)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md), the stopped series and
[Trajectory (3)](trajectory.md). It dominates the
norm of the whole unscaled output. It is invariant
under the site rotations because the signed line
polynomial and the summed mass term are invariant.
It need not equal that norm. Use (1) of
[the arbitrary-order bound](paths.md) in place of
Hybrid (3) in [Measured §2](../overlap_adjoint_20261205/overlap_ap_measured_dec25.md).
Products with nonempty ordinary centered lists sum
with a gain $a^\epsilon$, by
$\sum_{k\ge1}(C R)^k(1+k)^{9k/10}/k!<\infty$.
The deterministic
bound $e^{C_{d,R}\sqrt y}$ for the contact exponential
in Raw (3)–(4) already suffices whenever there is
the gain $a^\epsilon$ or a fine unit contact of
cost $aQ$. This gives the first line of Measured
(3) with the scaled output, still before raw restoration.

For the comparison of the contact exponential
$Z_{\rm c}$ with the discrete $\widehat Z$ we
record two estimates. At any fixed total elementary
radius $R$, enlarging the fixed exponent of $K_t$
if needed,
$$
 \begin{split}
    \int\|Z_{\rm c}\|_R^2\,d\nu_m &\le C_R K_t^C,\\
    \int\|Z_{\rm c}-\widehat Z\|_R\,d\nu_m
                      &\le C_R K_t^C y^{-1/60}+O(a).
 \end{split}                                                       \tag{1}
$$
Here is the transfer of the inputs of Measured.

* For local products and squared column norms use
  [Local §3](../mass_gap_d01_vanishing_sea_mass_20261229/local.md), stopping at $t$.
  Its one- and two-mark sums give the same mean
  comparison, and variance $K_t^C Q^C(a^4+a^{28/5})$.
  Indeed in the per-root estimate (1) there, now
  $R_j=l^{n-j}$, and the terminal value uses
  $a R_t=a_t^1$. Every fixed inverse power of
  $a_t^1$ is a polynomial in $1+\log y$, absorbed
  here. The exponent on the final packing and
  the denominator cost are those of §1. Thus the
  exceptional mass for the square tests is still
  bounded by $C a^{5/2}$. This proves the required
  replacement by the **original massless means**
  including polar rank loss, prior to
  [Transfer §2](../overlap_adjoint_20261205/overlap_ap_transfer_dec25.md).
* For grid edges, repeated tails, rays and their
  crossings the single-traversal estimate of
  [Links §§2–3](../mass_gap_d01_vanishing_sea_mass_20261229/links.md) uses the same short
  derivative groups as [Paths §1](paths.md).
  For straight intervals of length at least
  $h_*=\lceil y(\log y)^{3/2}\rceil$ use the
  second group range of Links. Its signed linear
  evaluation is exactly $P_{m,t}(\varnothing)$.
  The cost at the stop is $K_t^C$ in place of
  the fixed output constant. The proof of the
  $L^2$ estimate on the actual table in Measured
  §2 then uses only the deterministic run counts,
  endpoint rotations and these single traversals.
* Now on the good set use the fourth moment
  estimate on the rotation norm sums in Contacts
  §3. The good set depends on the invariant
  square tests. The integral of the difference
  uses Cauchy–Schwarz on the differing matrix
  entry with the $y^{-1/60}$ gain. The two
  exterior sums are bounded using the original
  weights $(2R)^k/k!$ and the rotation factor
  $[C\sqrt{1+k}]^k$ there. Taking two copies
  for the first line of (1) just doubles the
  total radius. On the exceptional set use
  Raw (4) with $C a^{5/2}$, also for the square.
  This proves (1).

The potentially dangerous use of a mass term is
in restoring an equation **without** an ordinary
centered factor. The bound $e^{C_{d,R}\sqrt y}$
is too large here. For $e=F C^{-1}B_t^T$ and
$T=T_t^m$ we have
$$
 \left[\frac{\|(e\zeta)T\|^2}{P_{m,t}(\varnothing)}\right]_m
                  \le K_t^C Q^C(a^{9/5}+\rho).                      \tag{2}
$$
The denominator is positive since $m>0$.
For the local columns apply [Source (6)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
and [Local §2](../mass_gap_d01_vanishing_sea_mass_20261229/local.md), with the first-step
adjoints kept on their own ordered list. The sum
which changed is bounded by
$Q^C\rho\sum_{r\ge0}l^{-9r/5}$, including the
first step. For paths use [Links §3](../mass_gap_d01_vanishing_sea_mass_20261229/links.md)
with the same $K_t$ convention, as in Raw §1.
For combinations use the triangle inequality
in the indicated weighted $L^2$ space. Degree
scaling gives the same conclusion up to a factor
$(1-m)^{-1}$ by commuting through one multiplication.

Select one incident equation next to the output
and apply Cauchy–Schwarz using the **first** line
of (1) and (2). The remaining operator price of
Raw (5)–(6), including all powers through $12V_t$,
costs at most
$$
 \exp\{C_{d,R}(1+\log y)^{3/2}\exp((\log\log y)^2)\}=E_N .
$$
Thus the entire contribution is at most
$E_N(a^{9/10}+\sqrt\rho)$ even after the $e^{C V_t}$
masked operations. Selecting a distinguished row
uses the derivative of the exponential, so no list
length is charged. All terms with a remaining
ordinary centered factor or one of the two other
types in Raw (5) have a power of $a$ and can
use the deterministic bound. This proves the raw
replacement in the needed norm. We do not assign
a fixed positive power of $a$ to the new isolated
scalar in (2).

## 3. Retaining the actual observations

Apply [Graphs §§2–4](../overlap_adjoint_20261205/overlap_ap_graphs_dec25.md) in its
order. Before any gauge replacement use §2 above
and then the masked birth. This leaves the actual
massive history with $\widehat Z$ and all the
bounded gauge averages. For widths below $h_*$
one needs physical means and variances on $\nu_m$,
not just on the vacuum. Use
[Widths §§1–2](../overlap_adjoint_20261205/overlap_division_widths_dec25.md) as in
[Local (5)](../mass_gap_d01_vanishing_sea_mass_20261229/local.md) with $Q=a^{-o(1)}$ on the
wide stencils. The first-step cost here may be
larger than every polynomial. In a product with
exactly one such gauge direction the additional
mass term retains its factor $a$ at the first step
and $a l^r$ later. The mean change is at most
$K_t^C a^{1-o(1)}\sum_{r\ge0}l^{-9r/5}$. The
second-moment cost for the centered average is
$K_t^C a^{4-o(1)}$ by the two-direction calculation.
The large initial cost has not been used to
multiply a free $\rho$ with no power of $a$.
This gives the required short replacement after
the gauge exponential. For larger widths below
the common ternary grid, the first two moments
use boundedly many edges per summand, with repetitions
combined. Apply the second traversal bound in §2.
The product Haar variance is $O((ah')^4)$ at width
$h'$, just as in Graphs. The physical means differ
from their original values by at most the two Haar
comparison errors, or by the preceding short bound.

To retain the graph, apply the same vertex rotations
and the long Fourier estimate of Graphs §3. The
mass pairs are invariant and have coefficient independent
of the chosen gauge bond. For the conditional comparisons
on the whole measured vector use the derivative and
flag estimates of [Paths §1](paths.md), including the
second group range in Links. Pay the final $K_t^C$
once. The lower probability kernels and birth maps
act *after* this bound. Projections and gauges not
on the selected links have the same norms. This gives
the comparison of Graphs (1), with the actual massive
physical marginal at $t$ and the same original discrete
table, and an additional $E_N\sqrt\rho$ error. All
fixed powers of $K_t$ in (1) have logarithm
$o(\log y)$ and fit the margin between $1/60$
and $1/100$. Use §1 on the remaining marginal.
On the compact observations the Haar factor has
the uniform bound of Graphs §4. In particular for
the normalized continuation readings specified in
Continuation, with **all** past observations retained,

$$
 \sup_{0\le k\le J}
       \|F^m(k)-F^0(k)\|_{\rm cont}
 \le C_{B,s,R,R_g}
          \{y^{-1/100}+l^{-(t-1-s)/40}\}
       + E_N\sqrt\rho .                                             \tag{3}
$$

Here the norm compares readings on their common
test arguments. It includes the joint Borel tests
specified in Graphs and their variation. To see
uniformity in $k$, the identity in Continuation (1)
inserts fresh sources by pullback and one independent
increment with covariance $-C_{k+1}^{-1}/3$. This
identity is unchanged on $D_m$ because it is a
change in the blocking variables. In particular
$Q' C^{-1}(Q')^T=C'^{-1}$ keeps both old and new
cross terms. By iterating there is just one list
with each indicated budget. A change of the
representative by projection cannot increase the
norm. There is no charge per stop and no independent
resampling of a shared history. The untruncated
norm at the smaller radii has the geometric tails
of Continuation. All $p_m$ and all occupied ranks
were included in (3).

## 4. Summation and volume

In the fixed physical units of
[Induction §§1–4](../overlap_adjoint_20261205/overlap_division_continuation_dec25.md)
keep its original unmarked remainder bounds (1)–(2).
The new local mass series per root is majorized at
step $j$ by $C|U|l^{-j}+C|U|^2l^{-36j/25}$, using
[Trajectory §2](trajectory.md) and the fixed reference
spacing. The local mixed majorant is Ball (1)–(3).
In particular beyond step $p$ the additional
nonconstant sum in the original array and Taylor
remainder estimates is bounded by a fixed multiple of

$$
 |U|\left(
  \frac{l^{-p}}{1-l^{-1}}+
  \frac{l^{-p/25}}{1-l^{-1/25}}+
  \frac{l^{-37p/50}}{1-l^{-37/50}}
       \right).
$$

The second series allows the full mixed rooted
bound of Ball (2) on a smaller disk. Every new
mixed term includes a mass argument. The pure
mass scalars are accounted for in Trajectory (3).
These bounds are absolute sums after the prescribed
physical rescalings and subtractions. The single
measured comparison error in (3) can be made
summable on all the selected depths. For example
at selection index $j$ for each active period and
compact class impose that the three terms, including
their constants, have sum at most $2^{-j}$.
Its tail from $p$ is then at most $2^{1-p}$.
This is a condition at the **outer selection**,
not a sum of the comparison once per internal step.
For the remaining lower levels the geometric
sums of Induction (5) still apply. For the
increasing-schedule physical extension see
[Products](products.md) and [Selection §3](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md).

Thus in (3) we may use the uniform bound of
Continuation (2) for $F^0$, adding at most one
after delay. The order of quantifiers is important.
First choose the local radius by Ball and Radius,
independently of the selected periods. Then take
onsets, which may depend on the period, resolution
and budgets. The estimates for the difference may
contain a whole-volume price at a fixed stop in
a fixed period, but its product with the small
parameter is made small at this stage. The leading
compact term has the replicated **zero-reference**
bound, with a constant independent of the volume.
This gives no entire-volume bound at fixed nonzero
physical mass.
