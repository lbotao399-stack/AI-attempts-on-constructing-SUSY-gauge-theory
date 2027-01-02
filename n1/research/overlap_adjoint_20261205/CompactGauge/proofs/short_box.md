# A finite comparison of the two trace readings

## The same integral on two short histories

This comparison only computes the order $1/\beta$
coefficients of [the six terms](microscopic.md).
It needs no change of the physical fit or second
continuum theory. We give the details of the error
**after** multiplication by $\beta$. A bound on a
bare mixing angle without that multiplication would
not suffice in (1) of [the bare limits](bare_limits.md).

Let $y=x_N$ at the selected cutoff. In the choices
of [the schedule](history.md) take every $L(j)$ a
power of the initial $L_*=L(J_0)$, increasing the
exponent for the finite pre-ratio requirements.
Choose the selected cutoffs inside constant intervals
of index and weight with at least
$2m=2\lceil(\log y)^{30}\rceil$ steps behind them.
This is feasible on the plateaux of [the product
estimate](retained_spin.md) since $x_s$ is affine
in the cumulative log ratio. Include each finite
set of shifts in this condition. Take the last
$m$ steps, all of ratio $L=L(J_N)$, with bottom
$s=N-m$. Write $L=L_*^k$.

On an auxiliary *untwisted simple* torus take the
bottom side $n_s$ the least $32\cdot3^r$ above
$(\log y)^6$ and the bare side $n=n_s L^m$.
Use this same finite original integral twice,
at the **given** $\beta_{\rm bare}=\beta_N-2l\kappa$,
with all four spin cuts. Use either those $m$
steps, or $km$ steps of constant ratio $L_*$,
index $J_0$ and a constant sufficient spin weight.
Use a fixed sufficiently fine allowed wave mesh in
the latter, dividing $n_s$ with odd quotient.
All steps are the [actual substitutions](frame.md)
from the raw end. In either calculation let the
nominal values on an interval ending at the bare
level be $y-B_g\log M_{r,N}$ at level $r$, using
the level numbers of that calculation. They differ
from $y$ by at most $C(\log y)^{31}$. Hence every
width and scale bound of [the step](step.md) holds,
including $n_r\ge b_r^2$. An initial fixed list of
requirements at index $J_N$ can be delayed with a
factor two in its entrance thresholds.

Compute down from the common bare end, with its
stationary initial data. Take centers by the
[stationary increments](history.md) backwards
from $\beta_N$. Throughout these finite histories
the centers are $(9/11+o(1))y$ by the physical
slope and the upper bound on their length. In
particular they meet the $3/4,3/2$ bounds used
in the analytic estimates. At each step the
deviation is at most the already accumulated
sum of $d_r$, bounded by
$C(\log y)^{32}/S_{y/2}$ on increasing the
constant for large $y$. This is within a
quarter of the trial radii, proving existence
all the way to $s$ by induction. Here the
bottom parameters are outputs. No terminal
calibration was required for this finite test.

There is a useful sharper bound for this real
calculation. With $V_s=n_s^4$ and the extracted
scalar $u_s$, its empty divisor and the absolute
majorant of the unmarked terminal output, in
units $e^{u_s}$, satisfy
$$
 e^{-C V_s(\log y)^2}\le e^{-u_s}\mathcal Z
       \le \|e^{-u_s}\mathcal H_s\|_{\rm maj}
       \le e^{C V_s(\log y)^2}.                                    \tag{1}
$$
In the majorant keep the classical clipped weight
itself. In [November (7.4)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=45)
both branches of its direct term are nonnegative
and the selected square rows are nonnegative.
The remaining cubic and quartic corrections on
their indicated good faces have absolute anchored
bounds $C'_j y(t_s^3+t_s^4)$, the loop corrections
$C'_j t_s^2$. The stationary graph and scalar,
regular, mask and packing bounds cost at most
$C'_j$ per site. The constants including the
instruction counts can be taken below $\log y$
by delay. This gives the upper bound also with
the absolute evaluation of fixed marked arrays
taken outside this majorant. On the chart of
all bottom link chords below $y^{-1}$ use
[the small-box proof](vacuum.md). The free
compression costs at most $C'_j$ per site in
its log by the antiperiodic shell sum. The
projection perturbation is $C'_j/y$, the site
graph perturbation $C'_j n_s^2/y$. The stationary
graph vanishes at flat field. The relative error
from that graph and all regular excitations is
at most $\exp[V_s(C'_j/y+w_s)]-1<1/2$ by the
site graph bound and the delay. On this chart
the full classical action costs at most
$C'_j V_s/y$ with the coupling included. Its
selector keeps the square rows. The chart has
Haar probability at least $(c y^{-d})^{4V_s}$.
The outside empty marginal is nonnegative after
the instruction integration. These bounds give
(1). In particular an error suppressed by
$\exp(-c m)$ beats the entire cost of (1).
Using a bound $\exp(C y V_s)$ here would lose
that property.

## Locality of the reading at the physical cutoff

Write superscript $1$ for the constant $L_*$
calculation and $2$ for the last $m$ physical
steps on the auxiliary torus. Use their own
$t,h$ in [the five coordinates](microscopic.md).
For comparing the latter to the *physical* side,
use only the last $m/2$ steps, rounding down.
On all these steps the smaller side is at least
$n_s L^{m/2}$. The full gauge, wave and column
calculation in a rooted chart gives the same
local data on the two sides up to an error
smaller than any power of $y^{-1}$, including
after ascent. Here are details. For a support
smaller than a fixed small fraction of
$n_r/b_r$ in cover units lift at its root.
All cycles then have a unique lift, all mesh
momenta are permitted on both sides and each
pair of spin signs is transported in the same
lift. The graph, stationary and clipped-frame
arguments are the same on the lifted records,
with the cut and tail differences of [the sector
estimate](sectors.md). Keep the actual negative
predicates. The per-step error in comparing
unmarked data and the finite families of
rooted arrays is at most
$$
 y^C\{\text{incoming error}+
                  \exp(-c(n_r/b_r)^{2/3})\}
$$
in the single-step norm, using the wave
contraction and the Cauchy bounds of [the fit](fit.md).
A fixed power loss on lifting a profile or
an inverse fits this bound by delay. The
propagated error, even with $y^{Cm}$, has
the stated accuracy since the minimum
$n_r/b_r$ on the comparison interval grows
at least as $L^{m/2}$. The contribution from
the remaining levels in either projection
is at most $C L^{-m/3}$ by the geometric
product for the missing shifts in [the equation
projection](equations.md), with $C_j^2/L$
per step. Consequently $e_i,\kappa^i,p,q$
in calculation 2 agree with their physical
values up to $o(y^{-A})$ for every fixed $A$.
This assertion compares projection coefficients,
not normalized expectations on different volumes.

## A single nonzero divergence

Choose $q_0=N-\lceil100\log y\rceil$ in the varying
history and the corresponding aligned level in
the fixed history. Let $R=M_{q_0,N}$ on the common
fine lattice, $P=\exp((1+\log\log y)^3)$. Use fixed
smooth profiles in scaled coordinates $x/R$ where
$x$ is a site. One is a divergence test and the
others are the components of a $7/2$ clover-spin
probe on a separated ball. Use the raw $u$ on
each stencil of calculation 2, no volume factors.
Take opposite charges and all probe spin components.
Let $D_S,D_T$ be the resulting finite vectors of
pairings with $u\partial\cdot S,u\partial\cdot T$,
where the derivative is dimensionless at the
bare level. They are values in one and the same
microscopic probability integral with its minor
polynomial. We use
$$
 \|D_T+D_S/2\|\ge P^{-C}R^{-.03},\qquad
 |E_{\rm err}|\le P^C R^{-.8} .                                   \tag{2}
$$
The second estimate is for replacing **either**
projection of an equation or a $b_i$ by its
summed divergence and gauge row on these probes.
To use calculation 1 undo both changes of
$u$ first. Their ratios and reciprocals cost
at most $P^C$.

For the lower bound use calculation 2, with
$a_{q_0}$ the unit length. On ordinary $7/2$
sums the map to that level has singular values
between $P^{-C} R^{1/2-.01}$ and $P^C R^{1/2+.01}$
by [the column product](columns.md), with
no lower odd field there. It preserves the
spinor component $T+S/2=\gamma_\mu Y/2$
with the corresponding chirality. This component
has multiplicity one. On a profile difference
there is also $1/R$, since the test becomes its
centered derivative at step $1/R$ in scaled
coordinates. The change to its ordinary derivative
costs $C R^{-2}$ in the fixed smooth norms.

On the two unit columns at $q_0$ apply [the short
comparison](wick.md) with $K=\lceil(1+\log\log
x_{q_0})^5\rceil$. It fits strictly between the
ends. The proof down to the extracted numbers
has exactly its original bounds. In the remaining
terminal evaluation use (1) times the bound
$P^C M_{s,q_0}^{-2.9}$ of [the total rooted
estimate](short.md) on each nonempty array.
The odd means are zero. Since $V_s\le C(\log y)^{24}$
this additional error tends to zero faster than
$P^{-A}$ for every fixed $A$. Thus the Wick
comparison holds in this finite box, on the
scaled fields with changes and inverses costing
at most $P^C$. In the free limit $S$ is conserved
and the derivative of $T$ against $F_{4i}\cdot\psi$
has the nonzero $-4ld\,\gamma_i\gamma_4 C^{-1}/\pi^4$
entry of [the rank test](rank.md). Take bumps
on the two balls giving a nonzero entry.
The norm of the resulting linear functional
on the entire probe space after each invertible
change is bounded below by its norm divided by
the inverse norm. Restore the two powers of
$R^{1/2}$ and the derivative. This proves the
first bound of (2).

For the second, through the level $q_0$ the
discarded singleton, in the smooth norms of the
scaled profile, has bound
$P^C M_{r,N}^{-3/2+.01}$ at $r\ge q_0$, and
the other raw singleton $P^C M_{r,N}^{1/2+.01}$.
These bounds follow from the proof of (3) of
[the projection](microscopic.md) on the actual
interval, choosing also $L_*$ large enough that
all fixed-order constants cost $L_*^{.01}$
in the respective products. Missing shifts
from below $r$ have a convergent geometric
sum with ratio $L_*^{-.9}$ or better.
Thus compared to the two unit estimates starting
at $q_0$ the product contains $R^{-.98}$ and
at most fixed powers of $M_{q_0,r}$. In the
joint recursion these powers, the root count
and the propagation down to $q_0$ are summable
at cost $P^C$ by the traversal
$\exp[-c M_{q_0,r}^{19/20}/b_{q_0}]$ and the
$O(1+\log\log y)$ last levels in [the separated
bound](short.md). Below $q_0$ descend in total
norm from these bounds at $q_0$ and use (1).
All estimates allow the two centered profile
shifts. A whole gauge or spin row vanishes up
to the remote deletion. For this last bound
the link derivative of the probe is zero
at a distance. The remaining chains cross
a gap at least $cR$. Their exponential dominates
the fixed powers of $n$ and the terminal price
in (1). Indeed the elementary absolute-slot
estimate of [the complete-line proof](variation.md)
with zero lengths uses just the marked step
and the terminal bound, now (1), and
$\log n\le C(\log y)^{31}$. These estimates
prove (2) also for calculation 1. No low-mode
division enters the comparison.

## Eliminating the unmeasured component

All powers in this argument are at the same
$\beta=\beta_N$. Suppose in calculation 1 that
$\kappa^{i,1}=O(\beta^{-1})$ with
$\beta\kappa^{i,1}_2\to\xi_i$. These statements
are proved by the finite stationary calculation
in [the coefficient proof](trace_weights.md).
Apply (6) of [the projection](microscopic.md)
in calculation 1 to its full equation on the
tests of (2). At opposite charge only its
$-1$ projection contributes. Since
$p^1=(1,0)+O(\beta^{-1})$, we have
$$
 \|p_1^1 D_S+p_2^1 D_T\|\le P^C R^{-.8}.
$$
Hence $\|D_T\|\ge P^{-C}R^{-.03}/2$ on the
tails, by the first inequality of (2).
For each $b_i$ the same test gives
$$
 \|(\kappa_1^{i,2}-\kappa_1^{i,1})D_S+
        (\kappa_2^{i,2}-\kappa_2^{i,1})D_T\|\le P^C R^{-.8}.
$$
Use the first relation to eliminate $D_S$.
The first parenthesis is $o(1)$ by
[the growing-ratio estimate](microscopic.md)
and locality above. Since $P^C\beta R^{-.77}\to0$,
$$
       \beta\kappa_2^i\longrightarrow\xi_i,\qquad
       \beta p_2\longrightarrow
            \sum_{\substack{1\le i\le6\\\mathrm{terms}}}\xi_i\ne0. \tag{3}
$$
The last inequality uses [the physical mass shell](bare_limits.md).
The limit for the physical coefficients needs neither
an inverse on a second continuum space nor a uniform
lower bound on the trace at the free point.
