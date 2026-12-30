# Two mass signs across every change of ratio

Here we give a sufficient derivation of the signed input
used in [Probability](probability.md) and [Sectors](sectors.md)
on an increasing schedule. We use the **original** integrated
one-step estimates and mass column comparison. In particular
we require the following on the same fitted unmarked sequence
at fixed physical period.

1. [Step](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_step_dec26.md),
   [Columns](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) and
   the comparison in [Mass unit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_window_mass_unit_dec29.md)
   for the two homogeneous microscopic pairs. Keep the
   common unmarked data, power counting, projection and
   reference coupling. Use the delays there including
   endpoint tests and the additional finite margins of
   [Schedule](schedule.md).
2. The absolute rooted estimates of
   [Local §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_joint_schedule_local_dec26.md),
   [Products (7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
   and [Connected (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_division_connected_dec24.md)
   with the true masks for every generated input, including
   the first microscopic step. Their all-arity estimate
   is used on the restricted order of six derivatives
   and two moments. A bound only for each fixed degree
   with uncontrolled degree constants would not suffice.
3. The positive reference normalization and fixed retained
   evaluation of [Variation §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md)
   and [Analytic §§3–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_d01_vanishing_sea_mass_20261229/analytic.md).
   Use the actual empty-source identity and parity of
   [Original](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_u13_axial_imbalance_20261230/original.md).

This argument extends the fixed-ratio norm calculation of
[the two-sign binding](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source64_20261230/U13/U10-actual-primary-signed-two-mass-family-polydisk-and-quadratic-scalar-source-binding-dec30.md).
It does not require a common multiplicative constant to be
spent anew at each change of ratio. It does not reprove
the three input results.

## 1. Incomplete chains of the physical mass matrices

Choose a sufficiently late **fixed** level $s$.
For each $j\in[s,N]$ denote by $\Lambda_{j,N}$ the ordered
product $\lambda_j\cdots\lambda_{N-1}$ in the physical
two-sign coordinates of Mass unit (1), from the same
starting level $N$. The estimate we need is
$$
 \|\Lambda_{j,N}\|\le C x_N/x_j .                          \tag{46}
$$
Using a separate scalar estimate on each plateau would
allow an unbounded number of constant losses. Here is
a direct check of the interval endpoints in (46).

* Use the actual intermediate outputs, not a new integration
  ending at a refitted $j$. The integrated and comparison
  implementations in Mass unit §3 start at $N$ and define
  columns at **every** eligible level. Their remainders and
  the normalized matrices $\widetilde\lambda_i$ have the
  bounds (5) there. The product of the comparison matrices
  from $N$ to $j$ thus costs at most
  $C\exp(\sum_{i=j}^{N-1}\operatorname{Re}\alpha_i)$.
  Indeed the bounds on the sum of the errors and the sum
  of $|\alpha_i|^2$ hold for every subinterval.
* Stop both actual tangents just at $j$ and apply the
  flat logarithmic test of Mass unit §4 there. All
  derivatives see the same preceding integrations. The raw
  placement and the restoration of every changed term are
  identical before testing. The two opposite frequencies
  have zero total momentum. This gives exactly
  $Y_j\Lambda_{j,N}=\widetilde Y_j
    \widetilde\lambda_j\cdots\widetilde\lambda_{N-1}$.
  Both test matrices are within $1/2$ of one in operator
  norm. In the proof of (6) there the errors are a
  post-ratio constant times $1/n_j$ from one moment
  and a pre-ratio constant times
  $\exp(-\lceil L(J_j)^{1/3}\rceil)$ from the excess
  exponent. The same choice works here for all sufficiently
  late $j$. The latter condition is imposed before delay
  in the choice of ratios. The former follows from the
  common lower side bound and delayed constants since
  $n_j=d/a_j$ grows exponentially in $x_j$. This uses
  **one** test at the lower end of the whole interval.
* The local pole terms in the identity for $\alpha_i$
  following Mass unit (7) telescope from $j$ to $N$,
  with bounded endpoint costs. By (9)–(11) there the sum
  of the remaining unit-covariance terms divided by
  $\beta_{i+1}$ differs from $\log(x_N/x_j)$ by a bounded
  number for every interval. This proves (46), including
  $j=N$ by the empty product convention.

Apply the two columns to the actual constant pair sum
of [Probe §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_window_probe_dec28.md).
There is no replacement error of the profile. At one
step the sum over children multiplies the averaged
column by $L^4$. The weight-three matrix contributes
$L^{-3}$ times the two endpoint slot factors and
$\lambda_i$ in Mass unit (1). Thus the physical coefficient
$a_N$ at the start becomes $a_j\Lambda_{j,N}$ on the
two **physical** columns. The slot changes telescope
as in that equation. The norm of a physical column
at $j$ is bounded by a fixed step constant, using
Columns (5) and the endpoint conversion of the two slots
at $j$, also on a ramp of the weights. There is no
factor depending on the number of ramps. This bound uses
the propagated grouped columns before absolute norms of
the next operation. It is not a bound on a sum of
absolute one-step histories for the linear column.

Put $\delta=1/16$. By Step (3)–(4) arrange for all the
endpoint constants just specified to be at most
$C x_j^\delta$. Give the two sign variables radii
$r_N=c/\beta_N$ each. Since $\beta_N\asymp x_N$, (46)
bounds the total per-anchor cost of degree one by
$$
 H_j=C_0 c\,a_j x_j^{-1+\delta}.                            \tag{47}
$$
Use a common $C_0$ large enough for the raw start. The
two single-sign stencils are the same unmasked complete
color sums as in Probe. Neither yields a numerical scalar
by charge two modulo four. The fitted **massless** step
data are used also in computing the linearization.

## 2. A single majorant for all orders

Use the two independent sets of commuting square-zero
names as in Analytic §1. For total degree $(i,k)$ the
coefficient with $i$ first and $k$ second names has
divisor $i!k!$. Equivalently distribute total weight
$r_N$ uniformly over many names of each sign and pass to
the limit at each finite degree. Use the same ordering
and root rules for every choice of names. All charged
signs use the same even singlet product estimates.
The rooted norm sums over all positions except the
assigned root. The linear map includes its scalar and
failed-mask correction. The higher multilinear maps
have at each arity $q\ge2$ the bound
$p_j^{q-1}$ times the product of the input costs, with
the usual symmetric divisor. This is precisely the
polarization bound of Products (7), including
$q^q/q!\le e^q$, and Connected (3). It uses the
spare support exponent for moving anchors. It is
applied before summing over degrees, with degree
additive at every marked occurrence.

At the step $j+1\to j$ use the following bounds,
after increasing the common delay as necessary:
$$
 p_j=x_j^\delta,\quad p_{j+1}\le 2p_j,\qquad
 H_{j+1}\le H_j/L,\qquad
 C_{J_{j+1}}L\le L^{6/5}/2,\qquad L\ge3 .
$$
Here $p_j$ majorizes the scale polynomial for the
nonlinear map by Step (4), including the fixed
change for the raw step. The linear estimate is
Local (4), arranged before the ratio. Choose $c$
small enough for $p_j H_j\le 1/16$ throughout.
For $b=2,3,4$ let $T_{b,j}$ be the total cost in
degrees at least $b$, including the numerical exponents
newly emitted on that step per anchor. They are included
in this bound and are **never** fed forward.

We claim simultaneously, for all finite truncations,
$$
 T_{2,j}\le4p_j H_j^2,\qquad
 T_{3,j}\le16p_j^2 H_j^3,\qquad
 T_{4,j}\le64p_j^3 H_j^4 .                                \tag{48}
$$
At the microscopic exponent the higher increments
vanish. In the induction write $H=H_{j+1}$, $p=p_j$,
$p'=p_{j+1}$ and $T_b=T_{b,j+1}$. The incoming total
is at most $H+T_2\le2H$. For each $b$ the linear
contribution, relative to the claimed bound at $j$,
is at most
$$
 \tfrac12\,2^{b-1}L^{6/5-b}<1/2 .
$$
For $b=2$ this follows already from $3^{4/5}>2$,
and the bound decreases with $b$. The nonlinear
contributions have the following upper bounds.

| Tail | Contributions | Bound |
|---|---|---|
| $2$ | $2p(2H)^2$ | $8pH^2$ |
| $3$ | $2p T_2(2H)+2p^2(2H)^3$ | $48p^2 H^3$ |
| $4$ | $p(2H T_3+T_2^2)+3p^2 T_2(2H)^2+2p^3(2H)^4$ | $320p^3 H^4$ |

In the third line the binary term either has a factor
of degree one and another of degree at least three
or has two factors of degree at least two. The ternary
term needs at least one factor of degree at least
two. We used $p'\le2p$ and summed the remaining
geometric tails with $2pH\le1/2$. Each row uses less
than half the claimed allowance by $L\ge3$. This proves
(48). It also shows the incoming ordinary mass hit
can be made arbitrarily small relative to any of the
fixed polynomial losses on the late steps, since
$a_j$ decays exponentially in $x_j$.

## 3. Summable scalar and fixed evaluation

The charge of each sign is two modulo four. Exact
charge invariance of the numerical extraction excludes
every odd total degree. The common numerical exponent
has no constant after subtracting the old scalar.
Write its three quadratic coefficients as $b_{20}$,
$b_{11}$ and $b_{02}$, with no bound at this stage.
For its part $R$ at degree at least four, (48) gives
the absolute coefficient sum on the indicated polydisk
$$
 \|R\|_{r_N}\le
 C d^4 c^4\sum_{j=s}^{N-1} x_j^{-4+7\delta}
 \le C_{s,d} c^4 .                                        \tag{49}
$$
Indeed there are $(d/a_j)^4$ output anchors, the four
powers of $a_j$ cancel and successive $x_j$ are separated
by a fixed positive number. This uses the whole
higher-degree tail in one estimate. It does not sum
a power-divergent contribution at degree two.

At the fixed level $s$, the absolute difference from the
unmarked output after removing this common numerical
exponential is at most the fixed unmarked evaluation
bound times
$$
 \exp\!\left(C_s(d/a_s)^4[H_s+T_{2,s}]\right)-1
 \le C_{s,d} c
$$
for small $c$. To obtain it expand the regular
exponential and the disjoint packing as in Analytic §3.
Every nonconstant term has at least one marked entry.
The bound uses the original denominator at zero and
the actual slot and branch sums at this one level.
It also holds in the specified retained variation norm.
All estimates are independent of the finite truncation.
Monotone passage in the absolute sums justifies taking
all Taylor orders. For fixed cutoff the quadratic
exponential is finite on the disk, so the formal
coefficient identities recover the original polynomial
there. No radius of convergence is deduced from a
cutoff-dependent pointwise limit.

For the empty source the resulting $G$ has $G(0,0)=1$
and no degree-one term. Decrease $c$ once so that
$\|G-1\|_{r_N}\le1/4$. In particular the equal positive
probe has compensated denominator at least $3/4$
in modulus. For $w=\max(|x|,|y|)\le r_N$ the coefficient
sums therefore imply
$$
 |G(x,y)-1|\le\tfrac14(w/r_N)^2,\qquad
 |R(x,y)|\le C_{s,d} c^4(w/r_N)^4 .
$$
These are (7)–(8) of the
[one-probe binding](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_u13_axial_imbalance_20261230/binding.md).
Use $\phi^2\kappa_{\rm probe}<c$ with
$\phi=(1+\sqrt5)/2$ to fit all its tests as well
as those in [Sectors](sectors.md).

The fixed evaluation level in this proof can be kept
unchanged if the lower level of the *probability*
comparison has to move farther out to obtain probability
$1/2$. The observation is inserted on the full original
history, which continues below that comparison level.
Choose the radius for the fixed evaluation first.
The later probability choice of $J$ can change the
finite number and spacing of phase samples. All those
samples are in the already chosen disk. They require
no larger radius.

Thus the conditional use of the signed disk needs the
ordinary absolute estimates on the original history.
The argument does not require a bound on the pure-sign
scalar to prove a bound on itself, a separate common
plateau for the whole interval, or signed continuation
of an event in a gauge field. It provides no constants
uniform as $d\to\infty$.
