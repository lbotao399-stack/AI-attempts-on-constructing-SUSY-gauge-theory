# The six coefficients at a fixed number of microscopic steps

## A calculation on the cover

Work first with the **fixed** $L_*$ history in
[the finite comparison](short_box.md). The following
calculation does not use (2) or (3) of that proof.
Write $L=L_*$ in this note. The only choice of this
ratio is before the fixed slot weight $h$ and the
delays. For the $-1$ parts of [the six rows](microscopic.md)
use the five coordinates $(v;x)$ there. We compute their
effective projections $w^{i,1}$ through order $\beta^{-1}$
with $\beta=\beta_N$ the actual common coupling after
the collar shift. The calculation uses
[the regulator jets](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_regulator_jets_dec27.md),
[the integrated expansion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_regulator_step_dec27.md)
and [the series](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_regulator_series_dec27.md)
with the following choices and bounds.

Take a formal parameter $\delta$ only for extracting the
coefficient, $g_0^2=2l\delta^2$ through degree three.
Omit the common $1/(ht_N)$ in the following unweighted
calculation. Start with the one-letter link coefficients
through degree three. On the explicit $\delta^2$ list
use the constant and linear link coefficients. The collar
in this list is $-2l\kappa$ times the linear Wilson force
contracted by $\gamma_\nu X$. The last row in operator
order, for $b=\mathcal X_\nu D$ in each direction and
color, uses
$$
 -l\delta^2\gamma_\nu
       \big\{(\operatorname{Tr} b-X^T C b X)X_o/2-(bX)_o\big\}.
$$
The reference spin space has $4d$ coordinates per site,
with the same $d$ colors on the variation. Use both
bare ordered lists in the first rectangular substitution,
including the full contraction. At every later step use
the projected contraction of [the conditional calculation](wick.md).

For each fixed distance $m$ from startup use the
stationary tensors at that distance, including the
unscaled gauge loop and the two graph orders of
[the stationary history](history.md). Compute the unmarked
flat excitation and wave coefficients of $\delta^2$
from zero data by the first equation for $W_s$ of
[the tangent proof](tangent.md), with unit inverse
coupling coefficient and the fixed diagonal wave
test in calculation 1. This does not fit a mass.

In the fixed-output real slice write the coarse logarithm
as $\delta B$ and the fine coordinate as
$\delta(a_{\rm lin}(B)+Z')$ with $a_{\rm lin}$ the
linear predictor and $Z'$ centered Gaussian with
unit covariance at identity, namely the inverse of the
unit slice precision. At fixed tags let $G_k$ be the
coefficient of degree $k$ after this substitution on
the fixed-link one-open-end transfer, with all child
and profile positions. Use the homogeneous occupied
log terms $W_1,W_2$ of [the step](step.md), classical
terms $S_3,S_4$, log Haar Jacobian $J_H$ and gauge
loop $M_\ell$. Set
$$
 H_1=W_1-S_3,\qquad H_2=W_2-S_4+(J_H-M_\ell)_2 .
$$
The next coefficients through degree three are
$$
\begin{aligned}
 &{\mathbb E}G_1,\\
 &{\mathbb E}G_2+\operatorname{Cov}(G_1,H_1),\\
 &{\mathbb E}G_3+\operatorname{Cov}(G_2,H_1)
   +\operatorname{Cov}(G_1,H_2)
   +\tfrac12\operatorname{cum}(G_1,H_1,H_1).
\end{aligned}                                                      \tag{1}
$$
The covariance is bilinear and the third cumulant
is the ordered product of three centered terms under
the expectation. Put the odd tag first. Expanding
the normalized moment with weight through
$1+\delta H_1+\delta^2(H_2+H_1^2/2)$ gives (1)
because there is no leading flat term. Add three
contributions. Transfer the explicit $\delta^2$ list
through first link order including contractions, use
the wave derivative on the linear end times the wave
coefficient, and the crossing contraction with the
unmarked flat correction as in the marked tangent
equation. The deterministic flat term of the first
list has zero covariance with $H_1$. The last two
contributions use the linear fine response at zero
noise. Perform tag expectations on the connected
expressions. Retain degrees two and three in $B$
in the stationary list, degrees zero and one
respectively in the $\delta^2$ list, including linear
three-slot contributions that can contract later.

Let $c_m^i$ be the five readings of the one-slot term
linear in $B$ at order three after $m$ steps, in
mesh units of the last cell, unweighted slot and
link tests. At $m=0$ read the bare list. At any
fixed $m$ the following estimate is uniform in the
auxiliary boxes on their tails,
$$
 \limsup_{y\to\infty}
       |\beta w^{i,1}-L^{m/2}c_m^i|\le C_{L,h}L^{-m/3}.             \tag{2}
$$

## Uniform tail before taking the leading coefficient

Take the first $m_0=\lfloor C_0\log y\rfloor$
steps of the fixed history, with fixed $C_0$.
All its coupling ratios to $\beta$ and all link
units relative to $t_N$ tend uniformly to one,
by the bound on their increments in [the finite
comparison](short_box.md). Keep five derivatives,
third distance moments and profile orders through
the second in the marked remainder estimates.
These lower norms suffice for the one-step power
$C L^{-3/2}$ on an odd zero through $9/2$. In fact
a fifth link remainder with one slot gives
$L^{-5-3/2}$ per child. The linear gauge remainder
uses a third difference of the potential, the
one-slot remainder at most two differences and
the three-slot remainder one. The proof of
[the one-child estimate](columns.md) applies
in this lower norm, including the cut masks
and their negative copies. Increasing fixed $L$
makes the inherited powers below possible.
All stationary tensors below use the true-length
exponential kernel sum at a root with three moments.

Propagate a comparison consisting of the one-slot
stationary jets through order three and the flat
three-slot term with its actual inverse-coupling
factor. In the latter include at each output the
new coefficient $\beta_{s+1}^{-1}{\mathbb E}(G_1 W_1)$
at $B=0$. The covariance of these linear entries
is their common edge sum, of cost at most
$C_L/\beta_{s+1}$ times the incoming linear norm.
The following are the inherited estimates.

* The stationary linear term starts with zero on
  all five readings. Use the product differences,
  Bianchi, the Wilson agreement and the quadratic
  kinetic zero of [the microscopic calculation](microscopic.md).
  For the other rows the term already carries an
  explicit inverse coupling. On the stationary
  linear transfer constant and affine slots and
  curls are reproduced at the corresponding
  polynomial orders by the principal symbol.
  A derivative of the multiplier or an origin
  shift produces a lower zero. Higher aliases
  vanish through these orders. Consequently the
  zeros persist. Subtract gradients and expand
  the potential, spin and profile entries. The
  curl costs $L^{-2},L^{-3},L^{-4}$ at constant,
  affine and remainder order. The spin costs
  $L^{-3/2}, L^{-5/2}, L^{-7/2}$, the profile
  $1,L^{-1},L^{-2}$. Thus after summing the
  $L^4$ children the nonzero terms cost at most
  $C L^{-3/2}$. The length weights at the output
  use $e^{C c' r/L}$ on input length $r$, leaving
  the incoming exponential for the moments.
* Complete lower coefficients by based curls,
  parallel transport and projected spin ends.
  Each further unmatched link argument kills
  gradients by differentiation of the gauge law.
  At order $k=2,3$ this gives $C L^{4-3/2-2k}$
  on the inherited part. The generated contributions
  cost $C_L$ times earlier orders. Only two derivatives
  on a spin end are needed. The cubic term of the
  stationary solution uses the inverse Hessian
  on the quartic force plus the derivative of the
  cubic force on the quadratic stationary response,
  with the negative sign. Thus the gapped kernels
  already controlled in [the history](history.md)
  suffice at successively smaller rates.
* The constant three-slot reading is zero by the
  bracket multiplicities and diagram action in
  [the charge calculation](microscopic.md), including
  at order four. A flat contraction leaving one
  letter is zero by color. Subtract constant ends
  on three open slots. The first remaining difference
  gives $C L^{4-9/2-1}$. This applies to the
  homogeneous recursion, with the new pair term
  calculated above as forcing.

Take each diagonal bound at most $L^{-1}/4$
after the finite conversions. The finite triangular
recursion then gives norm at most $C_{L,h}L^{-m}$
for the stationary list and for $\beta$ times
the flat three-slot coefficient. Realize these
at step $m$ on the common masks, correcting cut
readings by the corresponding compact stencils
to have the indicated exact zeros. Restore the
factor $1/(ht_N)$. Call this increment $H^{(m)}$.
It has the same norm bound since the stationary
part has at least one curl and $\beta^{-1}/t_N$
is bounded.

For the actual summed linear transfer $\mathcal T$
we claim
$$
 \|\mathcal T H^{(m)}-H^{(m+1)}\|
                  \le C_{L,h}\beta^{-1}L^{-m},                     \tag{3}
$$
taking the entire bare input for the first step.
Remove $L^{-m}$ and the divisor for the verification.
Put $g=x_{s+1}^{-1/2}$ at this step, $b=b_s$ here,
$P'=C_{L,h}(1+b+S_{x_{s+1}})^C$. The stationary
calculation on the connected lists with one mark
through degree three in [the transfer estimate](retained_spin.md)
leaves a cost $P'g^4$. The incoming positive-slot
excitation is its flat correction of size $C_{L,h}g^2$
plus at most $x_s^{-11/8}$ by [the tangent proof](tangent.md).
The latter costs $P'g^{15/4}$ against the linear
entry. Both are $o(g^2 t_N)$. For $q$ classical
instances and $k$ pairs the retained degrees $l'$
satisfy $k\ge q$ and $l'+2(k-q)\le3$. At $k=q$
the translation to stationary center gives exactly
the first two stationary lists. At $k=q+1$ the
flat part is the new three-slot term or zero by
color. A linear term here has absolute bound
$C_{L,h}g^2 t_s$ by the true-length moments on
the connected kernels, with no power of $b$.
The explicit flat three-slot term under transfer,
crossing excitation and wave derivative have this
same bound after removal of their flat parts.
There are at most three remaining slots since
two additional open occupied vertices would
require two joins on only three link positions.
In these terms the affine mean uses at most two
derivatives of a slice inverse at zero. Apply
the window comparison of [the step](step.md) at
every varied position, costing $P'e^{-c_L b}$.
The terms through degree two of the conditional
marked expectation agree across tree gauges
up to this error by stationarity and the joint
curl covariance. Thus subtract their common part
in a tag covariance before summing the overlaps.
The profile and flag tails have the same reserve,
including the actual collar derivative on a
failed face.

For an incoming regular scalar $E$ even the
weaker $C_{L,h}g^2 S_{x_{s+1}}$ bound suffices.
Discard covers larger than $(1+b)^2$ with the
spare exponential. At fixed tags, in the real
marginal $a=\bar a_{\rm cut}+gZ'$ with covariance
$C'$ of $Z'$, Gaussian integration by parts gives
$$
 \operatorname{Cov}(G_1,E)=
            g(\partial_a G_1)C'{\mathbb E}\,\partial_{Z'}E .
$$
A derivative on the scalar costs $C_L(1+b)^C g/t_{s+1}$.
There are at most six derivatives including the
five output derivatives. The boundary extensions
use the same interior Gaussian tail, holding hard
tests fixed. The result costs $C_{L,h}(1+b)^C g^3
=o(g^2t_N)$. In the tag average the constant
conditional mean cancels as above. Restoring the
divisor proves (3).

## Summation against the inverse

Subtract the read columns after each transfer.
Write the unread part as $H^{(m)}+R_m$, with
$R_0=0$ using the initial convention in (3).
The regenerated reading $z$ and the error obey
$$
 |z|+\|R_{m+1}\|\le L^{-1.4}\|R_m\|
                  +C_{L,h}\beta^{-1}L^{-m}.
$$
Include the initial read part on that first step,
or extract it separately. The inverse costs at
most $L^{.51}$ per step. Thus the tail from $m$
to $m_0$ costs at most $C_{L,h}\beta^{-1}L^{-.49m}$.
Below that interval use just the zero-reading bound
on the entire unread term, of norm at most
$C_{L,h} L^{-m_0}$. The remaining cost after
ascent is at most $C_{L,h}L^{-.49m_0}$. Choose
$C_0$ so this is $o(\beta^{-1})$.

For fixed $m$ the sum through $m$ is exactly the
ordered inverse applied to the reading of the
unsubtracted row. This follows by the telescoping
calculation of [the low contacts](fine_contacts.md).
All omitted terms are $o(\beta^{-1})$ in its five
readings after division, by the estimates above.
The finite-interval errors made replacing inverse
couplings by $\beta^{-1}$ are relative $o(1)$
on the explicit terms, and the stationary reading
is exactly zero. The cut stationary tensors recover
the cover tensors at every fixed distance. Thus
(1) gives precisely $c_m^i$ after multiplying the
reading by $\beta$. The five forward multipliers
tend to $L^{-1/2}$ times the identity, since their
leading stencils have one slot and one curvature
and the affine test is exact. This proves (2).
It implies convergence of $L^{m/2}c_m^i$, with
absolutely summable successive differences.

In charge $-1$ the gauge row is $O_3-b_3-b_4-b_6^{[-1]}$.
Thus removing its multiple from $w^{i,1}$ changes the
first two current coordinates by $O(\beta^{-2})$.
In particular $\kappa^{i,1}=O(\beta^{-1})$ and
$$
 \xi_i=\lim_{m\to\infty} L^{m/2}
             \big((c_m^i)_{x_2}-(c_m^i)_{v_2}\big)
       =\lim_{y\to\infty}\beta\kappa^{i,1}_2 .
$$
There is a direct zero in the collar term. Only the
linear Wilson force propagates at this order, so
$L^{m/2} c_m^4=-2l\kappa(0,0;0,0,1)$ at every $m$.
Therefore $\xi_4=0$. By (3) of [the short-box proof](short_box.md)
on the physical family,
$$
 \lim\frac{\kappa_2^i}{p_2}=
    \frac{\xi_i}{\sum_{\substack{1\le k\le6\\\mathrm{terms}}}\xi_k}
       =\ell_i,\qquad \ell_4=0,\qquad
 \sum_{\substack{1\le i\le6\\\mathrm{terms}}}\ell_i=1 .
$$
This fixes the signed finite parts individually
by convergent kernel calculations. In particular
there is no assertion that all the original
terms vanish separately.
