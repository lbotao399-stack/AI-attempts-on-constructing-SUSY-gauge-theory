# The integrated step and its parameter domains

## Rates and norms

Continue [the schedule](history.md). Use $C_j$ for constants
chosen before the ratio $R=L_{s+1}$, and $C'_j,c'_j$ after
the neighboring ratios, graph bounds, repairs and slot weights.
They may depend on the fixed group and derivative list. Write

$$
\begin{aligned}
 y&=x_{s+1},\quad \varepsilon=y^{-1/2},&
 Z(v)&=1+\log v,\quad S_v=\exp((\log\log v)^2),\\
 b_s&=\lceil(\log x_s)^2\rceil,&
 t_s&=S_{x_s}/\sqrt{x_s},\quad w_s=\varepsilon t_s,\quad
 d_s=(\log x_s)^{1/100}/S_{x_s}.
\end{aligned}
$$

Use the continued sequence to define $w_N$. Sum regular terms
$E_s$ absolutely at a given anchor, taking the supremum over it.
With read set $X$, slot list $I$ at farthest distance $d_o(I)$
from anchor $o$ (zero for the empty list), multiply by

$$
 h_s^{|I|}(1+d_o(I))^{J_s-2}e^{A n_{b_s}(X)} .
$$

Here $n_b$ counts the least connected cover by radius-$b$ balls.
Take the largest directional derivative through $J_s+1$, including
value, with directions at an edge $e$ bounded by
$t_s(1+d(o,e))^{J_s-2}$. For the exceptional packing $K_s$
sum in value over terms meeting a specified site, retaining every
flag assignment and predicate. Take $A=1$ on input with the finite
larger reserves of [the increasing step §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_schedule_step_dec26.md)
on output. A test of the next short moment uses cover size below
$\lceil L(J_s)^{1/3}\rceil$.

After fixing $R$ take $h_{s+1}$ with $b_R/h_{s+1}^2\le R^{-j-3}$
for the full contraction sums of [the three lists](frame.md).
Use $h_{s+1}$ at both ends, lowering to $h_s$ at the end.
A finite ramp on the preceding plateau achieves
$1\le h_{s+1}/h_s\le2$. Choose mesh denominators $Q_s$ of form
$32\cdot3^k$ indexed by $J_s$, nondecreasing, with
$2\pi/Q_s\le e^{-L(J_s)}$. At zero use $Q_0=n_0$.
One can take $Q_s=n_0$ on the entire initial plateau and
$Q_s\ge n_0$ thereafter. In particular $n_s/Q_s$ is odd.
For the first size take the least such $n_0$ at least $x^{1/8}$,
increasing $x$ for the finitely many initial inequalities.
Upper bounds on $Q_s$ used for the later stages need only hold
after the initial plateau. On the initial plateau the estimates
use $2\pi/n_0\le e^{-L(J_0)}$, $n_s\ge n_0$ and the period jump
bound below. The initial terminal free box estimate uses
$n_0<3x^{1/8}$.

Choose the duration of each plateau to satisfy the recovery and
ramp requirements, and delay the next index until its finite
list of constants, reciprocal rates and widths fits below
$(1+\log\log x_s)^{1/10}$ at its coarser end. Include $Q_s\le b_s$
at all later entries. There are only finitely many neighbors and
tests through order $j$ at any entry. A fixed initial list is
met by increasing $x$ first. The inequalities persist because
$x_s$ increases by $B_g\log R$. Use the latest threshold for
the finite set of simple types. The symbol $p_s$ below denotes
any of the resulting finitely many bounds
$C'_j(1+b_{s+1}+S_y)^{C'_j}$. This gives, after delay,

$$
\begin{aligned}
 b_s\le b_{s+1}\le2b_s,\qquad &t_s/t_{s+1}\le2,\qquad n_s\ge b_s^2,\\
 C'_j(1+b_{s+1})^{C'_j}&\le S_{x_s}^{1/10},\\
 \log p_s&\le(1+\log\log x_s)^3,\qquad
 p_s x_s^{-c}\le x_s^{-c/2}.
\end{aligned}
$$

The last bound is imposed for the finite list of positive powers
$c$ needed there. Take the preliminary ratios large enough for
all pre-ratio coefficients below. These order choices allow a
smooth input with more derivatives than the coarser output.
There is no derivative loss per equal-order step.

## From a compact input to a connected coefficient

Use trial $y/2\le\operatorname{Re}\beta\le2y$,
$|\operatorname{Im}\beta|\le3y/Z(y)^{30}$ and wave $|z|\le\varepsilon$.
Keep the real scale tests fixed throughout these variations.
In addition to the [Wilson inputs](history.md) use
[the complex Gaussian proof §§2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md),
[the integrated derivatives §§2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_order_integration_dec26.md)
with the following substitutions and checks.

At the bare end the constant is $u_N=6n_N^4(\beta_{\rm bare}+
\log w(1))$ per copy. The full residual on a flagged face is
$w e^{2l\kappa s}/w(1)$ for the price $s$ of [the action](running.md),
bounded by $e^{4l\kappa}$. There is no logarithm of a zero.
On a protected face its logarithm starts in degree four, since
the convolution is even and its Hessian was removed exactly.
Through any fixed order the normalized derivatives cost
$C'_j t_N^4$ times placement powers. The top regular size from
the Wilson remainder, cut tails and collar is at most

$$
 C'_j(1+b_N)^{C'_j}
 \{x_N t_N^5+x_N t_N^3 e^{-c'_j b_N}+t_N^4\}.
$$

Dividing by $w_N$ gives a quantity tending to zero with the
delays above. The bare flag exponent $-3S_{x_N}^2/64$ per flag
in [startup (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_occupied_startup_dec24.md)
absorbs $96 l\kappa$ from at most 24 incident faces and any
fixed enlargement. This is uniform over cutoff positions in
the schedule. The actual initial spin field is the single
paired wedge on the original cap.

To integrate a step apply the rectangular substitution and the
ordered changes first. The completed list includes all support
decisions in [the common frame](frame.md). An output flag outside
a regular test is retained with a nonempty assigned set. Old
packing supports are disjoint, their assigned sets partition the
flags, and all other sites of each support are good. Include
absent competitors, roots, priority, clipping, covariance and
window tests before choosing components. A change upon deletion
of another record gives a read in their intersection. On disjoint
enlarged supports the instructions factor by the set independence
in the repair, and the cut Gaussian has zero connecting blocks.
The ratio terms restoring omitted blocks are themselves recorded
connections. This is the exact component rule, conditional on
the arguments. Neither Haar-weighted links nor full covariances
on disjoint sets have been declared independent.

In every hard list hold the fine link coordinates fixed in Haar
variables. Differentiate the smooth profile, copied coarse fields
and regular dependence on their domains only. The real slice
estimate of November (10.17) is applicable also to a lifted
chart by [the chain formula](frame.md). The axial bound on an
active edge uses the curl and the predictor on a fixed extended
patch. Sum those patch bounds with finite overlap, absorbing the
residual $C'_j t_s^2$ times the squared active norm. On excluded
edges use identity and zero extension for a compressed active
vector, retaining all crossing Gram rows. This proves the
precision bound before localization, even across returning
paths. The local centered coordinates are $\bar a+\varepsilon Y$.
For the real unscaled covariance $C$ of (10.20) integrate unused
coordinates first. On the union $I$ of the remaining reads the
marginal covariance is $y C[I,I]/\beta$. Against that for
$\operatorname{Re}\beta$ the modulus factor on $d_I$ real
coordinates is

$$
 \left(1+\frac{(\operatorname{Im}\beta)^2}
                 {(\operatorname{Re}\beta)^2}\right)^{d_I/4}
 \le e^{9d_I/Z(y)^{60}},\qquad
 d_I\le C'_j(1+b_{s+1})^4\,\mathrm{size}(\Gamma).
$$

Here the component size counts covers and seeds, and the constant
includes the real color dimension. This factor is paid once.
Each derivative of the log density contributes a trace and a
quadratic in $Y$. Through order $J_s+1$ use the corresponding
polynomial moments on this same list. Each direction weight
transfers between anchors by the triangle inequality in the
form $1+d(o,k)\le(1+d(o,i))(1+d(i,k))$. Powers of the intervening
lengths and the polynomial in differentiated positions of the
inverse series are summable by decreasing the rate.
These are the hypotheses in November Lemmas 10.3, 10.5, 10.6,
10.8, 11.1 and (12.6), with $b_s/\log(2/t_{s+1})$ tending to
infinity and $\operatorname{Re}\beta\,t_{s+1}^2\ge S_y^2/2$.

A changed region meets an actual failed fine face, failed
coarse face or sampled discrepancy, since the protected patch
makes $F=X=V$. A fixed enlargement includes the full tree and
path reads. The real energy and annulus estimate on $k$ seeds
including those for the changed regions therefore gives the
following upper bound on the logarithm of the weight after
paying all these reads,

$$
 -c'_j S_y^2 k
 +C'_j\big[b_{s+1}^6(y t_{s+1}^3+
                   t_{s+1} e^{-c'_j b_s})
             +(1+b_{s+1})^{C'_j}(1+\log y)\big]k
 \le -\tfrac12c'_j S_y^2 k .
$$

In particular the exponential cost of ordered changes is for
the union of changed sites, bounded by a fixed polynomial of
$b_{s+1}$ times $k$ in the logarithm. No seed probability is
used twice. This is a statement about the auxiliary predictor
inside the exact integral. A separate straight physical
measurement has no such seed bound.

The output cover of an input of cover $n$, with $k'$ slots and
additional connected length $u$, costs at most
$C_j(1+n/R+k'+u/b_s)$ by the ball construction of integrated
derivatives (5). Spend at most $n/4$ on the second term by
the choice of $R$ and less than half the length rate by delay.
The single farthest-site weight on the output is bounded by
$2^{J_s-2}$ times the input weight times the product of the
open-end weights at their displacements. The directed count in
[the three lists](frame.md) pays for the slot factor and all color
choices. No new factor from a permutation of the partners occurs.
The graph and path calculations use the actual reduced signed
coordinates before these absolute bounds.

In detail, take an absolute coefficient sum on $k$ input slots
in the $4d$-component basis of the simple ideal. For each fixed
tuple of input coordinates the sum on the tensor of open
outputs is at most the product of its $k$ column sums. Projecting
onto distinct slots and antisymmetrizing by ordering the slots
does not increase this estimate. A fixed sender offers a sum
bounded by $b_R$ over the **entire** target coordinate, list
and orientation, with multiplicity at most three per signed
coordinate. A receiver has no remaining free color label.
The expansion in which $k'$ labels are open and $2p$ contract
is bounded by the corresponding term in
$(s_R+b_R/(u h^2)+u)^k$, $u=\sqrt{b_R}/h$,
$k'+2p=k$, with $h=h_{s+1}$. Each legal ordered matching
occurs in that expansion before dropping the target tests.
Hence no $k!$ or extra trace of the identity is paid.
If a path crosses a diagram seam its signed permutation in the
chosen root basis has absolute column sum one. For the two
weighted matrix sums the same sum over **all lifted paths**
dominates the periodized one, including repeated endpoints.
A derivative of order $m\le J_s+1$ on a product of $k$ factors
makes at most $(1+k)^m$ assignments. If an altered derivative
constant costs more than its unaltered one, charge the larger
constant only on the at most $m$ affected factors. Extra path
powers use the spare length rate, and any polynomial in $k$
uses a fixed fraction of the gain per label. This calculation
also applies at $J_s=J_{s+1}-1$. Results per site on a cover
are summed over $|\mathcal O|n_s^4$ sites only when computing
a total scalar.

For a one-site sum $B$ of majorants with a spare cover exponent,
the connected sum meeting one site with at least $m+1$ vertices
is bounded by

$$
 B\frac{[4(2b+1)^4B]^m}{1-4(2b+1)^4B}.
$$

In fact a vertex of cover $n$ with $q$ children costs at most
$(2b+1)^{4q}n^q$, and $n^q e^{-n}\le q!$. Ordering the children
uses this factorial with the original exponential divisor.
A depth-first walk gives at most $4^k$ ordered trees on $k$
edges. Apply this twice, to selected connected terms and then
to the logarithm and the correction for exclusions. In the second
operation expand the negative of excluded clusters once and merge
by intersection with the original disjointness and coverage
tests. A changed mask keeps its difference on the old domain,
passing through the union for nonnested masks. It meets a flag.
Increasing flagged weights by $e^{c S_y^2}$ for a smaller $c$
before applying the tree bound and undoing that increase once
gives the final exceptional estimate. This use of the exclusion
rule precedes all moment extractions.

## The inherited terms and two cumulants

Suppose $\|E_{s+1}\|=\eta\le16w_s$, $\|K_{s+1}\|\le16w_s$,
with the short zeros below. Use the bare initialization instead
at the top. The elementary hit estimate after local integration
is $p_s\varepsilon$ for the regular logarithm. In detail, the
weak link Taylor remainder carries at least one power of
$\varepsilon$ with its profile factors. For the window ratios,
differentiated precision rows and remote guards use respectively
(10.25), (10.17)–(10.23) and (10.30) on the same marginal.
The square exponential and endpoint-polynomial bound
[of the complex step, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md)
use the square root of the ratio envelope per selected difference
and count a repeated endpoint twice. The remaining ratio weights
are summable at a smaller length rate. Its tail and seed estimates
apply because $y^C(e^{-c'_j b_s}+e^{-c'_j S_y^2/(1+b_s)^{C'_j}})$
tends to zero for each required $C$. No replacement of a signed
coefficient by its modulus is made in either logarithm.

At $z=0$ distinguish one $E$ occurrence before estimating
differences. For $\eta>0$ increase the $E$ majorants to
$\epsilon_*/\eta$ times their values and other small majorants
by $\epsilon_*/\varepsilon$, with $\epsilon_*$ the reciprocal
of a sufficiently large fixed polynomial in $1+b_{s+1}+S_y$.
The two tree thresholds remain below $1/2$. A nonprincipal
occurrence has another small vertex, a cut tail or a seed.
Undoing the corresponding increases bounds the sum by
$p_s(\eta^2+\varepsilon\eta)\le p'_s\varepsilon\eta$.
It vanishes at $\eta=0$. Likewise at $E=z=0$ grade exceptions
by three and regular Taylor vertices by their weak order. Cauchy
on the grade disk of radius $\epsilon_*/\varepsilon$ bounds
the orders beyond the first two by $p'_s\varepsilon^3$.
The exponential divisors give the mean of the first two orders
and half the second cumulant of the first order, including the
diagonal in the ordered pair sum.

For the **one** inherited principal vertex apply
[the derivative and moment argument §§5–6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_order_integration_dec26.md)
at a fixed output anchor. The full leading incoming direction
cost is bounded by

$$
 C_j(t_s/t_{s+1})
 \frac{(1+d(o,e)/R)^{J_s-2}}{(1+d(o,e))^{J_s-2}}
 \le 2C_j .
$$

Higher sensitivities of the tree lift or a differentiated marginal
bring $C'_j t_{s+1}$ and the summable length and support powers.
For cover $n^3\ge R$ the spare exponential pays $R^5$.
For short supports count $R^4$ anchors. Four or more open letters
cost at most $C_j R^{4-6}$ after this count, and each contraction
has gain $b_R/h^2\le R^{-j-3}$. The two other cases require zeros.

* For the scalar remove its constant and the Hessian on affine
  potentials. The first derivative vanishes by color invariance.
  In the radial expansion of November (13.6)–(13.13) the constant,
  linear and remaining parts of a scaled potential cost
  $C_j/R,C_j/R^2,C_j/R^3$. A constant link variation at first
  order is a gradient. The scalar Hessian and its polarizations
  then leave only orders of total cost at least five. At degree
  two the least remaining powers are $2+3$, at three they are
  $1+1+3$ and $1+2+2$, at four $1+1+1+2$. For five or more use
  the first sensitivities directly. In derivatives through four
  the first Gaussian variation integrates to zero by evenness,
  the next costs $C'_j(1+b_s)^{C'_j} S_y^{-2}$, using at most
  six input derivatives. Thus the leading anchored gain is $C_j/R$.
* For two open letters first transport to their old anchor, using
  the inverse paths in the ends. The linear constant-field change
  vanishes by a site-linear gauge fixing the root. Each curl
  gains $R^{-2}$ against the two-end cost $R$. In the flat
  projected kernel the short constant and first moment vanish
  **after** summing translations. On that sum replace translation
  by $z$ with $T_z-1-\sum_{\substack{\mu\\\mathrm{axes}}}
    z_\mu(T_{e_\mu}-1)$, where $T$ is translation on fine sites.
  At shift length $r\le R$, telescope twice. The product of
  the reverse end and twice-differenced forward end costs
  $C_j R^{5/2-3/2-2}=C_j/R$ per difference. For $r>R$ use
  $R(1+r/R)^P+R+r\le C_P(1+r)^P/R$, $P=J_s-2\ge2$.
  This spends only the available position power. Signs of
  lifted windings multiply before periodization.

The physical-domain hypothesis for both uses is the protected
branch of [the common field](frame.md), on which there is no
comparison change or clipping in the joint Taylor germ. Elsewhere
one uses the full seed or tail estimate. This gives the
inherited difference bound $(C_j/R+o(1))\eta$ with a delay
uniform at the indicated index. It is an anchored bound before
converting to hits.

For the two low orders remove the pure gauge jets by November
(14.3)–(14.5), (15.2)–(15.6) on the same tree. If $W_1,W_2$
are the homogeneous link terms of the occupied difference
(including the scalar) and $R_3$ the positive classical cubic,
the extra terms in the logarithm with positive sign are

$$
 {\mathbb E}(W_1+W_2)-\beta\,\operatorname{Cov}(W_1,R_3)
                        +\tfrac12\operatorname{Cov}(W_1,W_1).
$$

Use bilinear covariance on the joint variables. Each pair costs
$C/\beta$ with the real covariance matrix $C$ and removes two
degrees. At power $r=-1,0,1$ of $\beta$ keep degrees through
$2+2r$. The remainder is bounded by
$C'_j(1+b_s)^{C'_j} y^r t_s^{3+2r}\le p_s\varepsilon^3$,
also on normalized differentiation. At $r=-1$ keep all slots
of the constant. Its paths use flat covariance and free rows.
Positive derivatives on their transport have a compensating
$t_s$. Thus this term costs
$C'_j(1+b_s)^{C'_j}\varepsilon^2$ **without** a free $S_y$.

For the rest apply [the mixed stationary subtraction §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_order_normalization_dec26.md).
At fixed trees the disconnected degree-four term cancels.
The contracted gradient of the cubic at zero is a color-invariant
linear functional on a simple ideal, hence zero. Denoting the
quadratic mean by $\nu_2$, the stationary pullback by $a_2$ at
that order and the classical residual after the affine square
by $R_{\rm int}$, integration by parts gives

$$
 (\partial W_1)\nu_2-(\partial W_1)C(0)\partial(R_{\rm int})_3
             =(\partial W_1)a_2 .
$$

This is the second-order equation obtained by differentiating
the stationary force once beyond the linear solution. In a
covariance of conditional means the ideal first-root sum is
independent of root-fixed tree choices by gauge covariance.
Subtract it before summing the second root. Only intersecting
inspection regions remain, at most $C'_j(1+b_s)^4$ positions.
In fixed-tree contractions the connecting pair already sums the
second position. Restoring omitted lengths costs
$C'_j(1+b_s)^{C'_j}e^{-c'_j b_s}$ by the two Gram expansions.
The surviving linear and quadratic terms are the actual
stationary graph and scalar differences. The winding discrepancy
uses [the recovered rate](history.md). The total remaining
anchored cost with $E=z=0$ is bounded by

$$
 C'_j(1+b_s)^{C'_j}\varepsilon^2+p_s\varepsilon^3.
$$

Since $\varepsilon^2/w_s=\sqrt{x_s/y}/S_{x_s}$, the preceding
estimates give a regular correction of norm at most $C_j w_s/R$
before fitting and a packing of hit at most
$C'_j e^{-c'_j S_y^2}$. Every index-dependent small error here
can be made smaller than a prescribed fraction of $1/R$ by
the same delay. All arguments are at fixed masks on holomorphic
trial lines. The two absolutely convergent connected sums, also
on a doubled activity disk, continue the exact finite expansions
from zero activity.
