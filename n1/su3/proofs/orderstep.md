# The integrated step with increasing differentiability

OpenAI Codex, 2027-01-01. Use [the history](orders.md),
[the higher-derivative calculation](../../research/overlap_adjoint_20261205/overlap_order_integration_dec26.md)
and [the schedule](../../research/overlap_adjoint_20261205/overlap_schedule_step_dec26.md).
Here are the domain and estimates in the octet metric.
The pure step inputs are the estimates of §§10–15 and
[§16.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=194)
under the conditions checked in stationary and orders.
Only a single step needs its stipulated finite orders.

## 1. Scales

On level $s$ replace the direction and distance powers
two of startup §1 by $P_s=J_s-2$, the derivative order
six by $R_s=J_s+1$ and use $h_s$ per slot. In particular
the weight is $(1+d_o(I))^{P_s}$ on the farthest slot
of a list $I$ and the directions are bounded at $e$
by $t_s(1+d(o,e))^{P_s}$, $t_s=\tau(y_s)$. Retain
assigned anchors also in exceptional terms and use
only their values. Write
\[
 w_s=t_s/\sqrt{y_{s+1}},\quad d_s=(\log y_s)^{1/100}/S_{y_s},
 \quad L=L_{s+1},\quad j=J_{s+1},\quad y=y_{s+1},
 \quad g=y^{-1/2},\quad b=b_s .
\]
Use the next scale of the continued schedule in $w_N$.
At $s+1\to s$ use $h=h_{s+1}$ at both ends, then
decrease to $h_s$. Require $1\le h_{s+1}/h_s\le2$
and $b_L/h^2\le L^{-j-3}$ on the signed contraction
cost of inherited §1. After choosing the ratios and
neighboring caps choose increasing fixed weights at
each index above its finite requirements. Increase
them at the end of each constant interval by factors
at most two until reaching the next weight, lengthening
the interval by this finite amount. Thus the norms
are specified even inside that increase.

Choose $Q_s=32\cdot3^{k(J_s)}$ nondecreasing with
$q_{g,s}=2\pi/Q_s\le e^{-L(J_s)}$, $q_{f,s}=q_{g,s}/2$.
Take $n_s\ge Q_s$ of the same ternary form, so
$n_s/Q_s$ is odd. Both axial gauge and diagonal AP
wave tests exist. Require $Q_s\le b_s$ by delay.
For each finite list of constants after the ratio
choice, including inverse rates and positive margins,
enlarge the entrance threshold to bound their costs
at both ends by $(1+\log\log y_s)^{1/10}$. Thus for
any of the required fixed products of scale polynomials
$p_s=C'_j(1+b_{s+1}+S_y)^{C'_j}$ one can take
\[
 \log p_s\le(1+\log\log y_s)^3,\quad
 C'_j(1+b_{s+1})^{C'_j}\le S_{y_s}^{1/10},
 \quad p_s y_s^{-\epsilon}\le y_s^{-\epsilon/2}                    \tag{1}
\]
for the required positive powers. Take $b_{s+1}\le2b_s$,
$t_s/t_{s+1}\le2$ and $w_{s+1}\le w_s$. These choices
are compatible with orders §4 by the positive logarithmic
increment of $y_s$.

## 2. Uniform bounds from one integral

Take the trial inputs of components (1) with $16w_s$
as the allowance for each regular and exceptional list.
Use the short zeros of inherited (1) and the same
scalar conditions there. The new norms in §1 give the
following changes to startup, components and cumulants.
Here $A$ can be any of the finitely prescribed outgoing
cover exponents fixed before the ratio, including all
intermediate losses.

* On the bare level $\beta_{\rm bare}=\beta_N-6\kappa$.
  The contribution of $m'$ flagged sites has price
  $\exp[(-3S_{y_N}^2/64+288\kappa)m']$ before the
  grouping cost of startup §2. The factor $288$ uses
  at most 24 faces per site and the bound $e^{12\kappa}$
  there. On good faces all fixed derivatives of the
  smooth collar in normalized directions retain its
  fourth order, since an order $q\ge4$ differential
  already has $q$ weak factors. The pure terms use
  Lemma 16.1 at the new orders with the same valuation
  and selector estimates. Dividing the regular bound
  of startup §2 by $w_N$ costs at most
  \[
  C'_j(1+b_N)^{C'_j}\sqrt{y_{N+1}/y_N}
    (y_N^{-1/2} S_{y_N}^4+y_N^{1/2} S_{y_N}^2 e^{-c'_j b_N}
                            +y_N^{-1}S_{y_N}^3).
  \]
  This tends to zero on increasing the entrance thresholds.
  All short conditions hold and the bare projection is
  kept in the actual comparison of orders §2.
* For the output orders $P=P_s,R=R_s$ the incoming
  derivatives and slot moments suffice by monotonicity.
  A differentiation of paths and inverse kernels of
  total length $l$ costs at most a fixed multiple of
  $(1+l)^{(P+1)(R+2)}$ by moving the distance factors
  to the anchor. For inverses one uses at most $R+1$
  inverse factors and at order $k$ of a geometric
  series at most $(1+k)^R$ placements. Pay these
  powers by a rate decrease and (1). A projected
  support of cover $n$ with $d$ slots and attached
  length $l$ has cover $\le C_j(n/L+l/b+1+d)$ by
  walking the projected cover with connecting paths.
  Use the pre-ratio choice for $n/L$, the entrance delay
  for $l/b$, and the open or contracted gains below
  for the slot costs. Merged strong comparisons use
  their entire original incidence sets as in changes
  §3. The extra powers for value-only position weights
  there cost a polynomial in diameter.
* Every hard read stays held as in components §4.
  The retained marginal on $m\le C'_j(1+b)^4 n'$
  real coordinates, $n'$ the full component size,
  has absolute mass $\le\exp(9m/(1+\log y)^{60})$.
  This includes every crossing row and the eight real
  components per independent Lie coordinate set. At
  fixed held link the differentiated scaled logarithm
  through order $R$ costs $C'_j S_y(1+b+n')^{C'_j}$
  by the interior chart. A log density differential
  is a trace or a quadratic in the Gaussian coordinates,
  with inverse compression uniformly bounded. Thus the
  ratio of a derivative of the full marginal to itself
  costs $C'_j(1+b+S_y+n')^{C'_j}(1+|Z|)^{2R}$.
  The real Gaussian two-norm of the last factor costs
  $C'_j(1+m)^R$ by expanding moments of $\sum Z_i^2$.
  This cost occurs once per component. On the covariance
  ratio series keep the gain $\sqrt{b_\gamma}$ of
  components §4 by absorbing the differentiated quadratic
  factors with their weights into the additional diagonal
  tilt. Choose its initial smallness for the new orders
  so the tilted covariance has norm below $1/2$.
  The diagonal log determinant costs
  $C'_j\sum_\gamma\sqrt{b_\gamma}$ also with the new
  orders. Only distinct tested Gaussian coordinates
  furnish tail gains. At a seed the losses per entry
  in the exponent are bounded by
  \[
    C'_j[b^6(|\beta|t_{s+1}^3+t_{s+1}e^{-c'_j b})
                              +(1+b)^{C'_j}(1+\log y)] .
  \]
  These and any fixed differentiated polynomial costs
  fit in the reserved fraction of $c'_j S_y^2$ by (1).
  Integrated regular derivatives require no derivative
  of a hard predicate.
* Consequently both connected expansions of components
  §5 have the same estimates with the enlarged $p_s$.
  Indeed product differentiation costs a polynomial
  of degree at most $R$ in the vertex and slot counts.
  The cover and occurrence reserves pay it. In the
  signed contraction sum a temporarily freed pair costs
  at most $2\sqrt{b_L}/h$ in the individual choice sum,
  while an open end costs $C_jL^{-3/2}$ by orders §2.
  The latter has reverse sum $C_j L^{5/2}$. On a
  differentiated occupied Taylor term of order $i<3$
  expand to remainder order $3-i$, and for $i\ge3$
  retain the actual $i$ weak factors. This gives the
  three-power estimate without increasing the old
  derivative order. Thus the nonprincipal cost involving
  the incoming $E$ is $\le p_s g\|E\|$, the forced
  hit bound is $C'_j e^{-c'_j S_y^2}$, and after the
  first two cumulants the regular remainder at zero
  wave without $E$ is $\le p_s g^3$.

In the latter comparison the actual adjacent flat graphs
agree by orders §1. Use cumulants (2) including the
negative cubic covariance. In powers $\beta^r$ retain
degrees through $2+2r$, $r=-1,0,1$. Removing profiles
costs $g^{-C'_j}p_s e^{-c'_j S_y^2/(1+b)^{C'_j}}$
and the Taylor remainder costs
$C'_j(1+b)^{C'_j} y^r t_s^{3+2r}$.
Both fit $p_s g^3$. The $\beta^{-1}$ term retains
only unscaled flat coefficients. The stationary
subtractions and the two tadpole and disconnected
cancellations of cumulants §1 apply unchanged:
an invariant single octet vector vanishes and the
product of expectations is subtracted in the covariance.
The trace used there is the full octet trace. The
new symmetric trilinear does not give an invariant
vector. Finite tails cost fixed powers times
$e^{-c'_j b}+e^{-c'_j n_s}$ by orders §§3–4.
The net regular generated bound is therefore
$C'_j g^2(1+b)^{C'_j}+p_s g^3$ without an $S_y$
power on $g^2$.

## 3. Inheritance at precisely the available moment

For the principal singleton apply the guarded Taylor
paths of inherited §§1–2. In old direction units
the first sensitivity costs at most
$C_j(t_s/t_{s+1})(1+d/L)^P/(1+d)^P$ at distance
$d$ from its anchor. Use this as a bound on a whole
direction. Errors and higher sensitivities gain
$t_{s+1}$ times a polynomial in $1+b$, cover, slots,
attached length and Gaussian norm. A positive
derivative on the covariance at fixed $Z$ gains
the same factor. Thus for $d'$ letters the leading
cost before the input exponential discount is at most
$C_j e^{C_j A n/L}(C_j L^{-3/2})^{d'}$.
For $n^3\ge L$ the spare exponential pays $L^5$.
With $L^4$ preimages four open letters give $C_j/L^2$
and a contracted pair costs $C_j L^4 b_L/h^2$.
Only the mixed type can occur for an uncontracted
neutral pair since $2,-2$ are nonzero modulo six.

For a short scalar at orders zero through four the
linear noise term integrates to zero by evenness.
The remainder costs the two additional old derivatives
through six and $C'_j(1+b)^{C'_j}/S_y^2$. The
deterministic constant, affine and remaining directions
have orders $1,2,3$ in $L^{-1}$. The cancellation of
orders below five is inherited §2, using vanishing on
constant gradients and the affine Hessian. At five
and higher use the actual derivative with at least
five linear sensitivities or one of the error gains.
For the two-slot term transport to the anchor before
varying the argument. Its change from identity costs
$C_j L^{-2}+C'_j(1+b)^{C'_j}(t_{s+1}+1/S_y)$ by
the constant gradient zero and the same paths. At
derivative order at least two use the product of the
two first sensitivities directly. No derivative beyond
$R$ is taken on the input.

In the remaining flat sum align masks and lifted paths
as in inherited §3 with all indicator corrections.
The extra powers in those errors are paid by (1) and
the length gains. With $J(z)$ the inverse transform of
the **projected** short kernel of inherited (1),
\[
 h^2\sum_z(1+|z|_1)^P\|J(z)\|\le C_j\|E\|.
\]
Indeed average over the first site by translations,
counting each occurrence once and using
$|z|_1\le8d_o(I)$. The band kernels have exponential
moments by orders §1. The two moment zeros allow
$T_z-1-\sum z_\mu(T_{e_\mu}-1)$ on the second end.
With $i\le2$ differences at shift $u$ the two-end
sum over the first fine site and output displacement
weighted by its $P$th moment costs at most
$C_j L^{1-i}(1+|u|_1/L)^P$ by the two sums of orders
§2. For $r=|z|_1\le L$ two telescopings cost
$C_j r^2/L$. For $r>L$ bound the three pieces by
$C_j(L(1+r/L)^P+L+r)\le C'_P(1+r)^P/L$ since $P\ge2$.
This avoids any demand for a $(P+2)$nd moment.
Restore the slot weight. Altogether the old regular
term costs at most $(C_j/L+o(1))\|E\|$, where the
error is below $L^{-j-2}$ by delay. The leading
constant in this last estimate precedes the ratio.

## 4. Reentry and inversion

For the output short test use $m=\lceil L(J_s)^{1/3}\rceil$,
even when the incoming ratio is larger. Require
$A m\le L(J_s)$ and $10^3 m b_s\le b_s^2$ by the
pre-ratio and delay choices, respectively. Sections
2–3 give $\|F(0)\|_A\le C_j w_s/L$ before the wave
and kinetic adjustments since $g^2/w_s\le1/S_{y_s}$.
Use kinetic §§1–2 on the actual output band.
The projection derivative has the same four matrices
$T_\mu$. The trace prefactor is $1/4$ since
$(1/4)\cdot8\cdot(1/2)=1$. With $|z|\le g$ the
flat comparison $\mathcal D$ has norm $\le C_j h^2$,
$|1+W(\mathcal D)|\le C_j q_{f,s}$ and
$\|F(z)-F(0)-z\mathcal D\|_A\le p_s g|z|$ by
subtracting the lifted flat scalar and graph on
the projected displacement, with the derivatives
of §2. Use the radius $32 C_w C_j w_s/(Lh^2)$,
where $|W|\le C_w/h^2$ in dual norm. The fixed point
of $z+W(F(z))$ has derivative bound $3/16$ on the
half disk by kinetic (3) and (1) here. Its value
$z_s$ kills the full reading. The duplicated lifted
wave correction costs $\le C_j e^{A m}(q_{f,s}+e^{-A m})
\|F(z_s)\|_A$ and restores the short projected zeros.

For scalars do the constant and Hessian extraction
of kinetic §§3–4. The unit response at the mesh sine
is bounded below by the metric and
$2\sin^2(q_{g,s}/2)/q_{g,s}^2\ge2/\pi^2$.
The affine errors and periodic resets there apply
since $n_s/Q_s$ is an integer. Thus the small sine
correction costs at most
$C_j e^{A m}(q_{g,s}+e^{-A m})\|E_1\|_A$
when put at cover $m$. Include clipped price
differences on the actual selectors, including
the negative terms at failed masks. Their preliminary
hit is bounded by $C'_j(1+b)^{C'_j}(w_s+
 |d_{\rm loc}|+|d_q|)$, tending to zero by (1).
The result with fixed large pre-ratio thresholds is
\[
 \begin{split}
 \beta_s&=\beta_{s+1}+u_{g,s}+u_{f,s}-\Delta_s,
 &|\Delta_s|=|d_{\rm loc}-d_q|&\le C_j w_s/(Lt_s^2)\le d_s,\\
 \|E_s\|+\|K_s\|&\le w_s/1000,
 &h^2 |z_s|&\le C_j w_s/L,\\
 |u_s-u_{s+1}|&\le C'_j(1+\log y)n_s^4 . &&
 \end{split}                                                       \tag{2}
\]
The last estimate counts $4n_s^4$ link normalizers
and $(3L^4+1)n_s^4$ non-tree fine links with eight real
coordinates each, the flat Gram and short constants.
Each incoming test used the same fine array for its
column and comparison. Return to $h_s$ at no cost.

With $Z(v)=1+\log v$, $r_s=y_s/Z(y_s)^{30}$, take
$|\beta_s-c_s|<3r_s$ and retain any mismatch with
(2) separately. The updates are holomorphic there
with all indicators fixed. Delay so that
$400d_s Z(y_{s+1})^{32}\le y_{s+1}-y_s$.
The two elementary inequalities of trajectory §2
then hold with these $r_s,d_s$, and its simultaneous
map (3) has contraction at most $1/(400 Z(x))$.
This gives a real inverse for the bare reading
with derivative between $398/399$ and $400/399$
for terminal shift smaller than $r_0/8$. On a
shorter history use the same proof based at its
own initial center. Identification with the
original fitted **bare** values requires an
additional comparison between the integrations.
