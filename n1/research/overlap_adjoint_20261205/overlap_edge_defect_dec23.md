# First physical overlap breaking on the elementary hierarchy

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap E07.1 at E10, C14 and D02. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the physical weights (1)–(2), path and mass interval](overlap_edge_target_dec23.md)
and [the actual Ward definition (1)–(20)](ward20_current_and_defect.md).
In particular $m\ge\beta^{-1/4}$ even when the bare mass tends
to zero. None of these estimates takes the massless vacuum limit.

## 1. The complete insertion

For a site $x$ and positive direction $\mu$ denote by
$\mathcal X_{\mu i}$ the sum of the outgoing derivative
$X_{(x,\mu),i}$ and the incoming derivative in the transported
color direction, exactly as in Ward (2). Let
$E_\mu^i=(g^2/2)\mathcal X_{\mu i}\log\prod_{p\ {\rm faces}} W_\beta(U_p)$
be the full gauge force, including $w$. Use the original Euclidean
gamma matrices and $\gamma(F)=\gamma^{\rho\sigma}F_{\rho\sigma}/2$
with spacetime contraction by the Euclidean metric. The current
$S_\mu$ pairs $\gamma(F)\gamma_\mu$ with $\lambda$ by the
adjoint metric. Ward (15) and (18) give the following reading of
the **whole** breaking (17):
$$
 \begin{aligned}
 B(x)={}&-\partial^{c\mu} S_\mu(x)
       -\gamma^\mu E_\mu\cdot\lambda(x)
       +2\gamma(F(x))\cdot(D_m\lambda)(x)\\
    &-\frac{g^2}{4}
       \sum_{\substack{\mu\ {\rm axes}\\i\ {\rm orthonormal\ colors}}}
        \gamma_\mu\lambda_x^i
                   [\lambda^T C(\mathcal X_{\mu i}D_m)\lambda].
 \end{aligned}                                                       \tag{1}
$$
The central difference here is in fine steps. The incoming
coefficient of $\mathcal X$ multiplies the derivative, and each
derivative of $D_m$ is $(1-m)$ times the full derivative of the
half overlap. The last term has the positive-exponent sign.
Combining the linear terms of (1) via Ward (6) recovers the
explicit mass, kinetic mismatch, Bianchi, product and force
errors of (17). No continuum spinor reduction has been made.

Evaluate the equation assignments first. In field order the
left derivative of an ordered product uses the signs $+,-,+,\ldots$
on its successive gluinos and a factor $-C^{-1}$ contracting the
equation, with its path and weight. The joint quadratic
subtraction cancels all equation–equation pairs. Thus an equation
assigned to the middle term involving $D_m$ retains the **kernel**
between its site and $x$. In the cubic all three assignments are
retained, including the residual two-row contraction after a single
hit. The gap ensures that the smooth weighted Ward expressions and
Gaussian identities are well defined at every cutoff used.

## 2. Local contacts

Use $P=\lceil\beta^{14}\rceil$ of the target and the close-path
condition of [placements §2](overlap_edge_placements_dec23.md).
For an explicit clover at $u$ and an ordinary site $v$ close along
their paths, apply the first-degree test operation
$$
      \mathcal P_{uv}\Phi=
         \left[\Phi+a(u-v)\cdot\partial_{X_u}\Phi\right]_{X_u=X_v},
                        \qquad X_v=a v.                            \tag{2}
$$
Positions in the difference use the common cell lift. Use the
sum over disjoint allowed pairs with coefficient $(-1)$ per
pair, including the empty choice. Evaluate any derivatives on the
original independent arguments before restriction. The operation
is on the spectator test before matching equations.

For a breaking only, additionally allow one triple. An equation
at $v$ has been assigned to one of the slots of (1) at anchor $x$.
Require $|v-x|_\infty\le\lceil\beta^7\rceil$ and that this equation
and the explicit clover at $u$ be close along their paths. Include
$-\mathcal P_{uv}$ leaving $x$ unchanged, with the ordinary
operations disjoint from it. Only one triple may use the same
breaking. This rule uses the actual signed slot assignment after
expanding the finite polynomial, including all choices of hits
in a cubic. Denote by $H_B$ the resulting integrated coefficient,
including $h(W)$, and by $H_{\rm contact}$ the difference of the
coefficient with ordinary operations alone and $H_B$. Let $H_S$
denote the current coefficient with the ordinary operations alone.

The two path tails in an operation have total length at most
$100P$ after their common prefix. No outside transport is
altered. All three physical positions of a triple are within
$a(100P+\lceil\beta^7\rceil)$ of one another. The terms with
a more distant kernel hit are **kept**, and are negligible by
[segments (1)](overlap_edge_segments_dec23.md). There is no Taylor
operation at all when $n=0$. There is no clover–clover prescription,
nor any triple on the current. The correction removed from (1)
appears explicitly in [the Ward identity](overlap_edge_ward_dec23.md).
The [unsubtracted pole](overlap_edge_pole_dec23.md) tests its necessity.

## 3. Bounds on the physical test ball

Use the $C^M$ order of the target, and $D$ for fixed exponents
which can grow with the degrees. On this common sequence, for
each fixed $k,l,n$,
$$
 \boxed{\begin{aligned}
  |H_B|&\le C\left(g\,\mathbf1_{k=l+3}+a\beta^D\right)
                         \|h\|_\infty\|\Phi\|_{C^M},\\
  H_S&=\left(\int h\,dg\right)\mathcal J_S(\Phi)
                         +o(1)\|h\|_\infty\|\Phi\|_{C^M}.
 \end{aligned}}                                                       \tag{3}
$$
Here the equality in the second line specifies the norm of the
error. The limiting $\mathcal J_S$ is zero unless $k=l+1$ and
$n$ is odd. For a nonzero term use the signed mixed matching
of [placements §4](overlap_edge_placements_dec23.md), now with the
current gluino as an additional ordinary partner in its actual
position. At its common site with an equation keep the current
clover with the matrix $\gamma^{\rho\sigma}\gamma_\nu$ for
each positive plane. Pair this clover and all the explicit
ones by the same $K(p,q;0)$ rule, keeping the spin multiplication
in this order. Thus the current is measured with a contact even
though the breaking tends to zero. The no-front reading with
the ordinary operations still has the limit of placements (3).

We prove the estimates next. All placement estimates allow the
bounded deterministic multipliers from (2) and their products
by the stated derivative norm. A *single* eligible pair isolated
from other choices on its two labels supplies a factor
$C (aP)^2$ from $1-\mathcal P_{uv}$, by Taylor with remainder,
including when multiplied by disjoint operations. The same is
true of a unique triple disjoint from every ordinary operation
on its clover. One needs no factor from an operation with competing
choices.

## 4. Counts with at most one hit

Let $q$ equations hit the inserted current or breaking and put
$p=l-k+q\ge0$ for the unmatched ordinary labels. Every other
equation has an ordinary partner, with free $a^4$ sum and canceled
paths. The restriction that a matched ordinary site is eligible
with some explicit clover costs $C\beta^D b^{-4}$, since that
site is then within $100P$ of its partner clover. One may sum
these matched sites last: their paths have canceled and they
obstruct no segment. Without this restriction each paired
quadrature is bounded. Thus competing prescribed operations with
already matched labels may be discarded at this cost in the
bounds below. No operation is required for the no-front formula:
the same argument and placements (1) prove its assertion also
with (2).

For a fixed placement first use [segments §1](overlap_edge_segments_dec23.md)
to localize. Every local entry or fixed number of contractions
costs at most $C\beta^D$ in integrated absolute value, by the true
mass lower bound and the separate gauge moment estimate. The
truncations cost less than every inverse power after all sums.

* At $q=0$ the residual current or breaking contains an odd number
  of slots. It must pair with at least one remaining ordinary label.
  Thus $p$ is odd and positive. After choosing all $p+n$ free
  positions, $x$ has at most $C\beta^D$ choices by the propagator
  range and locality of every slot in (1). It introduces no extra
  transport to a corner. The $p+n$ endpoints obey placements (1)
  with an extra factor $b^{(1-p)/2}$ for the breaking, or
  $b^{-(1+p)/2}$ for the current. The first exponent uses
  $a^{-1/2}$ for the breaking and the additional $a^{1/2}$
  per ordinary label.
* At $q=1$ the assigned equation site $v$ determines $x$ up to
  $C\beta^D$ choices. Now $p$ is even. There are $p+n+1$
  endpoints, the extra one the equation transport to the corner.
  Its weight combined with (2) of the target is $a^1/g$ for
  the breaking and $a^2/g$ for the current. Relative to placements
  (1) the additional factor is $b^{1-p/2}$ or $b^{-p/2}$,
  respectively. The full local tensor with its one exposed color
  is an adjoint at the assigned site, by gauge covariance of
  (1) and of the contraction.

In both counts the positions of $x$ and all local summation offsets
can be chosen in bounded polynomial lists around already counted
sites. The segment argument only excises their local neighborhoods.
For $q=0,p=1$ and $q=1,p=2$ in the breaking there is no power
saving yet. Retain only the loss-free two-cycles in placements (1).
Using the one-coordinate exclusions and projections there costs
$C\beta^D/b$. In the remaining exact pairs the number of endpoints
which are not explicit clovers is odd, respectively one and three.
Thus some such endpoint is paired with an explicit clover. This
is an isolated eligible ordinary pair or triple: distinct surviving
pairs have separated $y,z$ by the two-coordinate exclusion, and
matched ordinary contacts have already been handled. The factor
$C(aP)^2$ suffices. Larger $p$ in either case already gives a
full inverse power. For the current only $q=1,p=0$ remains at
order one. Its equation selects the site of the current gluino
exactly. Combining the weights gives the curvature weight of
the target. Placements (3) now gives precisely the claimed
$\mathcal J_S$, retaining all ordering signs.

## 5. The possible pole at one hit

For $q=1,p=0$ in the breaking one must gain **two** powers in
placements (1) to obtain the first line of (3). When the assigned
equation has no close clover use placements (2), after removing
the sum of distant hits by segments (1). The full marked local
tensor in §4 is covariant, including its two-row remainder when
the hit is in the cubic. With a unique close clover use
$1-\mathcal P_{uv}$, gaining both powers up to the allowed
polynomial. Any matched ordinary conflict is already covered
by the four-power gain.

With two or more close clovers at least three endpoints are within
$200P$ of one another. If the loss in placements (1) is below two,
there are only two-cycles and at most one noncycle position.
In the case of two distinct cycles in the close group, two free
cycle anchors must lie within $C_s P$, losing four powers.
Otherwise a noncycle position must be within $C_s P$ of a cycle
anchor and its count decreases from $C b(1+A)^4$ to a polynomial
in $P$. Together with the original noncycle loss this gives two
powers. This proves the required bound in all cases. In particular
$k=l+1$ has a bound $C a\beta^D$ on the test ball.

## 6. Multiple hits in the actual nonlocal cubic

For $q=2,3$ only the final term of (1) contributes.
Select $x$ first, at cost $C b^4$. The assigned sites are within
polynomial distance of $x$ by segments (1). At $q=2$ the remaining
cubic slot must be paired with an ordinary label. Select that
ordinary site within the propagator range. Its paths and the
two assigned paths are now fixed for the other endpoints and may
serve as additional paths to the sink of placements (1).
The net power from the selected labels is
$b^4 a^{3-1/2+5/2}\le C/b$. Every remaining ordinary label supplies
an additional $a^{1/2}$ besides that count. This proves the bound.

At $q=3$ the product of the assigned powers and the anchor power
is $a^4$, with an explicit $g/4$ from the cubic after its physical
normalization. The other endpoints obey placements (1) with the
fixed paths added to the sink. Positive even $p$ supplies a full
power. For $p=0$ discard every loss, including the one-coordinate
exclusions on clover pairs. Require the $y,z$ of a clover cycle
to stay at distance more than $C_s P$ from those of the assigned
sites, at cost two powers as the anchor is selected first. Thus
their final runs cannot be used by any assigned path. The clovers
again project to exact paired scalar dots. Their absolute sums
have bounded moments by [clovers §3](overlap_edge_clovers_dec23.md).
At fixed $x$ the sums of absolute coefficients over all three
assigned positions are bounded: one slot is at $x$ and the two
others use the summable derivative of segments (1), with at most
two incident marks per direction in the displayed force. All
remaining transport matrices have norm one. No inverse matrix
remains from the cubic. Consequently the absolute bound here is
$C g$ on the test ball, without a growing polynomial multiplier.
This contribution requires $k=l+3$. There are no further hits.
This proves (3).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
