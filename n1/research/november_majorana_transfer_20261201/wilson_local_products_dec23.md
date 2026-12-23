# Local gluino products at their physical dimensions

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana D03 at
E12 and E13. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Research in [November Majorana transfer](./).
Input main **00d1a3d875e79488892d25e3a7ff12dd6283150f**.
Use [the Wilson target, November increment and mass interval](wilson_current_products_target_dec23.md)
and the [local covariance (1)](wilson_current_products_polynomial_dec23.md)
as at **58fbe17b143d70fd1fec40529ddb268743a286e9**.

## 1. Missing estimate and fields

The earlier [unscaled patch estimate (4)](wilson_joint_current_hierarchy_dec23.md)
uses weight $a^4$ for a fixed polynomial. Even the scalar gluino
bilinear has physical site weight $a$, with a loss of three powers.
A singlet with several gluinos can also connect different current
pairs through different slots of the **same** test argument.

Use the same signed thermal cubes, same $Z_1$, $a=(36b)^{-1}$,
$\beta=4/g^2=4\log N$ and
$-\alpha_*g^2+(C_*+1)g^{2+4/29}\le m\le0$.
Retain arbitrary fixed numbers of the original equations, ordinary
gluinos and explicit clovers with their individual corner transports
and weights $a^{3/2},a^{5/2},a^2/g$. Retain the quadratic equation
subtraction. Use no optional ordinary–clover Taylor operations.
Allow any fixed list of **additional** singlet vertices, each at
its own position, with the following site factors:
$$
       a^{4-3q/2-2s}g^{-s}
          \ T\big(\lambda(x),\ldots,\lambda(x);F_p(x)^{[s]}\big),
        \qquad s=0,1,\quad 1\le q\le12 .                           \tag{1}
$$
Here $q$ is the number of ordered gluino slots. The bracket $[s]$
means omit the curvature slot for $s=0$ and use one clover on any
positive plane $p$ for $s=1$. The fixed multilinear tensor $T$
is invariant under simultaneous adjoint rotation of its color
arguments. Spin components and external indices can be chosen
freely. Sums on the six planes include the original current at
$q=s=1$. Besides all local singlet polynomials of the single
undifferentiated gluino field without curvature, this allows
the result of shifting one gluino into a curvature in any such
polynomial. The endpoint twelve is the number of independent
Grassmann generators at one site. Ordinary transported fields
are distinct from (1).

All operations below are on the independent smooth joint test
arguments in physical coordinates, evaluated on the common lift.
Use the zero extension outside a fixed box. Keep all terminal
observations of the target in the signed norm $\mathcal A_s$
(the subscript here is the Fourier weight, independent of (1)).
All Taylor operations concern test functions. No field is expanded
in its position or evaluated at a newly chosen midpoint.

## 2. A prescription on the original polynomial

Use the skew polynomial $P_L$ of the cited local covariance,
including its two-end color action and the spin signs. Take any
partial matching $H$ on the individual gluino slots of (1) and
the ordinary rows. It never uses an equation. At underlying
sites $x,y$ a chosen pair contributes the field-order entry of
$P_L(x,y)$ with the actual row projections, including $R$ on an
ordinary slot. Keep the original weights and any remaining
curvature at each vertex. Bring each chosen pair to the front
in its original order with the exterior sign, remove those two
slots and keep every unpaired slot. Whole pairs commute. Multiply
by the following operator on the test, and sum over $H$ including
the empty matching.

To define that operator take a subset $F$ of the edges of $H$.
Make a graph on the **original independent positions**, with
one vertex per factor, and edges joining the positions of the
paired slots of $F$. A pair internal to a single position is a
loop. Set $R_F=0$ if there is any loop. Otherwise use the product
of the following operators over the connected components of $F$,
with identity on unused positions. The subscript on $R_F$
distinguishes this test operator from a color path.

* A component consisting only of ordinary rows contributes
  identity. In fact it can only be a pair.
* On any other nontrivial component let $t$ be the number of
  vertices, $e$ the number of its edges with multiplicities and
  $z$ the number of vertices of type (1), **whether or not they
  carry a clover**. Put $j=3e+2z-4(t-1)$. At $j<0$ use identity.
  At $j\ge0$ use $1-T_j$, where, with $\bar X$ the arithmetic
  mean of these $t$ positions $X_i$,
  $$
     T_j\Phi=
      \sum_{\substack{0\le r\le j\\\mathrm{Taylor\ orders}}}
       \frac1{r!}\left.\frac{d^r}{du^r}
       \Phi\big(\ldots,\bar X+u(X_i-\bar X),\ldots\big)
                                                 \right|_{u=0}.     \tag{2}
  $$
  Move all the arguments of this component together as displayed.

The operator multiplying the partial contraction is
$$
             \boxed{\displaystyle
             C_H=\sum_{F\subseteq H\ \mathrm{edge\ subsets}}
                     (-1)^{|H|-|F|}R_F .}                          \tag{3}
$$
Here $C_H$ denotes an operator on tests, not the spin charge $C$.
An isolated internal contraction in (3) gives minus the identity.
For one current pair (3) is precisely the negative cubic jet of
[the current extension (2)](wilson_current_products_extension_dec23.md).
A current paired to an ordinary gluino also has a first-order
jet in this common scheme. Section 5 checks agreement of limits
with the earlier prescription. No vacuum expectation and no
inverse of a possibly singular fine matrix enters (3).

The coefficient (3) factors over vertex-disjoint components of
$H$ by summing independently over their subsets. A connected
component with at least two vertices has diameter at most
$2L(t-1)$ fine steps on its nonzero support, since each
$P_L$ has range $2L$. Every connected correction in (3)
contains a Taylor restriction on some subdiagonal there:
the identity terms cancel by inclusion and exclusion when
there is no loop. Internal loops are the local Wick subtractions
of individual fields and persist even at separated positions.
At separated **groups** of positions the rule therefore reduces
to the product of their own rules. For ordinary external paths
their assigned outside transport remains. All added link
dependence beyond those paths has vanishing physical range.

## 3. Limit and test norm

Let $d$ be the total number of independent physical positions,
$Q$ the total number of gluino slots in (1) and the ordinary
rows, and $k$ the number of equations. Take
$M=8d+3Q+4$. Write $H_{\rm loc}$ for the resulting signed
terminal density. Define $\mathcal J_{\rm loc}$ as follows.

1. Require $k=Q$. Match the equations to all $Q$ slots in
   field order. Use
   $(-1)^{k(k-1)/2}\operatorname{sgn}(\pi)$ for the permutation
   $\pi$ of the partners, and $+C^{-1}$ in equation-first spin
   order on each match. Identify the corresponding physical
   arguments. Each ordinary contact also gives the inverse color
   metric. At a vertex (1) contract $T$ with the assigned equation
   colors in order.
2. Each vertex with $s=0$ now has one independent four-volume.
   Each vertex with $s=1$ has one clover left, in the common
   corner frame of its equations. Pair these clovers together
   with all explicit clovers by the inverse color metric and
   [the six-plane entries $K_1(p,q)$](wilson_magnetic_cells_dec23.md).
   Require an even number of clovers. Identify paired positions,
   then integrate one physical four-volume per clover pair and
   per free ordinary contact. Sum with all tensor entries and
   signs. Use zero if any requirement fails.
3. Use product probability Haar in the observed variables.

Uniformly on fixed test supports at every fixed list of fields
and every fixed terminal exponent and Fourier weight,
$$
 \boxed{\displaystyle
 \mathcal A_s(H_{\rm loc}-\mathcal J_{\rm loc})+
 \mathcal A_s(H_{\rm loc}/H_\emptyset-\mathcal J_{\rm loc})
                   \le o(1)\|\Phi\|_{C^M}.}                       \tag{4}
$$
The second density uses the original vacuum density
$H_\emptyset$. All terms with an unhit gluino, after the indicated
cancellations, cost at most $C\beta^D a\|\Phi\|_{C^M}$
for fixed constants $C,D$. The estimate retains all zero sectors
of the original coefficients. The limit has no claim to be the
interacting physical operator algebra.

## 4. Proof at coincident positions

Apply the equation minor exactly, before any polynomial
approximation. On a surviving term all equations have distinct
partners among the slots not previously removed, with their
original positions. This follows from the
[ordered minor §1](wilson_joint_current_hierarchy_dec23.md).
Replace the remaining undivided coefficient by the vacuum times
its ordered Pfaffian using [polynomial (3) and §3](wilson_current_products_polynomial_dec23.md).
The arbitrary-power error survives all site and component sums
at each fixed degree, including the possibly negative powers
in (1). Each site tensor expands into finitely many entries,
each test operator has bounded norm on the claimed ball, and
the already inserted polynomial factors are specifically allowed
in that estimate. A fixed enlargement of the support suffices:
the matching edges carrying each Taylor evaluation already
have polynomially bounded range in fine steps.

Fix the full equation assignment and a complete matching $G$
on the remaining slots. Every subset $H\subseteq G$ may have been
chosen in (3), with the remaining edges obtained from the
Pfaffian. All choices have identical matrix entries and exterior
sign, since a permutation of whole ordered pairs is even.
Their combined operator is exactly
$$
          \sum_{H\subseteq G\ \mathrm{edge\ subsets}} C_H=R_G .
                                                                    \tag{5}
$$
Indeed each $R_F$ is multiplied by $(1-1)^{|G|-|F|}$.
Consequently no loop survives. At a vertex where all slots are
hit by equations the $q$ paths coincide. Invariance of $T$
eliminates them when $s=0$. For $s=1$ rotate the remaining clover
by that same path, eliminating all but this one transport.
The time seam can be outside the fixed support. The resulting
site weights are $a^4$ and $a^2/g$, respectively. This argument
works before the gauge integral. It also explains why no new
color projection on the individual slots is allowed.

For a component with $t\ge2$ containing at least one factor (1),
let $w$ be its number of actual curvature decorations.
At a vertex having $j'$ unhit gluinos, the physically weighted
vertex including its equation contacts costs
$a^{4-3j'/2-2s}g^{-s}$. An unhit ordinary slot has $j'=1,s=0$.
Thus the product of all weights in the component is
$a^{4t-3e-2w}g^{-w}$, since $2e$ slots remain.
Choose one position at cost $C a^{-4}$. All other positions
cost only powers of $\beta$ by following the edges of a spanning
tree. Multiple edges only impose further restrictions. Before
test operations the net power is
$$
               4(t-1)-3e-2w=-j+2(z-w) .                            \tag{6}
$$
If $j<0$ this is already at least one. Otherwise (2) supplies
$(CaL)^{j+1}$ by the joint Taylor remainder. Hence the net
power is again at least one. This bound uses no separation
between different components. On disjoint components the
successive remainders require at most the sum of their $j+1$
for $j\ge0$, at most $3Q+2d$. All path factors on such
components are now fixed. They have boundedly many runs,
and all extra polynomial entries have the required finite
ranges. We may choose their positions first.

For the remaining ordinary–ordinary pairs use
[polynomial §4](wilson_current_products_polynomial_dec23.md).
Apply its placement estimate jointly to **all** such ordinary
slots and all remaining clovers, including those from fully hit
vertices. The paths from (6) are fixed sinks there. The
finite-range masks on an ordinary pair need not be used to
improve the count. Its two ordinary weights have a surplus
$a^{1/2}$ each over the counted weights $a^2$. Every such pair
therefore costs at least one power. Paths or clovers at the
centers in (6) need no fresh Haar averaging in this bound.
The other free $a^4$ sums are bounded. This proves the claimed
estimate whenever any unhit slot remains.

Only $G=\emptyset$ can contribute at zero power. Now (5) uses
identity alone. Carry out the independent $a^4$ quadratures
with error $Ca$ times one derivative and at most polynomial
cost in $\beta$ from the other positions by the same placement
estimate. Use [hierarchy (4)](wilson_joint_current_hierarchy_dec23.md)
with zero ordinary and equation degrees on all remaining
transported clovers. This gives exactly §3. Derivatives of
the resulting test are bounded by the chain rule even for
multiple equations at one position. The inverse vacuum density
estimate of [density §4](wilson_magnetic_density_dec23.md)
gives the second part of (4).

## 5. Nested extension and restriction to smaller lists

For a precise order check keep the original sites as parameters
and the physical test variables independent until the end.
For any allowed set of slot edges $\mathcal L$ let $A_{\mathcal L}$
be the sum of partial operations (3) with edges in that set,
on every residual word with its original vertex labels. A
removed slot is unavailable. A position and its test variable
remain as labels even when all its slots are removed. Products
of these operations mean composition on smooth test functions
with the link entries and fine sites fixed. On a word with at
most $Q$ slots $A_{\mathcal L}-1$ lowers degree by at least
two. Thus $A_{\mathcal L}^{-1}$ is the finite alternating geometric
sum in $A_{\mathcal L}-1$ through degree $\lfloor Q/2\rfloor$.

On enlarging the allowed set from $\mathcal L$ to $\mathcal L'$
use the correction $A_{\mathcal L'}A_{\mathcal L}^{-1}$.
The expansion of its difference from identity contains a new
edge in each term, by writing it as
$(A_{\mathcal L'}-A_{\mathcal L})A_{\mathcal L}^{-1}$.
All edge factors still have range $2L$ and any connected union
has diameter at most $2LQ$ in fine steps. Vertex-disjoint
operations commute and factor, so on separated groups internal
operations cancel on every unaffected group. The correction
therefore preserves the previous prescription away from the
new collisions. For any nested chain the adjacent inverses
cancel exactly, including when two successive operations use
different slots of the same vertex. This gives equality at
fixed cutoff without commuting two Taylor jets on a common
argument. In particular the order used to add overlapping
collision sets cannot affect (4). The operations also commute
with taking exact equation contacts on the other slots, with
all test restrictions to contact positions performed last.

On the original current and elementary family the only additional
jet compared with [the current prescription](wilson_current_products_extension_dec23.md)
is on current–ordinary pairs. Each such pair without the jet
already has a positive power by (5) there. Replacing its test
multiplier by a bounded first-order jet on these disjoint
pairs obeys that same estimate, including the other pair
remainders. Thus both choices have the same limits on the
common family. No conclusion follows about derivatives of
the gluinos, two curvatures at one vertex, a physical
critical mass or an unrestricted generating functional.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
