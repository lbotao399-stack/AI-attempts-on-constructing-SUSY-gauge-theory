# Translation of an overlap singlet and the mixed bracket for local profiles

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
E14 and E15. Use [the contact rule](overlap_repeated_jets_dec23.md)
and [the color law](overlap_repeated_frames_dec23.md) at
**3b5d363a9f40b2374558ae563c42b65462b095f3** on the [specified
mass interval](overlap_repeated_target_dec23.md). Keep the
positive fermion exponent, the entire smooth convolution and
the same $Z_m$. The limits below are on that positive-mass
sequence only.

## 1. Variation on a selected singlet

Choose a local invariant product of $q$ undifferentiated gluinos
without curvature in the presence of all the fields of the
contact rule. Mark one gluino there. Use smooth thermal spinor
profiles $\xi,\zeta$ of opposite chirality with fixed compact
supports, extended linearly to sums of pairs. Write
$v_\nu=\xi^TC\gamma_\nu\zeta$, a periodic vector. In turn
insert the three rows on this gluino:
$$
 \begin{aligned}
   &\frac1a\sum_{\nu\ {\rm axes}}\tfrac12\{v_\nu,\nabla_\nu^c\},\\
   &\frac1a\sum_{\nu\ {\rm axes}}\tfrac12\gamma_\nu\{v_\nu,D_m\},\\
   &\{q_\xi,q_\zeta\}\big|_\lambda .
 \end{aligned}                                                       \tag{1}
$$
The first is the original gluino displacement of
[stress (4)](covariant_translation_stress_dec09.md).
In the second the symmetrization is on the scalar
multiplication alone. The third is the gluino component
of the full bracket, including every link derivative of
the clover, with $q_\xi=a^{-1/2}Q_\xi$.
Use the orientations of [the original bracket (1)](mixed_ghost_gluino_equation_momentum.md).
Each is an even row. Sum over the slots of the chosen vertex
to take its Leibniz variation, without signs between the slots.

In the finite prescription give this slot one derivative.
At a fully assigned vertex take the coefficient $K(x,y)$
without $1/a$ and let $K^0(x,y)$ be its value with the
profiles at both ends frozen at $X=ax$, keeping the same
links. Use the equation coordinate $Y=ay$ in the operation
$$
       \frac{K(x,y)\Phi(\ldots,Y,\ldots)
                -K^0(x,y)\Phi(\ldots,X,\ldots)}{a}.                \tag{2}
$$
The denominator in (2) is the **single** factor $a^{-1}$
already included in the order-one site weight. Explicitly,
multiply the numerator by $a^{4-3q/2-1}$, or equivalently
multiply (2) by $a^{4-3q/2}$. In either case the unassigned
row has precisely the original scaling in (1). The same
accounting applies to its subtracted coefficient.
Use the chosen return transport on both terms before the
equation-first spin contraction $-C^{-1}$. The original
quadratic factor is unchanged. One may mark a slot at
each of any fixed number of distinct selected vertices.
These operations are in independent variables. All terms
with no new contractions or mixed corrections retain their
exact original rows.

Here is the locality detail for the middle row of (1).
Use the $\lceil\beta^2\rceil$-term approximation to $D_m$
of [segments §1](overlap_edge_segments_dec23.md) whenever
a selected field pair replaces the marked slot or a full
mixed correction is added to that vertex, including in the
original mixed coefficient **subtracted in the correction**.
This applies also when another slot there is unassigned
and the mark itself has been replaced by a field pair.
The approximating radius is $C\beta^2$. Keep untouched rows
exact. After the exact equation contacts, replace all
remaining appearances of that comparison row by the same
polynomial in the estimates alone. The entry error
$C e^{-c\beta^2}$ pays every power of $N$ from site sums,
weights and the factor $1/a$. Remaining field contractions
are bounded by $1/m$ on the original law and have the
established replacement by the skew polynomial. Thus the
same finite cancellations hold up to a negligible error.

For each coefficient split (2) into the test difference
and the profile difference. These give a cost at most
$C |y-x|_1$ times a coefficient bound on the smooth balls.
The error in replacing by first derivatives costs instead
$C a|y-x|_1^2$ times that bound. On a residual component
use the one additional power in the component degree even
if the marked slot is already hit. The argument of
[the reduction §2](overlap_repeated_jets_dec23.md) is unchanged
because the radii remain polynomial. At a fully assigned
middle row the series tail after $K$ terms in either moment
is bounded per site by
$$
                  C\sum_{l\ge K\ {\rm series\ terms}}
                      (1+l)^6(1023/1024)^l .                       \tag{3}
$$
This follows from [marked locality §2](marked_locality.md)
and the $2l+1$ range of a term, counting all offsets with
the second power included. It also bounds errors in a
product by telescoping with the other row sums bounded.
Use the clover second moment first at fixed positions.
Take the spacing limit with $K$ fixed and then let $K$
increase. No limit exchange with an unbounded propagator
has been used. All calculated limits differ from the
finite readings by $o(1)$ uniformly on the balls of the
contact rule with the same order on the profiles.

## 2. Contact tensors

For the common prescription the first two rows of (1) act
on the test, before setting $Y=X$, by
$$
 \begin{aligned}
  &\sum_{\rho\ {\rm axes}}
    \left[v_\rho\partial_{Y_\rho}\Phi+
                          \tfrac12(\partial_\rho v_\rho)\Phi\right]1,\\
  &\frac{1-m}{2}\sum_{\rho\ {\rm axes}}
    \left[\gamma(v)\gamma_\rho\partial_{Y_\rho}\Phi+
                 \tfrac12\gamma(\partial_\rho v)\gamma_\rho\Phi\right].
 \end{aligned}                                                       \tag{4}
$$
These are the first moments of the two scalar endpoint
averages. The central difference gives one. The first
moment of $D_m=m+(1-m)D$ is $(1-m)\gamma_\rho/2$ by the
[free symbol (12)](ward20_current_and_defect.md). At zero
offset both differences in (2) vanish.

For the full bracket the mixed spin dyad at an oriented
edge endpoint $Y$ is $\zeta(X)\xi(Y)^TC+\xi(X)\zeta(Y)^TC$.
Indeed the clover variation of the first gluino shift uses
the other spinor in the tangent at that endpoint, with
$C\gamma_\sigma$ symmetric. The four leaves and the two
endpoint weights give
$\mathrm i\sin k_\rho\cos^2(k_\sigma/2)$ for the oriented
curl with link direction $\sigma\ne\rho$ at flat links.
This leaves the coefficient two of the original gluino
shift. Freeze the local links in the common frame only
after the differences in (2). The dyad at equal sites
is $\gamma(v)/2$. The Clifford relation then gives
$$
 \begin{aligned}
   &\sum_{\rho\ {\rm axes}}
      [-4v_\rho 1+\gamma(v)\gamma_\rho]\partial_{Y_\rho}\Phi\\
   &\quad+2\sum_{\substack{\rho,\sigma\ {\rm axes}\\\sigma\ne\rho}}
       \gamma^{\rho\sigma}
        [\zeta(\partial_\rho\xi)^TC+\xi(\partial_\rho\zeta)^TC]
                                          \gamma_\sigma\Phi .       \tag{5}
 \end{aligned}
$$
With independent paths every expression in (4) and (5)
is zero after projection at this vertex. Each nonzero
offset uses a Haar matrix independent of the zero-offset
matrix by [the pair calculation §3](overlap_repeated_frames_dec23.md).
Here there is only **one** mark on the selected vertex.
All remaining slots have offset zero, and a nonzero
invariant has $q\ge2$. This argument would fail for the
four-offset contact of that reference.

## 3. Even Ward combination

With common returns the sum of the first line of (4) over
the $q$ slots on a chosen vertex gives the replacement
$$
 \boxed{\displaystyle
    \sum_{\rho\ {\rm axes}}
       \left[-v_\rho\partial_{X_\rho}\Phi+
                    (q/2-1)(\partial_\rho v_\rho)\Phi\right] .}     \tag{6}
$$
Indeed differentiation along the diagonal acts on the vertex
argument and all its matched equation arguments. Integration
by parts in the independent volume of this vertex contributes
minus the divergence and minus the derivative in the original
vertex argument. The latter is taken before identification.
The endpoint averages add $q/2$ divergences. All other
tensor factors and the terminal integrations use the original
contact rule. Products on different vertices use (6) on each.

Use $O$ for the locally prescribed spectator word of
[local products §§1–2](overlap_local_products_dec23.md)
with initially smooth terminal test. Put $\delta$ for the
**full** even displacement (4) of the stress reference
summed over the profiles and divided by $a$.
Write $\delta_{\rm slots} O$ for the terms acting on surviving
gluinos of the selected vertex only. All other variations
remain in $(\delta-\delta_{\rm slots})O$. In particular one
differentiates the terminal multiplier, clovers, paths,
quadratic correction, full $D_m$ and the local skew
polynomial. The full matrix variation is obtained from
[stress (3), (9)](covariant_translation_stress_dec09.md).
In a polynomial power one inserts the variation in every
ordered position.

Before integration let $\Delta$ be the prescribed slot sum
in (1)–(2) minus $\delta_{\rm slots}O$. Explicitly subtract,
for each mark, the old field subset expression restricted
to pairs missing that mark, with the displaced gluino at
the mark, from the contact rule with the extra order, new
pair matrices and full mixed difference (2). Away from the
mark all unchanged components cancel in the difference
of rules on that component. Each correction involves a
full assignment, an internal contraction or a field edge
component meeting the mark, with the locality bounds of §1.
For the action $S=S_{\rm gauge}-\lambda^T C D_m\lambda/2$,
the complete combination
$$
     \left\langle(\delta S-\operatorname{div}\delta)O
               -(\delta-\delta_{\rm slots})O+\Delta\right\rangle_m  \tag{7}
$$
is exactly the prescribed slot sum by Haar and Berezin
integration. The first insertion is the right side of
[stress (23)](covariant_translation_stress_dec09.md) summed
over directions with the extra $1/a$. This retains the
scalar Haar term (8), the whole gauge and convolution
term (21) and the remaining matrix response with coefficient
$-(1-m)/4$. No collar boundary derivative is discarded:
use the weighted smooth derivative before extension by zero.
The finite representation by the slot sum extends (7)
to bounded terminal tests. Only the displayed combination
has been bounded in this argument.

With two ordered equations contracted by distinct rows
of $C$ selecting the two spin components in order, use
a two-slot color inner product and the same fixed external
orthonormal color on both equations. Take terminal one,
no clovers, $v$ a unit vector in direction $\rho$ and
test $(Y_{1\rho}-X_\rho)f(X)$ near the contact. Compact
cutoffs are one on the support in question. In (6) the
mixed signs multiply to one and the crossing sign is minus.
Thus (7) has common limit $-\int f\,d^4X$ in all four
directions. With four distinct spin components in order,
equation colors all the same, adjacent slots paired in
color, and test $f(X)$ independent of the four equation
arguments near their contact, the answer is instead
$2\int f\,\operatorname{div}v\,d^4X$. Here $(-1)^6=1$.
The two measurements distinguish the displacement and
its local profile contact.

## 4. Symmetric and asymmetric lifts of the same vector

Express $v$ as a sum of scalar profiles multiplying
constant dyads of opposite chirality, using the four
basis vectors of [the spin check](check_overlap_repeated_dec23.py).
Average the two ways of attaching each scalar to one
spinor while keeping the other constant near support,
and use smooth thermal extensions. This gives
$\gamma(\partial_\rho v)/4$ for the differentiated dyad
in (5). Hence (5) minus the sum of minus four times
the first line and twice the second line of (4) is
$$
    m\sum_{\rho\ {\rm axes}}
      \left[\gamma(v)\gamma_\rho\partial_{Y_\rho}\Phi+
             \tfrac12\gamma(\partial_\rho v)\gamma_\rho\Phi\right].
                                                                    \tag{8}
$$
On the allowed bare choice $m=\beta^{-1/4}$ the residual
vanishes uniformly with all the indicated spectators.
This is no massless physical limit. The bracket has zero
divergence by the two odd identities in [Ward (5)](overlap_repeated_ward_dec23.md).
Thus (7) with the actual full bracket, its own
remaining variations and its own third-row correction
gives the same comparison of Ward combinations. The
actual gluino bilinear on the varied links remains in
that identity.

For arbitrary profiles the extra term is the second line
of (5) with its dyad derivative replaced by
$$
       \zeta(\partial_\rho\xi)^TC+\xi(\partial_\rho\zeta)^TC
                                      -\tfrac14\gamma(\partial_\rho v).
$$
For a sum giving the unit vector along $\rho$ choose
$\xi$ positive and $\zeta$ negative in donor grading.
Multiply the first spinors by $e^{X_\rho}$ and the
second by $e^{-X_\rho}$ on a box with smooth extensions.
The vector stays constant. The differentiated dyad is
$\gamma_\rho\mathrm{chir}/2$, since the grading on the
right fixes the positive covector and negates the negative
one. Anticommuting the grading past the last gamma in
(5) yields the extra matrix $3\,\mathrm{chir}$ times the
contact test. A two-equation spin projection onto a
chiral eigenvector on the marked slot detects it.
No change of the translation coefficient absorbs this
dependence on the choice of spinor profiles.

The unseparated stress, physical vacuum energy, comparison
to reconstructed momentum, global anomalies and the full
critical Ward algebra remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
