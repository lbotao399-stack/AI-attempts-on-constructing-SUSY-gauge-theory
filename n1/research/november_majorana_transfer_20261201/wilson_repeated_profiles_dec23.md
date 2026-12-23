# Local translation and the two variable spinor profiles on Wilson singlets

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
E14 and E15. Use the [original normalized thermal cubes](wilson_repeated_target_dec23.md),
the [full-order contact rule](wilson_repeated_jets_dec23.md) and
[the color law](wilson_repeated_frames_dec23.md) at
**e135b1b9fab783b10cc0226d06b65fa5c03e6c07**. Use the actual link
and gluino transformations of [the derivative test §1](wilson_repeated_translation_dec23.md).
We keep the variation of the profiles even on the zeroth
diagonal of the source test.

## 1. Three ordered rows at a singlet

Choose an invariant vertex of $q$ undifferentiated gluinos,
with no curvature. Use the full lists of spectators and tests
of the contact rule, including the signed mass interval.
First mark just one slot there. Take, successively, the rows
on that slot given by
$$
 \begin{aligned}
   &\frac1a\sum_{\nu\ {\rm axes}}\frac12\{v_\nu,\nabla_\nu^c\},\\
   &\frac1a\sum_{\nu\ {\rm axes}}\frac{\gamma_\nu}2
                                      \{v_\nu,D_W(m)\},\\
   &\{q_\xi,q_\zeta\}\big|_\lambda .
 \end{aligned}                                                       \tag{1}
$$
The vertical restriction is the gluino row of the **full**
bracket, including the link variation inside the first shift.
The generators in the first row are the gluino part of
[displacement (4)](../overlap_adjoint_20261205/covariant_translation_stress_dec09.md).
The periodic vector profile has components
$v_\nu=\xi^TC\gamma_\nu\zeta$, extended linearly in pairs of
opposite-chirality thermal spinors. The middle row uses the
symmetrized scalar multiplication by $v_\nu$ with the gamma
matrix outside that pair, and agrees with the earlier Dirac
comparison for constant $v$. No new equation source is added.

Include the marked slot in the field prescription with order
one. At a fully assigned vertex replace (3) of the contact
rule on that slot by the following operation. In a row
coefficient $K(x,y)$ omit the factor $1/a$. Write $K^0(x,y)$
for this **same** coefficient on the actual links with the
profiles at both ends frozen at $X=ax$. Include its full
spin and path dependence. Before the final equation transport
and the mixed spin contraction use
$$
 \frac{K(x,y)\Phi(\ldots,Y,\ldots)
             -K^0(x,y)\Phi(\ldots,X,\ldots)}{a},\qquad Y=ay.         \tag{2}
$$
The denominator in (2) is the **single** factor $a^{-1}$
already included in the order-one site weight. Explicitly,
multiply the numerator by $a^{4-3q/2-1}$, or equivalently
multiply (2) by $a^{4-3q/2}$. In either case the unassigned
row has precisely the original scaling in (1). The same
accounting applies to its subtracted coefficient.
For the common contact retain the short return in **both**
terms. For independent paths retain the original transport in
both. The subtracted term is local in the assigned arguments.
It leaves the term from differentiating the profile itself.
For a constant profile (2) is precisely the first-order test
difference. The same operation applies on one slot at each
of any fixed number of such vertices, with independent
profiles. Sum over the slots of a selected vertex to take
its ungraded Leibniz variation. This is an even operation.

With $d=y-x$, the two terms of (2) after taking a difference
on the test and a difference on the profile are bounded
by $C |d|_1$ times the corresponding smooth norms. The
remainder after first-order Taylor expansion is bounded
by $C a |d|_1^2$ times second derivative norms. All offsets
are bounded. Thus the [component count §3](wilson_repeated_jets_dec23.md)
applies, including the loss of one power on a partly hit
vertex. At a fully hit vertex set the local links to identity
in the frame only **after** taking those differences, as in
[the mean-square proof](wilson_repeated_frames_dec23.md).
The common test order there, with the same order for each
profile, suffices. All resulting errors are $o(1)$ uniformly
on the specified balls. No derivative of the independent
equation coordinate has yet been turned into a derivative
of the anchor.

## 2. Exact contact matrices including the profile gradients

For a single marked slot in the common prescription the first
two rows give, on the test before $Y=X$,
$$
 \begin{aligned}
  &\sum_{\rho\ {\rm axes}}
      \left[v_\rho\partial_{Y_\rho}\Phi
                   +\tfrac12(\partial_\rho v_\rho)\Phi\right]1,\\
  &\sum_{\rho\ {\rm axes}}
      \left[\gamma(v)\gamma_\rho\partial_{Y_\rho}\Phi
                +\tfrac12\gamma(\partial_\rho v)\gamma_\rho\Phi\right].
 \end{aligned}                                                       \tag{3}
$$
Each profile is evaluated at $X$. For the first row this
is the direct difference of the two endpoint averages divided
by $2a$. In the second, the scalar Wilson increments have
zero first moment and the on-site scalar has zero difference
in (2). The two ordered gamma terms use the first moment
$\gamma_\rho$ of $D_W(m)$. The factor $1/2$ on the profile
derivative in each line is forced by the endpoint average.

In the third row the clover derivative samples one spinor
at the vertex and the other at the **gluino** site of the
differentiated link. Its spin dyad there, before the gamma
of the link, is
$$
              \zeta(X)\xi(Y)^TC+\xi(X)\zeta(Y)^TC .
$$
This follows by differentiating the four oriented leaves in
[the original row (2)](wilson_mixed_bracket_equation_limit_dec09.md),
using symmetry of $C\gamma_\sigma$ to put the endpoint
spinor first. The oriented curl and endpoint average have
flat symbol $\mathrm i\sin k_\rho\cos^2(k_\sigma/2)$ in
the term with link direction $\sigma$ and derivative direction
$\rho\ne\sigma$. At $Y=X$ the dyad is $\gamma(v)/2$.
The differentiated dyad in (2) is
$\zeta(\partial_\rho\xi)^TC+\xi(\partial_\rho\zeta)^TC$.
Consequently the third answer is
$$
 \begin{aligned}
  &\sum_{\rho\ {\rm axes}}
       \left(2v_\rho 1-\tfrac12\gamma(v)\gamma_\rho\right)
                                         \partial_{Y_\rho}\Phi\\
  &\quad-\sum_{\substack{\rho,\sigma\ {\rm axes}\\\sigma\ne\rho}}
       \gamma^{\rho\sigma}
         [\zeta(\partial_\rho\xi)^TC+\xi(\partial_\rho\zeta)^TC]
                                  \gamma_\sigma\Phi .               \tag{4}
 \end{aligned}
$$
Indeed the sum of
$\gamma^{\rho\sigma}\gamma(v)\gamma_\sigma$ over the other
axes is $\gamma(v)\gamma_\rho-4v_\rho 1$.

With independent paths and one marked slot per chosen
undifferentiated singlet, retain only $\rho=0$ in (3) and (4),
and multiply **both lines of (4)** by $1/2$. This follows
from the spatial-triple average, since the remaining slots
all have offset zero and $q\ge2$ for a nonzero invariant.
Every transverse squared cosine averages to $1/2$. The
permutation sign, mixed matrices, terminal tests and other
vertices are unchanged.

## 3. A stress Ward combination in the original law

For a chosen vertex sum the first response in (3) over all
$q$ slots. Each assignment gives the derivative in its own
equation variable. The total derivative along the identified
variable is the sum of these derivatives and the derivative
in the **independent vertex argument** $X$. Integration by
parts in the free four-volume therefore gives the following
replacement in the common prescription:
$$
 \boxed{\displaystyle
     \sum_{\rho\ {\rm axes}}
       \left[-v_\rho\partial_{X_\rho}\Phi+
               (q/2-1)(\partial_\rho v_\rho)\Phi\right] .}          \tag{5}
$$
Here $\partial_{X_\rho}$ is taken before identifying the
equation variables with $X$. For the independent prescription
retain the time direction only. No derivative acts on a
second vertex, even when its test support overlaps the first.
The signed tensor contraction and color rule at the chosen
vertex are those of its original undifferentiated product.
Fixed products of these responses use (5) successively in
their independent variables.

To relate (5) to the actual displacement, start with the
original locally prescribed word $O$ of
[local products §§1–2](wilson_local_products_dec23.md) with
an initially smooth terminal multiplier. Use the displacement
(4) of the stress reference, summed with the four scalar
profiles $v_\nu$ and divided by $a$. Denote this full
derivation by $\delta$. At the chosen vertex let
$\delta_{\rm slots}O$ keep precisely the terms varying a
surviving original gluino there. The other variations
$(\delta-\delta_{\rm slots})O$ include the differentiated
paths, clovers, quadratic term, shifted equation matrices,
terminal multiplier, all other fields and every differentiated
coefficient of $P_L$. For example the link derivative of a
factor $D_W^\dagger D_W$ in $P_L$ gives
$(\delta D_W^\dagger)D_W+D_W^\dagger(\delta D_W)$.
No derivative acts on the site masks.

Let $\Delta$ be the difference of the prescribed first-row
slot sum above and $\delta_{\rm slots}O$ **before integration**.
It is explicit: for each mark, in the original field subset
formula restrict the old matchings to those not touching it
and apply the new row to its remaining gluino. Subtract
this from the formula with (2), the shifted pair coefficients
and the added unit of order in (2) of the contact rule.
For field components not involving the mark all operations
agree. The empty-field unassigned term cancels. Every difference
therefore involves a new full mixed assignment, an internal
pair or an edge component meeting the mark. All extra
coefficients obey the locality bounds in that rule relative
to the specified transports.

Use $S$ for the action in $e^{-S}$, and
$\operatorname{div}\delta$ for the full integration divergence.
Then the normalized reading
$$
 \boxed{\displaystyle
   \left\langle(\delta S-\operatorname{div}\delta)O
       -(\delta-\delta_{\rm slots})O+\Delta\right\rangle }          \tag{6}
$$
equals the prescribed slot sum at every cutoff. Indeed
integrate $\delta(e^{-S}O)$ with its Haar divergence. The
Berezin trace of the centered displacement vanishes. The
first insertion is exactly
[stress (23), with the Wilson substitutions of §9](../overlap_adjoint_20261205/covariant_translation_stress_dec09.md),
including the gauge force, Haar contribution (8), bond
insertion (30) and positive remaining fermion term of §9,
all divided by $a$ per profile. The original absolute
normalization constant is unchanged. The signed interval
eventually satisfies the small bare mass restriction of
that reference. Thus (5) is the limit of **the combination**
(6), with the stated contact operation. Its finite measure
representation by the right hand slot sum extends it to
bounded terminal tests. It supplies no separate bound on
a derivative of a nonsmooth terminal multiplier.

For example take the two-slot invariant of the frame test,
now initially undifferentiated. Use its two ordered equations,
color, spin and sign, with test $(Y_{1\rho}-X_\rho)f(X)$
near the contacts and $v$ the unit vector along $\rho$ there.
With common returns the reading of (6) tends to $-\int f$,
in each of four directions. The coefficient in (5) is one
in magnitude even when the independent prescription loses
the spatial contact. With four slots, colors paired in order,
distinct spin entries picked by four equations all in the
same color, and a test $f(X)$ constant in the equation arguments
near contact, the common result is
$2\int f\,\operatorname{div}v\,d^4X$ by (3). This detects the
profile derivative missed by replacing (4) of the stress
reference with multiplication after differentiation.

## 4. Mixed consistency and a nonzero local profile term

Take a sum of constant opposite-chirality dyads times scalar
profiles. For each dyad average the two ways of attaching the
scalar profile to one spinor, with the other constant near
the support. Extend both by thermal smooth cutoffs outside
that support. Every smooth vector on it can be realized this
way by the four basis dyads in [the spin check](check_wilson_repeated_dec23.py).
In (4) the differentiated dyad becomes
$\gamma(\partial_\rho v)/4$. Thus at each slot with common
transport the bracket is **twice the first row less one
half the second** of (3), including the profile derivative.
The residual tends uniformly to zero on the previous balls
with all the spectators. The operation of (6) also applies
with the actual bracket in place of $\delta$ and the third
row in place of the first. The bracket has zero divergence
as the graded commutator of the two zero-divergence odd
derivations, equivalently by applying the ordered identity
[Ward (5)](wilson_repeated_ward_dec23.md). Its other variations
include the bilinear link term of the original bracket.
The two remaining-variation subtractions in these identities
are different. Neither may be omitted.

For arbitrary profiles subtract the symmetric answer in (4).
The remaining local term is the second line with the dyad
derivative replaced by
$$
   \zeta(\partial_\rho\xi)^TC+\xi(\partial_\rho\zeta)^TC
                                      -\tfrac14\gamma(\partial_\rho v).
                                                                    \tag{7}
$$
It need not vanish for constant $v$. Choose a sum giving
the unit vector along $\rho$, with positive-chirality $\xi$
and negative-chirality $\zeta$. On a box multiply each first
spinor by $e^{X_\rho}$ and each second by $e^{-X_\rho}$.
The dyad at equal sites stays fixed, but (7) along $\rho$
is $\gamma_\rho\gamma_5/2$: right multiplication by the
grading keeps the first covector and negates the second.
By anticommutation with $\gamma_\sigma$ the extra term in
(4) is $-3\gamma_5\Phi/2$. It is detected by the same
two-equation spin selection with the transformed slot in
a chiral eigenbasis and a test constant in the equation
arguments near the support. This computation distinguishes
a lift-dependent local term from a change in the vector
coefficient.

The result concerns local singlet contacts and specified
Ward combinations on the stated sequence. The stress alone,
physical improvements, the current-current stress coefficient,
global anomaly matching, physical translation generators
and the critical trajectory remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
