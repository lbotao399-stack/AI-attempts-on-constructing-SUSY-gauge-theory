# Separate weak action on the observed graph

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c61be61274d3a306270afff7885927eed52dfb31).

## 1. What is varied

Use [Response §1](response.md), including the hypotheses
there. Take the actual elementary product with a corrected
equation stack and an arbitrary retained output. Let
$Y(w,A)$ be a test of the resolved graph of
[Transfer §1](transfer.md) and the common history, including
the contraction with the output slots. At first take it
smooth in $w$ with bounded first derivatives, Borel in $A$.
A finite sum of such tensor tests suffices. Mark the
dependence of this **whole** coefficient on the actual
link products $w$. This includes any coefficients used
to take linear combinations of measured rows. A variable
chosen instead as a polynomial row from a fixed deterministic
basis is treated by the elementary rule below. The decomposition
into rows and the coefficient is made before marking.
The derivative on the history law and on the map into
the output slots is a distinct term in §4.

For the gluino shift the graph action is exactly zero.
For the gauge tangent use
[Shift (1)–(3)](../overlap_adjoint_20261205/overlap_marked_shift_dec29.md)
with all orders there. In particular $s=-C^{-1}F^T\xi$
uses the entire stack before $D$ including $a^{-1/2}$,
$T_s$ translates by $-s$, and $I$ is the original undivided
Berezin integral. Suppress sums, draws and the final vacuum
division. With $O$ denoting all remaining positions,
including the output polynomial in the chosen contraction,
the exact raw marked term at a link derivative $X_e$ is
$$
       I[v_e(\lambda)(T_s O) X_eY]
               - I[v_e(s)(T_s O) X_eY].                            \tag{1}
$$
Indeed apply Shift (2) to the velocity too. Only $Y$ is
differentiated in this term. In particular $F$ is held at
its actual value here even when one of its transporters
uses this same link. A derivative at that equation position
uses Shift (4)–(6) instead. Remove **the negative second
term** in (1). It is exactly the equation hit on the
velocity, on the selected endpoint of the actual fine
bond with one transported site when required. This uses
the full remaining product on that same draw and includes
all other hits. No clover mixing or local ordinary vacuum
number occurs at this graph mark.

Count each traversal. At a negative use keep
$X_e(U^{-1})=-U^{-1}(X_e U)U^{-1}$. For the left field
$\mathcal X_{i,c}$ defined by inserting the color generator
$T_c$ on the **left** of $w_i$, form the velocity component
of $(\delta w_i)w_i^{-1}$ as in Response. The chain rule
and the conversion of the entire coefficient to field order
give the retained action
$$
 \mathfrak G_N(Y)=\sum_{i,c}\int\mathcal X_{i,c}Y\,d\mu_{i,c,N}.
                                                                    \tag{2}
$$
Here and below write $X^*$ for transposition by
$(X^*\mu)(Y)=\mu(XY)$, so a differentiable Haar density
has the negative derivative. Use both endpoints with
coefficient $Z_Ng^2/(2h_Nt_N)$ and the projected commuting
spin profile in each term. The positive derivative current
multiplies this gauge action by $-q_N$, as in
[Marked §1](../overlap_adjoint_20261205/overlap_marked_action_dec29.md).
There is no additional sign from the position of a link.

## 2. A bound in the dual of bounded tests

We prove that (2) is a countably additive coefficient measure
and
$$
             \|\mathfrak G_N\|_{\rm TV}
                   \le C_{t,d} y^{-2/5}.                           \tag{3}
$$
Indeed [Response (1)](response.md) bounds the measures
before transposition. Check the conditions of
[Transfer §2](transfer.md) on those very measures.

* Expand at the sites, births and actual output entries.
  Use [Cuts §5](../overlap_e12_individual_fermion_rays_20261229/cuts.md)
  and [Pivot](pivot.md). A specified velocity costs a
  fine coordinate and bounded adjoint parts of one path
  with the actual endpoint. The other arguments use
  boundedly many coordinates, stencils, first-step windows
  and cell or ray transports at fixed degree. One may
  expand a clover into its bounded local loops and keep
  its $1/g$ in the price. Keep bounded local basis
  functions in their fixed windows, including the specified
  rank convention. No differentiated local column occurs.
  At fixed $t,d$ every expansion cost, including the
  traversals and the choices of terminals, is bounded
  by a fixed power of $1/a$. At fixed output degree the
  common orthogonal or isometric transports through earlier
  steps use the actual bounded contractions of Passage.
  Do not take coordinatewise absolute values of a growing
  product of all the intervening matrices. The bounded
  path multiplicity in Transfer applies also when the
  prefix and inverse of the selected path are present.
* At a free short endpoint $x$, change variables by the
  actual fine gauge rotation at $x$ in all the terms.
  Use [Sewing §§2–3](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md).
  It fixes the retained grid, the exterior at $t$ and
  the retained history law. Every unexposed internal
  index is contracted covariantly. In particular the link
  velocity, including the endpoint transported to the
  link, is covariant. Its product tangent transforms as
  the product itself, and its logarithmic velocity transforms
  in the adjoint at one end. The equations, their source
  correction, local columns, tree rows including births,
  clovers and rays leave at most a fixed number of exposed
  color indices. A root sum with only some roots at $x$
  splits by their incidence with $x$. Thus the orbit lies
  in a bounded-degree span of functions of the rotation
  regardless of the size of these sums. Gauge invariant
  shrinking averages are unchanged. This is the orbit
  requirement of Transfer, before applying $Y$.

Apply Transfer (1) with $P=1$ to each component and sum
over the fixed resolved graph. This proves (3). In the
removed part of (1) the same checks apply with an exposed
endpoint of one equation in place of the fine velocity
letter. Its variation **before** transposition is finite
by the fixed-cutoff integrability in Pivot and bounded
undifferentiated factors. Thus the raw and removed parts
also define separate finite measures for each sufficiently
large cutoff. There is no uniform assertion on them.
[Endpoints §3](endpoints.md) explains why.

The identities on smooth tensor tests determine these
measures uniquely on the Borel product by density in
continuous graph functions and the rectangle theorem.
Evaluation on Borel coefficients means integration of
the transposed expression. It takes no pointwise derivative
of a discontinuous function. This extension is compatible
with all the fixed graph maps in Transfer. Indeed the
ordinary product and inverse rules hold before transposition
on smooth pullbacks, and equality of the pushed measures
then gives compatibility on all Borel tests. In particular
forgetting an argument and passing to a refinement use
one and the same prescription. Constants in (3) are for
fixed geometric data.

## 3. Sum with arbitrary elementary marks

Use the notation and full assumptions of
[Replacement (1)–(2)](../overlap_e12_conditional_actions_20261229/replacement.md).
For any set $L$ of elementary marks on $U$ include also
the graph mark. Write $D_{H,L}$ and $D_{Y,L}$ for the
indicated restricted odd substitutions. For the two
separately completed actions, in field order, one has
$$
\begin{aligned}
 \mathcal G_{L,w;N}
    &=-2d_N\kappa [D_{H,L}U]_N/q_N+O_{t,d}(y^{-1/60}),\\
 \mathcal L_{L,w;N}
    &=-2d_N [D_{Y,L}U]_N+O_{t,d}(y^{-1/60}),\\
 -q_N\mathcal G_{L,w;N}-\mathcal L_{L,w;N}
    &=2d_N [(\kappa D_{H,L}+D_{Y,L})U]_N+O_{t,d}(y^{-1/60}).
                                                                    \tag{4}
\end{aligned}
$$
These are estimates of measures on the full observed
arguments, with the same marks on every sublist. The
finite compensation is on the indicated six-run clovers
only. In fact Replacement gives the elementary terms,
and (3) supplies the additional mark. The two operations
are first variations. No product of their error bounds is
needed. In particular the graph mark alone represents
zero in the limit even on arbitrary bounded joint Borel
tests of these arguments. The **summed** elementary actions
on a whole input still obey the descent of
[Descent](../overlap_e12_conditional_actions_20261229/descent.md)
on its stated domain. Convergence on larger sums requires
the tail controls there.

Include the physical polynomial list inserted at the
retained start, on every sublist with the common source
change and scalar correction. At fixed $t,d$ these are
bounded linear contractions of the full coefficient on
the same draw, by Replacement §3. The estimates therefore
hold with the corresponding constants. The same holds
for ordered transfer to lower fixed levels. On the common
delayed diagonal require (3) on the fixed data as in
[Basic §2](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md)
before releasing the next levels. Use the graph families
and uniform bounds admitted there, or any prescribed
countable list with its finite stages. Keep the cutoff
limit before the local period limit. A further local
source substitution and scalar affecting the physical
list only act coefficientwise on this spectator argument
and commute with the identity for the graph mark.

## 4. Relation to the weak derivative of the draw

There is a precise way to separate this calculation from
the rest of a raw weak derivative. Take first smooth gauge
coefficients and the deterministic polynomial basis, with
all retained variables pulled back as in
[Incidence (1)–(2)](../overlap_adjoint_20261205/overlap_variation_incidence_dec27.md).
Write that full retained pullback as $u_Y$, with its
dependence on the measured graph evaluated at $w(U)$.
Write $T$ for the separate elementary stack at the fine
level. In the raw variables use the first-order variation
on $T u_Y$, or equivalently the full centered formula
including the two cross deletions. For a primary row $R$,
$$
       \omega_{d,N}((R T-\delta_R T)u_Y)                           \tag{5}
$$
is the total raw contact with the retained argument.
The part of (5) from varying just the graph products is
exactly (1), summed with the row coefficient. The remaining
part is (5) minus that **raw** graph action. To see the
separation, use $Y(w,A)=f(w)h(A)$ and pull out $f(w)$
from the conditional integration. The differentiation
of $f$ is (1). The other term is the weak transpose on
the rest, tested with $f$ included in its multiplier.
The gluino shift cannot hit $f$. Neither can the one-
or two-slot centered deletions. In particular the mixed
term $B^{lm}(\partial_l T)(\partial_m u_Y)$ of Incidence
survives in the latter calculation. It has not been
discarded or counted in (2).

For this statement use the product rule at finite cutoff.
The local basis with rank conventions can be obtained
by the smooth truncation and $L^1$ passage of
[Local tangents §1](../overlap_adjoint_20261205/overlap_local_tangents_dec29.md)
whenever it is part of $T$. Limit this use of (5) to
coefficients in its differentiation domain, for example
without additional nonsmooth shrinking stencils in $T$.
Neither (2) nor (4) needs that restriction. The finite
measure equality on tensor tests in (5) extends by
uniqueness when all terms have been weakly transposed.

This separation leaves the derivative of the conditional
integration itself, including its output columns, to
an independent estimate or identification. Equation (3)
does not put a bound on that difference. For the growing observed graph with the physical list
at its original start and no added elementary rows, see
[Physical](physical.md). Neither result takes derivatives
at separately frozen coincident copies of one argument.
