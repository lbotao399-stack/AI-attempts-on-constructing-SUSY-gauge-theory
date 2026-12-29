# A separate graph mark with the physical polynomial at its original start

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c61be61274d3a306270afff7885927eed52dfb31).

This resolves the derivative question at the end of
[Weak graph §3](../overlap_adjoint_20261205/overlap_variation_graph_dec27.md)
for its stencil multipliers. In this result we can
keep the **growing** graph. The physical list, its lifts,
subtractions and the velocity are at the actual microscopic
start. There are no additional elementary fermion rows in
this theorem. Those are the subject of [Weak action](weak.md)
on a fixed observed graph.

## 1. Result

Keep all of Weak graph §1, including the hypotheses, original
orders, endpoints and entire measured argument. In particular
at fixed late $s$ allow the full output, centered or raw as
specified there, and arbitrary bounded Borel dependence
on the actual history $A$ from $s$ through zero. Use the
extra delay condition in [Pivot §1](pivot.md).
Take the link operation of the primary gauge equation, or
the general summed adjoint coefficient of Weak graph §1
made of fixed-range stencils with polynomial counts and
costs. Use the actual complementary physical polynomial
$T_N$ with every scalar on its proper sublist. The color
contraction is gauge covariant before testing. Include
any fixed number of physical positions, with no separation
required. Use the grid of width $h$ with
$y^{-3}\le ah<3y^{-3}$, the prescribed polygons, products
of this grid, repetitions and compositions. Take the
resolved coordinates of
[Graph §3](../overlap_adjoint_20261205/overlap_microscopic_marks_graph_dec26.md)
**without** the optional additional descents $T_v$.
If an axial representative lies along grid edges keep
the actual grid subdivisions there.

In the notation of Weak graph (1) let $\nu^w$ be the
part from varying only $W=W(U)$ in $u_Y$. It is first
defined on tests smooth in the resolved products, with
bounded derivatives and Borel dependence on $A$. Thus the
output columns, the draw law and the entire polynomial
multiplying the link derivative stay fixed in this term.
For every $P>0$ and all sufficiently large cutoffs,
$$
                         \|\nu^w\|_{\rm TV}\le C_{d,s,P}a^P .        \tag{1}
$$
The transposed action is a countably additive measure
on the whole graph and history with full exterior output.
The bound includes a sum over any specified traversals
and endpoints with bounded deterministic weights when
their color contractions retain the indicated covariance.

Consequently for $\nu^{\rm rest}=\nu-\nu^w$ and $H$ the
original product probability Haar law,
$$
 \left\|\nu^{\rm rest}-W_* H\otimes\nu_{s,N}\right\|_{\rm TV}
                    \le C_{d,s,P}a^P,                             \tag{2}
$$
where $\nu_{s,N}$ is the actual original weak contact
with the output and history alone. This is the result
of Weak graph (2) **separately on the rest**, with
the same marginal. It follows by subtraction once we
prove (1), since $\nu^w$ annihilates tests independent
of $W$. This difference is the weak derivative on the
integrated conditional kernel and slots with the graph
factor in the multiplier, by the tensor-test product
rule of [Weak action §4](weak.md). In the centered
representation the algebraic deletions can be included
in the rest with their own signs by Weak graph (2).
There is no claim in (2) that a bare marginal has a limit.

## 2. Long products

For a specified link and traversal take one component of
the transported velocity in the initial or final frame
of the resolved product. Before applying the derivative
to the test, expand the remaining coefficient as in
Graph (2) of §2 there. This costs a fixed power of $1/a$,
including all even and odd stencils and the open velocity
coefficient. Indeed the velocity is another stencil with
one exposed color. The same absolute expansion precedes
the final invariant contraction in that estimate. Retain
all original charges and signs of the velocity. Use the
raw or centered expansion of that section also for its
incidences with the output. The sole new path in this
expansion is the unchanged part needed to transport that
component to the selected end. For a product $w=p u q$,
one may use either
$$
        \delta w\,w^{-1}=p(\delta u\,u^{-1})p^{-1},
        \qquad
        w^{-1}\delta w=q^{-1}(u^{-1}\delta u)q.                    \tag{3}
$$
Here $u$ is the varied traversal with the inverse sign
where appropriate. This choice can be made independently
in each summand. Both calculations give the same
derivative applied to a smooth test.

Call a nonaxial representative, a fixed axial representative
off the grid lines or any resolved grid subinterval of
length at least $D=\lceil a^{-1/20}\rceil$ long. In every
long product there exist **two** ordered straight
subintervals, each of length at least $cD$ and not
revisited elsewhere by the product itself. They are
private among all resolved products in the nonaxial
case, and among the axial products in the axial case. For an axial interval use the first
and last interior quarters. Distinct axial representatives
have disjoint bonds after subdivision. A nonaxial tick path can still use a grid interval.
We treat this point explicitly below. For a nonaxial product use the
interior interval in Graph §3. Inside it there are many
parameter runs on distinct lines and at most $O(1+y^3)$
on measured grid lines. Two well-separated interior runs
of length $\ge c a^{-3/4}$ are available. The connectors
remain near the ends. The nonzero transverse slope and
monotonicity give the asserted single-use property.

### A precaution for axial products

An axial subinterval can be covered by a nonaxial tick
run, in particular close to a polygon endpoint. The following reduction
makes this sufficient and avoids any separation assumption
at a crossing. For every nonaxial observed variable take
one straight interior parameter run off all axial lines
and disjoint from all other representatives as just
described. On such a run the new path in (3) for an
axial derivative, or for a derivative at a short product,
does not occur. In the Haar argument for the axial
coordinate a direct replacement of the nonaxial arguments
with an error in ordinary variation would be insufficient.
We give the joint calculation.

Fix an axial coordinate with velocity as in (3) or
a short-product velocity and a derivative in a long
axial coordinate. Use one axial stretch $J$ of length
$\ge cD$ free of the transported part, choosing a
frame in (3) on the other side of the varied bond when
the long product itself is marked. Remove the bounded
windows of Graph (2) of radius $O(a^{-1/100})$ and
shorten by a fixed factor as needed. We can take $J$
on a straight line so that every other representative
using bonds of $J$ reads all of $J$ or none. Indeed
each nonaxial representative is made of at most three
coordinate-monotone paths on the bounded lifts.
Split at the bounded number of intersection ends of these
paths. Shorten once more so the single-use stretch of
[Passage (1)](passage.md) fits. Take the private
nonaxial runs above off this line and outside all the
windows. Write $g$ for the product on $J$. For a fixed
complement and fixed group values on these other runs
the resolved tuple has the form
$$
         w_i=p g q,\qquad w_j=F_j(g),                              \tag{4}
$$
with possible inversion of $g$ and a bounded number of
uses in the other entries. The factors in $F_j$ are
unitary. All first derivatives with respect to $g$,
measured in invariant frames, are bounded uniformly.
Only the finitely many nonaxial variables can have
nonconstant $F_j$ for $j\ne i$.

Subtract their chain-rule contributions from the derivative
of the whole test in (4). This gives precisely the desired
derivative at $i$ with the other variables frozen. The
derivative of the whole test is small by Passage (1)
on $J$, since the Haar integral of this derivative is
zero. All velocity and stencil factors are independent
of the selected links of $J$ in that calculation.
For each term subtracted, the extra velocity component
in the $j$th nonaxial variable arises from an occurrence
of $g$ or its inverse. Express it at the end on the
same side as this occurrence relative to a private
nonaxial run. Formula (3) then keeps its entire coefficient
off that run. This also holds for the chosen direction
of motion of $g$ determined by $p,q$, which are axial.
Use Passage (1) on the private run with this new
coefficient frozen. Its Haar contribution is again
zero. This bounds **each** subtracted term by an
arbitrary power times the sup norm of the original
test. It works even if the axial stretch itself was
a shared segment throughout. No differentiation of
a total variation error has occurred.

For a marked nonaxial variable there is a direct proof.
Choose the private run on the other side of the traversal
in (3), or away from that traversal by using the second
run. It is private also among all axial and all other
nonaxial products. The chosen frame then has no dependence
on the run. The comparison in Passage (1) has zero
derivative and gives the required bound. This reasoning
also applies to an extra nonaxial derivative against a
short-product velocity. In every case the expansions
and selected windows were fixed before the comparisons.
A direction in (4) can use a right or left field on $g$,
up to sign and conjugation by the fixed factors. The
three-component expansion of Passage applies to them.

## 3. Short grid products

Each remaining nonempty interval has length less than
$D$. It has an endpoint $x$ off the grid, occurring on
no other short interval, because $h>2D$ and each grid
edge has at most one interior subdivision eventually.
All retained sites belong to the grid by
[Sewing (1)](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md).
Use the velocity in (3) expressed at $x$. For a specified
component $c$ rotate at $x$ about $T_c$. This particular
component of the velocity is fixed, since the action on
the vector in that frame is the adjoint and this rotation
fixes its own axis. This uses the **summed physical
stencil** with its actual gauge covariance after contraction.
In particular it would be inappropriate to rotate a
single color coordinate of an uncontracted physical
expansion. The original measure, output and history are
fixed under the corresponding change of variables,
as in Graph §3. Thus the signed sum of all incident
graph derivatives in this component integrates to zero.
The derivative in the short variable is one of them
with coefficient $1$ or $-1$. Every other term is
in a long variable. For these apply §2 with the short
velocity coefficient kept. In an axial computation this
velocity lies on another resolved interval and uses no
bonds of $J$. It also misses any private nonaxial run.
This proves the same estimate for the short variable.

Finally all counts of intervals, traversals, stencil
terms, component indices and first powers of normalization
cost at most $C_{d,s}a^{-K'}$ for some fixed $K'$.
Use Passage with power greater than $P+K'+1$ throughout.
Each term has been bounded by a measure, by transposing
on a single product and pushing to the full tuple, or
by a signed sum of such expressions. This proves (1)
and the unique Borel extension as in Weak action §2.
The counting proof does not require a common private
run across all summands. Source changes, scalar
translations and compact joint profiles are included
on every sublist by Graph §§2,4.

The conclusion at this degree separates the two
weak contributions in Weak graph (5) on its growing
graph. The individual conclusions for the additional
elementary fermion rows of Weak action have a different
bound and a fixed graph, as [Endpoints](endpoints.md)
already illustrates at degree three.
