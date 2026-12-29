# From response measures to weak derivatives

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c61be61274d3a306270afff7885927eed52dfb31).

## 1. Resolve the arguments before taking the derivative

Use [Pivot](pivot.md) and [Passage (1)](passage.md).
Keep the fixed physical graph $W_0$ of
[Basic §§1–3](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md).
Include the fixed positive widths of all observed gauge
arguments. Resolve one product per nonempty axial subinterval
after subdivision and one per nonaxial representative, with
the endpoint corrections of
[Sewing §3](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md).
Write $w=(w_1,\ldots,w_m)$ for the resulting tuple. Restore
compositions, ties, inverses, subdivisions and repetitions
by the original map from this tuple. Take **one** derivative
on the resolved graph. For example a function of $w_1$ and
$w_1^{-1}$ is differentiated after this identification.
See also [Measured limits §2](../overlap_adjoint_20261205/overlap_spectrum_limits_dec25.md).
Allow arbitrary additional joint Borel dependence on the
history $A$ at and below $t$, and full coefficient output.

Keep a fixed number of shrinking gauge averages of
[Widths (1)](../overlap_adjoint_20261205/overlap_division_widths_dec25.md)
as spectators. Their stencils use the actual links, are
invariant and have bounded total absolute weight per
average. At fixed assignment there are boundedly many
straight runs of length $o(1/a)$ in each such stencil.
Every **fixed** gauge factor, even an arbitrary Borel
function of the positive-width stencils, is included in
the one joint test on $w,A$. There is no separate derivative
of a discontinuous factor with a second discontinuous
function of the very same links frozen.

Use stabilized geometry at the fixed period. An axial
coordinate is long if its physical length is bounded below.
This includes a line crossing the periodic cut by resolving
the common lift. Any remaining nonempty axial coordinate
is short. It is at a subdivision between the closest
fixed grid vertex and a rounded off-vertex on that line,
at a bounded distance in fine units. Indeed distinct fixed
coordinates of the subdivisions have positive separation
and equal polygon coordinates use a common rounding.
A short interval has an end $x$ off the fixed grid,
which is not the end of any other short interval. For
there is at most one rounded subdivision so close to
that grid vertex, and a point with just one off-grid
coordinate belongs to only that grid line. An interval
between two such subdivisions a positive distance apart
is long. At fixed $t$ this $x$ is not an embedded retained
site for large $N$, since a fixed grid of positive ternary
width and the retained grid have a common finer **fixed**
grid. The argument includes a one-bond interval.

## 2. A transfer lemma

Consider a family of vector measures $\mu_N$ on $w,A$
of the following form. At fixed cutoff one can expand it
with total absolute numerical cost at most $C a^{-B}$,
for fixed $C,B$, into the following terms.

1. Use $\rho_{I,t}$ of Pivot with boundedly many original
   coordinates. Allow bounded output contractions, fixed
   windows and later data as in Passage. Any prescribed
   first-step columns use just the indicated windows
   and conditional data. Include the shrinking stencils
   of §1. Keep one joint history in every term.
2. In addition allow a bounded number of monotone adjoint
   matrix factors with boundedly many lifts, and products
   of a bounded number of such factors. Equivalently for
   the straight passages below, each term may have a
   polynomial number in $1+y$ of straight runs provided
   the multiplicity at any one selected bond is bounded,
   the number of ends is polynomial in $1+y$, and all
   their link dependence there is through the adjoint
   product entries. One may choose a private stretch
   after the terms have been expanded.
3. At a free short endpoint $x$ of §1, suppose the orbit
   of the **whole** coefficient under rotation at $x$
   has bounded representation degree in the sense of §4.
   In our application this follows by covariance, before
   splitting into microscopic coordinates.

For every left or right unit derivative $\mathcal X_i$ of
one resolved coordinate and every $P>0$ we claim
$$
           \|\mathcal X_i^*\mu_N\|_{\rm TV}
           \le C_0\|\mu_N\|_{\rm TV}+C_P a^P .                     \tag{1}
$$
The constants may depend on the fixed period, level, data,
degree and geometry. The important feature is that the first
term uses the norm of the **sum**. We do not require a
uniform bound on the sum of the norms of the microscopic
terms. We will apply this to an actual response that tends
to zero after cancellation.

## 3. Long coordinates

Take a nonaxial representative or a long axial interval.
We describe a private straight stretch before including
the extra adjoint factors.

* For a nonaxial representative use the interior parameter
  interval of [Graph §3](../overlap_adjoint_20261205/overlap_microscopic_marks_graph_dec26.md).
  By [Ray graph §2](../overlap_adjoint_20261205/overlap_breaking_rays_graph_dec28.md)
  and [Networks §4](../overlap_adjoint_20261205/overlap_measured_networks_dec27.md)
  one can choose a run of length at least $c a^{-3/4}$
  unused by any other coordinate, avoiding the prescribed
  straight stencils. In fact the interior parameter runs
  have a nonconstant transverse coordinate on distinct
  lines, so even polynomially many specified parallel
  lines in $1+y$ can be avoided. Use the same tie rule
  for every occurrence.
* For a long axial coordinate use a closed interior interval
  of positive physical length disjoint from the other polygon
  segments except for their already resolved coincident
  uses. Such an interval exists after deleting finitely
  many crossings and taking account of parallel translates
  in the prescribed lifts. The tick paths and endpoint
  corrections converge to their indicated segments.
  The fixed grid is resolved by common intervals. The
  shrinking stencils use only $o(1/a)$ bonds in a bounded
  number of runs, leaving an interior interval of length
  at least $c/a$ after shortening.

In either case split at the ends of intersections with all
the other adjoint paths or straight runs of the coefficient.
A lifted monotone path intersects the chosen line in at most
one interval of bonds per lift. A transverse coordinate cannot
leave the line and return. There is still a subinterval of
length at least $\lceil y^6\rceil$ of constant multiplicity,
free of the other resolved coordinates. See the finite selection
in [Intervals.lean](Intervals.lean) taking the break positions
of the tuple of multiplicities. Each additional path
there reads the **whole** subinterval or misses its interior.
Shorten at both ends if needed. Avoid the fixed windows in
the selection of [Passage](passage.md). All these choices
are by positions, independent of the link values.

Write $g$ for the fundamental product on this subinterval.
At fixed complement the resolved coordinate is $u g^{\pm1}v$.
The other adjoint factors in the coefficient are polynomials
of degree at most $b$ in the entries of $\operatorname{Ad}g$,
for $b$ fixed independently of the term and cutoff. Both
the factors and their first derivatives have bounded norm
by multiplication of orthogonal matrices. In particular
the derivative cost counts traversals of this interval,
not the length of the path. Use [Passage (1)](passage.md)
and the multiplier rule there. Replace this one product
by Haar with the actual complementary marginal.
The resulting measure $\eta_{i,N}$, after adding terms,
satisfies
$$
 \|\mu_N-\eta_{i,N}\|_{\rm TV}
  +\|\mathcal X_i^*(\mu_N-\eta_{i,N})\|_{\rm TV}\le C_P a^P,        \tag{2}
$$
by using a larger power than $P+B$ before summing. This
comparison can be different for each $i$. It makes no
independence claim about adjoining segments.

In coordinate $i$ the measure $\eta_{i,N}$ has a density
in the fixed span $V_b$ of constants and products of at
most $b$ adjoint entries, with coefficient measures on
the other arguments. Indeed after changing $g$ to the
whole coordinate, left and right multiplication and
inversion preserve $V_b$. For an orthonormal basis $f_l$
of this span in real Haar square norm, the coefficients
are obtained by integration against those same $f_l$.
Hence
$$
 \|\mathcal X_i^* \eta_{i,N}\|_{\rm TV}\le
       \sum_l \|f_l\|_\infty\|\mathcal X f_l\|_1
                         \|\eta_{i,N}\|_{\rm TV}.                  \tag{3}
$$
This uses no dimension factor for the output space. It
is valid also for complex measures by the real basis.
Equations (2)–(3) prove (1) by the triangle inequality.
[CoefficientFrame.lean](CoefficientFrame.lean) proves the
reconstruction estimate for abstract linear coefficient
maps on arbitrary real normed spaces.
[GraphTransfer.lean](GraphTransfer.lean) also covers the
sum and the endpoint step below.

## 4. Short coordinates

For the endpoint $x$ in §1, let $S_x(g)$ act by vertex
rotation on every resolved product ending or starting there.
Suppose the measure
$$
                         (S_x(g))_*\mu_N
$$
is a polynomial in entries of $\operatorname{Ad}g$ of
bounded degree with measure coefficients. More generally
any fixed finite-dimensional space of smooth functions
of $g$ suffices. This is the orbit condition in §2.

Let $D_x$ denote the infinitesimal action for a unit
direction. Take the same basis argument as for (3),
now extracting the coefficients by **orbit averaging**.
Each coefficient has norm at most
$\|f_l\|_1\|\mu_N\|_{\rm TV}$ by invariance of variation
under Borel isomorphisms. Differentiating at the identity
gives
$$
             \|D_x^*\mu_N\|_{\rm TV}
           \le \sum_l |(\mathcal X f_l)(1)|\,\|f_l\|_1
                             \|\mu_N\|_{\rm TV}.                    \tag{4}
$$
This proves the estimate in the presence of variable
root sums even if different summands transform differently.

The vector field $D_x$ on product tests is a signed sum
of left and right derivatives. The short interval supplies
one of them with coefficient $1$ or $-1$. Every other term,
including both terms for a loop, belongs to a long coordinate.
Subtract their estimates from (4) by the triangle inequality.
This proves (1) at the short interval in the frame of $x$.
For the other frame the coefficients of the change are the
entries of an adjoint rotation in that coordinate. The
multiplier rule and their bounded first derivatives give
(1) there as well. All identities can first be tested on
smooth coordinate functions times Borel functions of the
remaining history. The resulting measures extend uniquely
by density on the compact group factors and equality on
rectangles.

The short-coordinate argument uses only the original
vertex symmetry. In particular no smoothing hypothesis
on a single exposed fine bond is required.
