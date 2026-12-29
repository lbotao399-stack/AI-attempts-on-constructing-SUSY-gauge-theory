# Which measured and varied families have the density estimate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/65f1dab44d68e0795e32594a45d3216d77240772).

## 1. Rules for using the estimate

Use [Space](space.md), [Conditioning](conditioning.md)
and the **specific** hypotheses and completions of
each comparison below. In particular keep the smooth test
orders, fixed degree, choices of onsets and the domains
of the asserted variation estimates. The claim is an
upgrade of norm **in the graph variables only**.

Write $p(\mu)$ for density on the resolved graph $x$
of [Space (1)](space.md). The following rules will
allow us to apply [Inversion (4)](inversion.md).

* At each fixed choice of earlier resolutions apply
  Space to a difference $\mu-\mu'$ in the class, with
  a common projection. In the estimates for the two
  errors take the larger of the two constants and the
  smaller decay constant. Then
  $$
     \|p(\mu)-p(\mu')\|_{C^r}
       \le C_{r,V}\|\mu-\mu'\|_{\rm TV}
                                   + C_r e^{-c_r y^{3/2}} .         \tag{1}
  $$
  A product $dx\otimes\sigma_N$ costs no additional
  exponential error, even for a varying $\sigma_N$,
  since one includes the constants. Similarly one
  can tensor one of the densities with a bounded
  graph-independent factor, or apply a bounded
  linear map on the other variables. The first
  constant does not grow with the size of those
  factors. When the norm of the map costs a power of
  $1/a$ at fixed earlier choices, it is absorbed
  into the second term only, with the full image
  variation still required on the right.
* If the variations converge on a common space, one
  may instead apply (1) to **two cutoffs**, using
  the sum of their errors. This proves convergence
  of the densities, identifies the limiting measure
  by integration, and puts its density in the fixed
  representation space. The limiting graph space
  here is the resolved one. In particular a comparison
  measure on this space can be used before projection
  to any coarser graph.
* At fixed period use the refined graph as one fixed
  observation throughout the proofs of the variation
  estimates. This is legitimate in
  [Schedule §§1,3](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md)
  and [Sewing §3](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md).
  Use all the elementary intervals themselves before
  the last composition. On the axial grid these are
  exactly the independent intervals in that proof,
  including any one-bond pieces. On the other
  representatives the same private interior runs
  suffice. This does not add more observation lines,
  or more short-end constraints. The variation
  arguments allow Borel tests on this resolution
  before the final graph map. Where a fixed
  comparison uses further measured grid edges, use
  the joint grid and marginalize the extras. For a
  coordinate made of several axial edges one may
  retain its product as before. No inference of
  variation on a finer space from a bound only on a
  coarser image is valid in general.

In all these applications $V$ can be chosen depending
on the number of graph variables, degrees, fixed lifts
and geometric multiplicities, independently of earlier
event levels, $t$ and $N$. Indeed these indices change
neither the number of microscopic insertions at fixed
degree nor the number of times a single chosen stretch
is traversed by a bounded list of paths. Shrinking
stencils can be avoided before making that count.
Retained output indices are fixed by the short-end
rotation for each fixed $t$ at sufficiently large $N$.
Thus a variation bound such as $c_{q,d}M_{s,t-1}^{-1/20}$
in a **completed** comparison can be used in (1)
without inserting a factor depending on $t$. One
includes the new exponential error at the **last**
onset in $N$ at fixed $q,t,d$. For local period
tests use fixed observation data with bounded
numbers of graph coordinates and bounded
multiplicities in the lifts, as for a fixed local
graph lying inside the expanding periods. For a
graph increasing with the period the conclusion
in $C^r$ is per period unless these constants are
controlled. Integrated variation comparisons keep
their original scope.

## 2. Verifying the microscopic terms

Take deterministic measured rows first. The following
checks all refer to **actual integrals**. In estimates
with a graph test keep it external. In particular
a passage in these checks is never an independent
copy of a passage in the test.

1. Use the measured expansion of
   [Conditioning §2](conditioning.md) with full
   output in place of the empty coordinate. Pairing
   to an output letter is a column on its original
   first-step window by
   [Variation (7)–(8)](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md).
   To append a batch at $t$ take its fixed finite
   linear combination of output readings and the
   subsequent conditional kernels. At fixed $t,d$
   the maps, including the earlier local changes,
   have bounds depending on that choice, by
   [Ward limits §§1–5](../overlap_adjoint_20261205/overlap_local_ward_limits_dec28.md).
   Integrating them preserves the required geometry.
   This uses the physical contractions prescribed
   there, not an assertion of a uniform bound for
   every possible retained output after those
   changes.
2. For a physical stencil at $N$ and for raw or
   centered equations use
   [Weak graph §§1–2](../overlap_adjoint_20261205/overlap_variation_graph_dec27.md).
   Undo centering at the fixed total degree. Besides
   the original centered slots, the resulting
   factors are half forms, bounded site stencils,
   output columns and entries of the overlap
   kernels, including the derivative of $D$ from
   the exponential. For a link derivative keep the
   **weighted** force. [Kernels §§1–3](kernels.md)
   pays every fixed order needed after the additional
   separated pivots. For the equation rows and the
   deletions the requisite short-end rotation is
   covariance of the original contraction, including
   both signs of an occurrence. One can first sum
   all split terms required by this covariance.
   For a physical list alone the original force,
   equation, deletion and history derivative
   measures also satisfy Weak graph (2). The
   fixed-graph decoupling then has error $O(a^P)$
   in $C^r$ with variation in the retained variables,
   for every prescribed $P$, by (1).
3. For the raw marked polynomial integrals and all
   earlier subtractions of
   [Marked (1)–(8)](../overlap_adjoint_20261205/overlap_marked_action_dec29.md)
   use its §3. The stencils, mixed skew deletion
   and earlier incidence terms there have the
   same polynomial cost as in item 2, at fixed
   input weights. Projections give numerical
   coefficients and tests, and the scalar
   functionals act on the original profiles.
   These operations include the actual complement.
   The same conclusion holds for the unvaried
   physical product by
   [Graph §§1–2](../overlap_adjoint_20261205/overlap_microscopic_marks_graph_dec26.md).
   Keep any exterior output and history allowed
   in those estimates. There is **no** such
   decoupling of a measured stack containing
   its own adjoint paths with the graph.
4. Append the measured list to the unvaried
   physical readings and to the completed pure
   insertions of
   [Calibration §§4–5](../overlap_adjoint_20261205/overlap_completed_calibration_dec28.md)
   and Ward limits. The expansion in
   [Near §§1–3](../overlap_adjoint_20261205/overlap_local_ward_incidence_dec28.md)
   makes the masks functions of positions. At
   fixed event scales all their derivatives in
   use, including the central differences on
   the full product, cost at most a fixed power
   of $1/a$. On the terms with earlier changes
   keep the original earlier output, as in item 1.
   On a continuing term use item 2 plus the
   measured expansion. The bounds of Calibration
   (1)–(2) and
   [Coefficients](../overlap_adjoint_20261205/overlap_local_ward_coefficients_dec28.md)
   are polynomial for this purpose. For example
   a cost $M^\epsilon$ here only multiplies a
   microscopic exponential error. It cannot be
   applied to a general small variation remainder.
   This covers $\mathcal B_*,\mathcal B_R,B_L,B_G$
   and each of the six completed rows.
5. For the elementary variations of
   [Observations §§1–3](../overlap_e12_physical_draw_actions_20261229/observations.md)
   the shift on the full coefficient and its
   equation hit have the same original windows,
   a velocity at a prescribed bond and a bounded
   list of paths split at prescribed hits. The
   derivative on a shrinking gauge factor is a
   bounded coefficient on finitely many straight
   shrinking runs. Include their site assignments
   before estimating. The sums over marked
   occurrences cost only a power of $1/a$.
   For a differential of one local column and
   its vacuum number use Space item 3. The
   adjoint rule under rotation holds for the
   differential of the covariant stencil with
   the **transported** velocity, by the weak
   formula of
   [Differential §§1–2](../overlap_adjoint_20261205/overlap_local_differential_dec29.md).
   Singular ranks require no second derivative
   in a selected pivot window. All other local
   columns are unvaried. The substitutions and
   $K_\alpha$ are covered by Conditioning §2
   followed by item 1.
6. For a mark acting on the graph itself first
   apply (1) at order $r+1$ to the velocity
   measures of [Response (1)](../overlap_e12_weak_graph_derivative_20261229/response.md).
   The incidence with the equation at the
   velocity has already been removed as in
   [Weak action (1)–(3)](../overlap_e12_weak_graph_derivative_20261229/weak.md).
   The factors exposed by the prefix are adjoint
   products. For a nonaxial path the prefix
   is a part of the given representative, with
   its single additional cut. Use either a
   whole or an unused subinterval between its
   ends, as in Transfer §3 there. The exposed
   color at the initial point costs at most one
   extra adjoint for the short-end orbit.
   Response gives $O_{t,d}(y^{-2/5})$ for the
   velocity variation with the full stack and
   the output. Its weak action has density minus
   the invariant derivative of that density,
   including the indicated signs at negative
   traversals. This follows by integration by
   parts with Haar in that coordinate. Hence
   its $C^r$ norm is $O_{t,d,r}(y^{-2/5})$.
   For the original physical graph motion without
   elementary measurements, the stronger estimate
   [Physical (1)](../overlap_e12_weak_graph_derivative_20261229/physical.md)
   applies to the **transposed sum**. Use the
   product map from the finer grid there to the
   fixed resolved graph, differentiating after
   composition and counting every traversal.
   The fixed ternary grid is contained in that grid
   eventually, with the same polygon ends. Pushforward
   contracts variation. Alternatively use its §§2–3
   directly on the fixed intervals with the private
   stretches of Transfer. To use the small bound
   **after** summation observe that $\Pi$ commutes
   with all invariant derivatives. It includes
   whole representation blocks. The total
   transposed density therefore has projection
   error in $C^r$ at most the sum of the velocity
   projection errors in $C^{r+1}$. These are the
   errors in Space (2) by item 2 with the additional
   path just considered, grouping the whole velocity
   in each of the fixed coordinates and frames.
   The projected density costs at most $C_{r,V}$
   times the variation of the transposed sum.
   This gives $O(a^P)$ for every fixed $P$ on the
   fixed graph, without claiming this for every
   velocity separately.

Consequently [Conditional (2)–(6)](../overlap_e12_physical_draw_actions_20261229/conditional.md)
holds with densities, with its estimates in $C^r$.
In particular use the exact $D_\alpha=B_\alpha+
K_\alpha-A_\alpha^{\rm obs}$ for the completed
conditional derivative. A transposed derivative
in item 6 is estimated separately, with the
extra derivative, before using (1) on the other
terms. This step avoids assuming that the
undifferentiated class of Space automatically
contains all distributional derivatives. For
[Marks (1)–(6)](../overlap_e12_physical_draw_actions_20261229/marks.md)
the new insertions are those of items 1 and 4
with the finite numerical and profile operations
of item 3. The fixed scalar test bound follows
from [Bounds (3)–(5)](../overlap_e12_physical_draw_actions_20261229/bounds.md).
No separate variation limit for an uncompleted
subtraction has been used.

## 3. Several equations

Apply (1) also to the measured products of
[Several (7)](../overlap_adjoint_20261205/overlap_several_equations_dec29.md),
[Gluino (6)](../overlap_adjoint_20261205/overlap_gluino_equations_dec29.md)
and [All (5)](../overlap_adjoint_20261205/overlap_all_equations_dec29.md)
with their own assumptions. Take a fixed number
of slots including both chiralities, the
calibrated generators and the allowed additional
null slots. Retain their measured domains and
their evaluation of the exterior output on the
physical list.

Here are the additional checks. At fixed
resolutions a consumed slot stays at $t$.
A surviving slot at $N$ is a literal insertion
or current on its prescribed test. The even
numbers in Gluino (5) are numerical factors
with the indicated polynomial cost. By Gluino
(2), All Lemma 1 and
[Force §2](../overlap_adjoint_20261205/overlap_equation_probes_dec27.md),
the added microscopic factors are fixed-weight
stencils, letters, weighted forces and overlap
entries or their link derivatives. The bare costs
before taking the sharper selected-row estimates
are at most powers of $1/a$. The same holds for
the $\beta_N(U_*)$ terms of Several (1).
One can use the original kernels with their
truncations only in Passage, and the original
weighted force in Kernels. In particular this
argument does not infer control of the graph
derivatives of a discarded force from a small
variation bound on that force. A fixed number of
the stencils and weighted faces are avoided on
each private interval. The products of gauge
singlets do not increase the short-end degree.
The measured factors are the same as in items
1 and 4. Thus the hypotheses of Space are
unchanged, with larger fixed degree bounds.

In consequence the convergence of those completed
products at fixed period holds in $C^r$ on the
resolved graph with variation in the other
retained variables, using the profile order of
the underlying comparisons. On fixed local
observations as in §1 the same is true after the
period limit. The limiting density is the density
of $\mathfrak m_K$ times the same simultaneous
physical product, with its original permutation
sign. This conclusion includes the $16+40$
equations through weight $9/2$ and the additional
gluino equations allowed in Gluino. It adds no
higher gauge equation to that list, no ray to
the hypotheses of All, and no arbitrary exterior
output to its limiting assertion. None of the
convergence arguments transfers a link derivative
from a literal row onto the measured paths.
