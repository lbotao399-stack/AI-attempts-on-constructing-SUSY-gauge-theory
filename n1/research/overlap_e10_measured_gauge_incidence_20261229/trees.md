# Nested fermion rows with arbitrary retained output

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

This is the second prescription of the packet.
The gauge and gluino equations use **exactly**
the old site rule on the following domain.
No link commutator or change on the measured
gauge paths is made. The roots of the equations
may be on those paths. A test on the output
may read near any of the roots.

## 1. Separated comparison

Use $U,d,t$ from [Release §1](release.md)
and the source coefficient of
[Old contacts (1)–(3)](../overlap_adjoint_20261205/overlap_breaking_multiple_contacts_dec28.md).
Use the shared graph $W$ of
[Graph §1](../overlap_adjoint_20261205/overlap_microscopic_marks_graph_dec26.md),
including fixed polygons, and the full
centered exterior coefficient at $t$ on
the history $A$ from $t$ through zero.

Take any fixed number of elementary
**nested ternary** ordinary and corrected
equation rows in both square budgets of
[Count §1](../overlap_adjoint_20261205/overlap_local_ward_count_dec28.md)
and Old contacts, including all widths
down to one bond, the joint births or
noiseless variants, the actual profiles,
order and signs. Include any fixed number
of the gauge averages of
[Widths (1)](../overlap_adjoint_20261205/overlap_division_widths_dec25.md)
at widths at least
$$
                   u=\min\{3^k:3^k\ge y^7\}                       \tag{1}
$$
in fine bonds. These may use bounded gauge
functions of their stencil links. Use
arbitrary bounded jointly Borel tests of
the observed variables $(W,A)$ including
tests of all the retained slots. This
subclass uses no extra four-run, six-run,
local-frame or fixed-anchor fermion rows.

Let $\nu_q(U)$ use the old $G_A$ on all
unpaired columns, with its fixed gap from
the final positions in $U$. Here $A$ in
the subscript of the mask denotes the
unpaired sites, as in Setting. Let $P_N$
be the scalar comparison polynomial of
[Table §§1, 4](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md)
in the elementary labels, with the fixed
shuffles, $E$ the gauge factors and $H$
probability product Haar on the fine links.
Write $\nu(U)$ for the same coefficient
on the history without the measurements.
Then
$$
 \boxed{\displaystyle
  \big\|\nu_q(U)-\operatorname{sgn}\,
        W_*(P_NE\,dH)\otimes \nu(U)\big\|_{\rm TV}
                         \le C_{t,d,q}a^{1/4}.}                    \tag{2}
$$
Smooth joint profiles are allowed as in
Setting. The estimate is at fixed resolutions.
There is no restriction on the fixed
weights of the equations. In particular
(2) holds for a growing calibrated row
without dropping that row in the measured
or unmeasured coefficient.

## 2. What can be removed to arbitrary power?

First fix the elementary assignments and
the sites of the gauge averages, including
the sites used for scalar pairs. Work
before integrating the exterior output.
Use the same unused-stretch replacement
as [Compression (2)](compression.md) with
no transpose. In this use we retain
the full output. More explicitly, expand
the fixed microscopic rows and any
additional original slots as in Graph §2.
Use the two truncations of
[Integration §2](../overlap_adjoint_20261205/overlap_breaking_multiple_release_dec28.md),
with the original fixed-order force and
chain bounds from
[Every weight, Lemma 1](../overlap_adjoint_20261205/overlap_equations_every_weight_dec29.md)
for the larger rows. They cost only a
different fixed power of $M$ before the
chain or face error. The remaining
microscopic entries at each assignment
use boundedly many coordinates and windows
of radius $C(1+y)^2$, as well as the
first-column windows for any output
multiplication. Their sum of absolute
costs is at most a fixed power of $M$.
This representation uses the full
$\rho_{I,t}$ of
[Passage (1)](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md).
Later substitutions and all observations
at $t$ and below are allowed in the
complement. Apply
[Source §2](../overlap_adjoint_20261205/overlap_coincident_marks_source_dec26.md)
on the stretch of length $D_*=\lceil y^6\rceil$.
Exclude the extra fixed windows separately
in each term. Use the power needed for
the sum of all costs, including all the
positions and the number of applications.
The comparison costs $O(M^{-P})$ for
every $P$ in total variation. Direct hits
of unpaired sites on microscopic letters
also cost $O(M^{-P})$ by the same
truncation and $G_A$, as in Old contacts
§2. Their signs are kept in this estimate.

These replacements take one Haar product
for one shared variable and leave the
**original marginal** on the remaining
arguments. Thus one can still use site
rotations on that marginal after summing
back the original measured contractions
and the microscopic rows. Neither the
absolute expansion nor the truncated rows
are used in claiming an exact symmetry.

## 3. Where the remaining short windows are

Here is the geometric point for (2).
The grid of width $u$ in (1) is much
finer than any of the fixed physical
grids and the slow grid of $W$. It
divides all those widths, every gauge
width in §1 and the width in fine bonds
of level $t$, eventually. We will only
use its **occupied intervals**, without
ever requiring it to fit in a polynomial
in $y$.

First remove the nonaxial polygon
representatives after the usual subdivision,
as in Graph §3 and Old contacts §2. At
these fixed assignments there are only
polynomially many straight runs in $y$
from all other paths and gauge stencils.
In particular a descending ternary path
uses at most four runs per place and has
$O(1+y)$ places. A nonzero transverse
slope supplies order $a^{-1/4}$ distinct
transverse lines of macroscopic ticks
in an interior interval. This is why
it is important **not** to expose the
whole $u$ grid here. Likewise remove an
axial polygon representative off the
lines of this grid. Its fixed interior
interval has positive physical length.
The other paths on this line can use
only the parts below width $u$, each
in one $u$ cell, of total length at
most $C(1+y)^C u$. The other axial
intervals were already subdivided.
Thus an unused stretch remains. Use
§2 on these representatives.

In each $u$ cell mark as exceptional
the presence of a site of an **unpaired**
column. At most a fixed number of cells
are exceptional. On the other cells
average by the independent site rotations
off the $u$ grid, fixing for now any
remaining polygon ends. This is an
exact symmetry with the retained output
unchanged, since the sites of $t$ are
on the grid. The remaining physical
rows are singlets. In particular a row
inside a cell does not give an additional
pinned vertex.

Use the following consequences of
[Forest §1](../overlap_adjoint_20261205/overlap_division_forest_dec25.md)
and [Sewing §3](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md).

* Every nested product is the composition
  on its chain of ternary ancestors.
  The part below $u$ belongs to the one
  cell of its lower end. A product
  starting at a still smaller width
  may have only this part. Through
  vertices of unrelated traversals
  supply no additional endpoints.
  This is the endpoint forest, with no
  assumption about independence of paths
  that share fine links.
* Without another fixed endpoint in
  such a cell, the joint averaging on the
  lower forest gives product Haar on
  its edges by eliminating leaves.
  Keep repeated and inverse edges in
  **one** evaluation. With a fixed
  polygon endpoint keep only the
  product on its chain, averaging the
  other edges as in Sewing. Distinct
  fixed endpoints eventually lie in
  distinct cells. If a retained descent
  ends off the grid lines, with its
  polygon arguments already removed,
  now rotate at that site as in Graph
  §3. Every occurrence on the lower
  forest uses the **same** remaining
  chain product, so this rotation removes
  that joint argument. An off-vertex
  endpoint on a grid line uses just the
  line from its cell corner. The same
  rotations work in
  the bare Haar comparison. Seam signs
  are numerical factors.
* Leave every lower product in an
  exceptional cell untouched. Reserve
  as short also each whole grid edge of
  side $u$ sharing a bond with these
  particular products. Such edges are
  within $C u$ of an unpaired site.
  There are only boundedly many per
  exceptional cell. This reservation
  uses **bond** intersections. Crossings
  of complete products at sites do
  not require new cuts.

Every other product now uses the grid
of width $u$, with the indicated axial
splits. Split into edges of side $u$
and at the remaining polygon ends.
The number of edges used is at most
polynomial in $M$, since the length of
the original lists is. Replace every
unreserved interval of length $\ge D_*$
by §2. Distinct intervals do not share
a bond. Although the *count* of intervals
can be large, it gives no new exclusions
on any of these stretches. For each
remaining shorter interval on an
unreserved edge use the free end at
the interior polygon vertex as in Graph
§3. A vertex in or adjacent to an
exceptional cell can instead be retained
with its incident short intervals. All
such intervals are still within $C u$
of an unpaired site. Elsewhere the
vertex touches no other short interval,
since $u>2D_*$ and each edge has at
most one split. Neither a surviving
lower chain there nor a polygon traverse
is an extra variable on top of the
split edge products.

We are left with windows of polynomial
size in $y$, **all** within $C u$ of
unpaired sites. This applies also
if two exceptional cells are neighbors.
Keep every overlap inside the same
window or take the union as in Frames.
In particular when there is no unpaired
site there is **no window left**.
Under $H$ every step was exact. This
last case therefore gives the actual
joint Haar comparison to arbitrary
power, including all the small nested
connectors.

## 4. Summing the assignments

For nonempty unpaired lists take first
the endpoint and root restrictions of
Old contacts §2, before the reduction in
§3 at each allowed placement. These tests
use the arbitrary-power estimate of §2
and invariance at sites off the retained
vertices. The extra gauge stencils at
fixed sites have a fixed number of
straight runs each and are legitimate
witnesses. In particular the counting
argument is applied **before** introducing
any new $u$-grid vertices. It costs
only a fixed power of $y$ as in Old
contacts (5). To recall the argument,
one sums two weights in a root class
by counting Cauchy–Schwarz. A singleton
root must belong to the polynomial
list of fixed ends, including all
retained sites. The unused last stretch
or the short rotation of
[Endpoint §§1–2](../overlap_adjoint_20261205/overlap_measured_endpoints_dec27.md)
requires a terminal witness. An incoming-free
path costs only $C(1+y)^C$ after its
inverse square. In each cycle pay the
free sites of a smallest side by two
inverse squares. The larger microscopic
weights change only the power requested
in the unused-stretch errors.

The remaining short components and the
slots are at the required gaps by $G_A$.
Apply the window argument of
[Frames §2](../overlap_adjoint_20261205/overlap_breaking_multiple_sites_dec28.md)
with the bound [Release (1)](release.md).
More explicitly, at any finite outcome
partition average the components together
with their coordinate tensors, fixing
the embedded $t$ vertices. A component
of polynomial diameter contains at most
one such vertex. The outcome sum at a
common argument is bounded by the
color factor of Frames, even when many
short pieces are read. Haar integrals
and deterministic contractions above
have supremum cost at most the product
of the original matrix bounds. They
need no absolute sum over intermediate
color choices on a growing number of
edges. One may take the entire joint
image of the short bonds as outcomes
and apply the common composition at the
end. The rectangle argument for total
variation in
[Networks §4](../overlap_adjoint_20261205/overlap_measured_networks_dec27.md)
therefore applies.

With $m$ unpaired paths and $j$ output
multiplications this gives, apart from
$C y^C\exp(C y^\eta)$ for $\eta<1$,
the power
$$
                   a^{m/2+(3/2-\epsilon)j}.                        \tag{3}
$$
An ordinary centered row supplies $\sqrt a$.
A corrected equation left over after the
direct-hit estimate must multiply the
output, paying $a^{-1/2}$ against the
column gain in Release. The same
calculation for an ordinary output
multiplication has one spare power.
This proves the $a^{1/4}$ estimate for
all unpaired terms.

With an empty unpaired list the scalar
pairs of (1) in Columns have total absolute
weights at most polynomial in $y$ by
Count §1. Nested mixed contacts and births
have exactly the comparison connectors.
Discard the ordinary fine half pair by
its extra $a$ and Release (1) with the
windows empty, after the Haar comparison
of §3. The remaining terms give (2).
For a joint test first use the smooth
box expansions of Old contacts §2 in
all positions including unpaired sites.
The required gaps and the counting
bounds are uniform in each separated
box, and finite differences on the mask
use the same smooth bounds. This proves
(2) on the specified test balls.
