# Moving the graph, the mean rows and the same measured noise

OpenAI Codex, 2027-01-01. We use the arguments for
[graph layers](../../research/overlap_adjoint_20261205/overlap_joint_covariance_graph_dec27.md),
[refinements](../../research/overlap_adjoint_20261205/overlap_joint_covariance_cells_dec27.md)
and [common increments](../../research/overlap_adjoint_20261205/overlap_joint_covariance_births_dec27.md)
with [sewing](sewing.md) and [whole](whole.md).
The construction below is on the physical marginal.
Every new graph or ray is an original type of test.

## 1. Displaced intervals

Move the entire measuring system by a common rigid
motion. This includes the ordered axes, each corner
and anchor, the relative coordinates of profiles,
the orientation and order of all intervals, the
endpoint frames and the choices at ties. Work on a
compact lift eventually inside the AP seams. A change
of sheet transports the sign of every spin slot.
Fundamental graph products do not carry this sign.

For any finite graph include all fixed positive widths
used by connectors and gauge averages. Subdivide collinear
pieces keeping each nonempty interval of the actual
rounded lattice graph. In particular the chosen time
rounding at equality in resolution §2 can leave a
one-bond interval, or put entire horizontal segments
on different parallel lines. Keep the signed order of
the two layers. To realize this by ordinary polygons,
before the rigid motion move the grid time $t$ to
$t+\epsilon\sigma(t)$ with $\sigma=0,1,-1$ according as
the grid vertex agrees with, lies above or lies below
the polygon layer at equality. Apply it at every width
on this level, leaving the polygon vertices fixed.
Use $\epsilon$ less than a quarter of every positive
difference among these finitely many time coordinates.
Spatial grid ties already agree. For a reflected copy
take the image of the actual convention, including
the reversed order of its normal layers.

Join successive displaced grid vertices by straight
intervals and then move the system. The resulting
fixed polygon arguments have the original subdivision
and shared-interval relations by construction. Crossing
without a shared interval adds no constraint on the
unsplit products. Exact composition with reversal in
lines §2 and variation convergence in sewing (2) give
one independent fundamental SU(3) Haar product per
nonempty interval of the subdivision. Use its actual
inverse, conjugate, powers or octet at all repeated
readings. This includes the interval of length
$\epsilon$ representing a nonempty fine step.
Multiplying adjacent independent Haar variables
preserves Haar and independence across disjoint
old intervals. Thus all sufficiently small fixed
$\epsilon$ give the same marginal on named arguments.
There is no cutoff-dependent displacement limit.
Supports can be enlarged arbitrarily little.
An extra connector using a vertex uses that actual
layer. With separated systems choose the enlargements
inside disjoint regions.

## 2. The mean and equation

For a fixed width $u=3^j/32$ and a cell of corner $X_i$,
write the ordinary mean and equation in the original
units as $a^{1/2}v_i^t\lambda,a^{-1/2}v_i^tD\lambda$
with $v_i(z)=a^2 R_{X_i,z}^t f_i(az)$. This includes
the weight divided by $u^2$ for the within-cell
profiles of sewing §3. Always polarize the equation
self subtraction on the full set of coordinates
before combining rows.

The target mixed entry on transported cells is
\[
         \int_{i\cap j} f_i(x)^t C^{-1}Q_{ij}f_j(x)\,d^4x ,        \tag{1}
\]
where $Q_{ij}$ is the connector of connectors §1
from the ordinary corner $j$ to the equation corner
$i$ on the displaced graph. Here $C$ acts on spin,
$Q$ on colour. To realize (1), refine by the moved
cells $A$ of side $v_l=3^{-l}/32$. For each such
cell use one class for trees, one class per oriented
first-axis line of the four-run corners and one
per second-axis line of the six-run corners, keeping
the latter two families separate. For every pair
of a small cell and a class choose a distinct
interior ray anchor, different also across $l$.
There are only countably many choices on the
lifted grids. Avoid the grid vertices. For any
finite list of other fixed rays these anchors are
therefore disjoint from them for all late $l$.

Use an auxiliary displacement in §1 less than $v_l^2$
and small enough for the graph at this refinement.
For trees use the small cell corner as intermediate
vertex. For a straight class use its line at the
longitudinal lower coordinate of $A$. In either
case the intermediate vertex lies in the closure
of every relevant original cell before the small
displacement. Use one common initial polygon from
the anchor to that vertex, then go to $X_i$ by the
inverse descending digits or the straight interval
in the class. Denote the adjoint transport to $X_i$
by $L_{i,A}$. In $A$ take the original ray to this
anchor with coefficient $L_{i,A}^t f_i$. Expand in
the 32 spin-colour coordinates with bounded Borel
coefficients of the same graph. All products lie
within the prescribed enlargements by convexity.

For equal classes the equal-anchor matrix is exactly
$L_{i,A}L_{j,A}^t=Q_{ij}$. The initial segment
cancels by orthogonality. Nested descending cells
pass through the smaller corner, and straight
intervals compose by subdivision. The displacement
preserves all these orders. Unequal classes give
zero, also against the other fixed anchors for large
$l$. These identities hold before Haar integration,
so a Borel test may read the very same connector.
After cancellation only original positive widths
remain in the named graph.

For smooth realizations cut the small-cell profiles
off within $v_l^2$ of the faces, fully on past
$2v_l^2$, after convolution of the zero extension
at radius less than $v_l^2/4$. Each original cell
loses at most $16u^4 v_l$ volume and the remaining
profile error is $\le C v_l^2$ by Lipschitz continuity.
Thus the change in each mixed entry is $O(v_l)$
uniformly in the graph. All test orders are finite
at fixed $l$.

## 3. Noise at the same graph vertices

Let $u_k=3^k/32$ for $-l\le k\le l$ and put
$\delta_{-l}=u_{-l}$, $\delta_k=u_k-u_{k-1}$ otherwise.
Inside each moved $A$ choose distinct original cells
$B(A,k)$ of one much smaller common ternary width
$w=w_l$. A ball of radius $v_l/4$ contains an
original-axis cube of side $v_l/5$. Choose $w$
so that even after discarding two boundary layers
it has at least $2l+1$ cells, with room around
their corners for both signs of neighboring edges.
For a fixed list take $l$ large enough to include
its physical widths.

At $B$ use the actual ordinary difference
\[
           w^{5/2}(\chi_j-h^{-1/2}Q_h\lambda)_B,
                     \quad h=w/a=3^j .
\]
By births (1),(2) the mean cancels identically,
so it has zero pairing with all noiseless rows and
equations. Between these differences at this one
width the matrix is zero for distinct cells and
$w^4(w-a) C^{-1}\otimes I_8/2$ in the same cell
by coisometry. At fixed $w$ its limit has $w^5/2$.
This is the skew matrix before the quadratic
exponent factor $1/2$.

At the grid corner of $B$ use the seven signed loops
of moments §1 on the grid of width $w$. At the
displaced polygon vertex for the lower corner of
$A$ use seven triangles based there with private
segments in the small enlargement of $A$. The
ordering of all seven is fixed once. Each collection
has independent fundamental Haar products under its
marginal. In the grid condition on the common bonds
and use a private bond per loop. In the polygon
case use one private interval each. Extract real
octet columns and take the frames of moments §1
with the same convention at rank loss. The failure
set has measure zero since a seven-minor is real
analytic and can be nonzero at seven small independent
Lie directions. There is no isotropic-direction
assumption on the adjoint orbit of a single SU(3)
element. Extra bounded observations on the graph
do not change this null assertion. Denote by
$S_{A,k}$ the polygon frame times the transpose of
the grid frame. This is a bounded Borel orthogonal
map almost surely, equivariant at both ends by
the actual adjoint, including cancellation of the
two normal signs under colour conjugation.

Let $T_{i,A}$ denote just the transport from the
small vertex to $X_i$ in the tree. For every noisy
row at $u_i$ on this cell add the differences above
for $A\subset i$, $u_k\le u_i$ with coefficients
\[
       (v_l^4\delta_k/w^5)^{1/2} S_{A,k}^t T_{i,A}^t f_i .
\]
The same difference is used at repeated $(A,k)$.
The squared noise budget sums to $u_i^5 |f_i|^2$.
The separate costs of the two cancelling pieces
are finite at each fixed $l$. The common entry after
both physical limits is
\[
   \sum_{A\subset i\cap j,\ u_k\le\min(u_i,u_j)}
     \frac{v_l^4\delta_k}{2}
            f_i^t C^{-1} T_{i,A} S_{A,k}S_{A,k}^t T_{j,A}^t f_j
       =\frac{\min(u_i,u_j)}2\int_{i\cap j}
                         f_i^t C^{-1}Q_{ij} f_j\,d^4x .            \tag{2}
\]
Here the $f$ are the prescribed cell constants.
The extra frame arguments disappear before projection
to the named graph. No new random noise or unrelated
endpoint identification has been used.

## 4. Passage

Take first $N\to\infty$ at fixed $d$, then the
selected $d\to\infty$, then $l\to\infty$. At each
fixed refinement these are actual finite source
combinations. Use the ordered exponential of (1),(2)
and the unchanged other entries of sewing §3.
The errors of §2 cost $O(v_l)$ per final coefficient
in variation by telescoping over its finitely many
pairs with bounded limiting entries. Restriction of
named graphs, inversion and repetition commute with
these calculations. For a reflected system use
the images of the actual paths and the same real
positive square roots. The construction preserves
strict positive margins on either side for tests
whose entire cells lie in the respective halves.
