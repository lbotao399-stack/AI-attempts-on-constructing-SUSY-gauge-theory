# Moving physical cells using the same observed fields

## Interval and vertex laws

Use a common proper rigid motion with specified spin lift on the
measuring system. Carry the ordered axes, digit and run rules,
oriented stencils, cell frames, corner and anchor incidence,
seam trivializations and choices at equality. First stay on
a compact lift. Spin tests are pulled to the moved positions
with the inverse transpose spin matrix. No spin sign is attached
to a gauge holonomy.

Subdivide the named graph including its connectors. By
[the common rounding](paths.md) and [the fixed graph limit](resolution.md)
equal endpoints use the same site. Carry reflection with the
actual reflected rounding. All surviving intervals, and
coincidences and reversals among them, are preserved. One may
also realize two ordered layers at a tie in a transported
chart by displacing the distinct levels by their signed order
times a positive $\epsilon$ less than a quarter of the least
positive spacing divided by their number. Use the same level
on every incident edge. Subdivide before the displacement.
A nonempty interval must remain nonempty. On a coincident
layer use no displacement. With the common convention here
no splitting of an identified vertex is used. Separated
reflected systems can be treated in their own charts.

On the connected simple cover this gives one Haar variable
per distinct interval, with the same multiplication and
inversion. On the central torus it gives one flat vertex
law in the lift. Use the common component frame at each
vertex and the correlated lifts of [the finite sum](count.md).
Internal vertices cancel from a product by multiplication,
and adjacent distinct simple Haar intervals combine by
Haar convolution. Thus these laws project to the same
named arguments. This proves stability under finite
refinement, including any arbitrarily small fixed positive
separation used to realize distinct layers. On an original
torus link use the weak statement of [the central graph](central_graph.md).
Variation holds on the common comparison coordinates with
the flat draw. A discontinuous test of a collapsing torus
loop is not justified by weak convergence.

## Transported profiles

Here is a realization of the rotated mean and equation tests by
the original rows, using the [ray refinement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/grids.md).
For each positive width $u=3^j/32$ take its actual row profile
$f_i$ on cell $i$, in the units where an ordinary mean has
fine column $a^2 R_{X_i,z}^T f_i(az)$ with transport to
corner $X_i$. The mixed entry from cell $j$ to cell $i$ is
$$
       \int_{i\cap j} f_i(x)^T C^{-1}Q_{ij}f_j(x)\,d^4x ,          \tag{1}
$$
where $Q_{ij}$ is the [actual connector](connectors.md).
The same formula with a parallel transformation holds for
the centre on every route.

Refine the moved system by cells $A$ of side $v_l=3^{-l}/32$.
For each such cell and each of the following simple classes
use a distinct interior ray anchor.

* Use one class per digit rule.
* For four runs use one per line of corners parallel to axis 1.
* For six runs use one per line of corners parallel to axis 2,
  separately from the preceding family.

Choose these points distinct over the countable refinements
and off the grid vertices, so any given finite set of old
ray anchors is avoided for all late refinements. For a digit
rule join the anchor to the corner of $A$, then use the
inverse preceding digits, **including** the centred loops,
to reach $X_i$. For a line class use the common intermediate
point on the line at the lower longitudinal coordinate of
$A$ and return along the line. The intermediate point lies
in every relevant closed cell. The initial polygon inside
each class is common. Denote the resulting adjoint from
the anchor to $X_i$ by $L_{i,A}$. Apply the ray row with
coefficient $L_{i,A}^T f_i$ on $A$. This uses bounded
coordinate functions on the joint graph, with the finite
frame action transported at both ends. At equal anchors
orthogonality removes the initial polygon. The remainder
$L_{i,A}L_{j,A}^T$ is exactly $Q_{ij}$ by nested digit
composition or subdivision of one line. Unequal classes
and the other original ray anchors give zero in the
simple part. These statements hold **before** testing
any named graph arguments. In particular they hold when
the connector is itself read.

Use convolution at radius below $v_l^2/4$ on the
zero-extended small-cell profiles and a smooth cutoff
zero within $v_l^2$ of the faces and one past $2v_l^2$.
For a fixed original Lipschitz profile the volume lost
is at most $16 u^4 v_l$ and the interior change is
bounded by $C v_l^2$. Thus (1) has error at most $C v_l$
uniformly on the graph. The simple local columns are
handled by [their joint action](local_motion.md).
On the centre the finite transports cancel to the
parallel action between the corners even across distinct
classes. One may equally approximate the moved profiles
there by original mesh steps in the *coherent* two-norm.
Use smooth tests in the differentiated contacts. The
polarized equation subtraction is made on the full row
list before any recombination.

## Common noise increments without a new gauge frame

Use $u_k=3^k/32$ for $-l\le k\le l$, with
$\delta_{-l}=u_{-l}$ and $\delta_k=u_k-u_{k-1}$ otherwise.
Take one original-axis width $w=3^{-p}/32$ sufficiently
small. In each $A$ use distinct original cells $B(A,k)$
of this width in its interior, one per increment. A ball
of radius $v_l/4$ inside $A$ contains an original-axis cube
of side $v_l/5$, so there is room by increasing $p$.
At their corners use the actual differences
$$
       w^{5/2}(\chi_h-h^{-1/2}Q_h\lambda)_{B(A,k)},
                    \qquad h=w/a .
$$
The subscript on $\chi$ denotes physical blocking through
width $h$ in sites. By [the birth identity](births.md)
the mean cancels exactly, identically at fixed links.
Different cells at this width have zero pairing. The
same-cell skew entry is $w^4(w-a) C^{-1}/2$ times the
colour identity by coisometry. It tends to $w^5 C^{-1}/2$
before the exponential factor $1/2$.

Use as $S_{A,k}$ the adjoint of one original polygon from
this grid corner to the moved corner of $A$. Indeed the
original width is fixed before the cutoff limit, so its
grid corner is a fine site for every sufficiently large
$N$. The polygon endpoint uses that very site. Join to
the same named layer as the digit connectors. Choose a
bent segment in the cell if needed to avoid an unwanted
overlap. This works without a measurable choice of
a basis from loops, also on a quotient or a disconnected
extension. In particular $S_{A,k}S_{A,k}^T=1$ for every
draw, and the component action changes correctly at
each endpoint. Let $T_{i,A}$ be the return by centred
digits from that corner of $A$ to $X_i$. For every
noisy row use the same differences with coefficient
$$
     (v_l^4\delta_k/w^5)^{1/2} S_{A,k}^T T_{i,A}^T f_i ,
          \qquad A\subset i,\quad u_k\le u_i .
$$
Here $f_i$ is the original cell constant. The sum of
the squared birth budgets is $u_i^5|f_i|^2$. In the
coefficient between two such rows the polygon cancels
at each common increment, leaving
$$
 \sum_{\substack{A\subset i\cap j,\ u_k\le\min(u_i,u_j)\\
                      \mathrm{cells\ and\ increments}}}
  \frac{v_l^4\delta_k}{2}
       f_i^T C^{-1}T_{i,A}T_{j,A}^T f_j
   =\frac{\min(u_i,u_j)}2
       \int_{i\cap j} f_i^T C^{-1} Q_{ij} f_j\,d^4x .               \tag{2}
$$
Use the parallel connector on the central block. The
mean and equation rows have no noise to pair with this
difference. Thus no extra polygon survives even under
a bounded test of the old graph.

## Order of evaluation

First fix the finite list and refinement. Apply the
cutoff and period limits in that order, then let $l$
increase. Each fixed refinement has finite separate
costs for the two terms of the cancelling difference.
After cancellation the preceding errors in (1),(2)
telescope in the ordered exponential at fixed degree
with a bound $C_I v_l$ on the integrated absolute error.
Projection to the old graph and evaluation of bounded
coefficients preserve this bound. Thus no uncontrolled
cost of the two separate terms has been passed through
the refinement limit. Smooth profiles inside a single
chart may first be kept whole in the central part.
For disjoint regions choose the cells and additional
paths with arbitrarily small enlargements inside their
respective margins, also on the reflected side. This
realization concerns the common physical measuring
system. It does not assign rotations to individual
internal integration histories.
