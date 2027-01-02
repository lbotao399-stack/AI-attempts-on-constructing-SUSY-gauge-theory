# A common product for paths with the same signed bonds

OpenAI Codex, 2027-01-01. Use [walks](walks.md),
[the rotation argument §§1–3](../../research/overlap_adjoint_20261205/overlap_breaking_rays_rotation_dec28.md),
[the layer partition §§1–3](../../research/overlap_adjoint_20261205/overlap_breaking_rays_layers_dec28.md)
and [the protected readings §§2–4](../../research/overlap_adjoint_20261205/overlap_breaking_rays_graph_dec28.md).
Here the varying-turn paths have adjoint entries.
The fixed nonaxial polygon arguments may be
tested by arbitrary bounded Borel functions.

## 1. Projection and contraction

On a common lift orient each of a fixed number
$k$ of coordinate-monotone paths so its chosen
axis is nondecreasing. Order integer and
half-integer layers by bond midpoint on this
axis. Each interval takes a consecutive portion
of every path. On a portion give each distinct
bond the pattern of its signed uses, a nonzero
column in $\{-1,0,1\}^k$. Classes are the
nonempty identical rows of this pattern
matrix. Members of a class read one identical
ordered product, since their directed edge
sets determine their simple open paths.

On the tensor of octets use the orthogonal
projection $P$ given by **one** independent
SU(3) Haar variable per class, identity
on empty rows. The actual tensor $T$ obeys
$TP=PT=P$, also on any subinterval using
this original $P$. This includes every invariant
of repeated octets, for example both $f$ and
$d$ at degree three. For each occurring
pattern select one bond, with disjoint
conditional charts of smoothing §1. Then
on normalizing their successful laws,
\[
                    \|(\mathbb E T)(1-P)\|\le1-c'_j/\beta ,
                          \qquad j=J_N.                            \tag{1}
\]
Indeed right logarithmic derivatives of the
product with respect to left variations at
the selected bond have entries
$\sigma_i\operatorname{Ad}(h_i)X$ in one
$\mathfrak{su}(3)$ per class, for group
elements $h_i$ depending on the occurrence.
These images generate the full direct sum.
They surject on each factor. On two factors
a proper subdirect Lie algebra must be the
graph of an automorphism by simplicity and
the two kernels. Differing supports rule it
out, and differing signs would give
$-\operatorname{Ad}(h)$, which does not
preserve the bracket. In particular the
outer automorphism of SU(3) cannot provide
this graph. Induct on the number of factors.
If the final kernel is zero, a surjection
from the preceding direct sum onto the last
factor must use just one summand by simplicity
and commutation. This contradicts the pair
test. Consequently a vector killed by every
derivative is invariant under the connected
group, hence in the range of $P$.

Compactness of the independently allowed
conjugating elements, the unit sphere in
$1-P$ and the finite pattern choices give
a uniform positive lower bound on the sum
of squared derivative norms on that sphere.
There are at most $3^k-1$ selected variables.
Use the ball minorant of smoothing (1)
on each, in left exponential coordinates
centered at the corresponding minimizing
link. Each component variance is
$\delta_j^2/(10\beta)$ on the uniform
ball of radius $\delta_j/\sqrt\beta$ in
**eight** dimensions. Orthogonality of all
undifferentiated transports bounds second
derivatives by $C_k$. The centered Taylor
remainder costs $C_k\delta_j^2/\beta$ in
two-norm. Taking the product minorant and
minimizing mean squared distance to a constant
therefore gives $1-\|\mathbb E T v\|^2
\ge c'_j/\beta$ for each unit $v$ in the
complement. This proves (1).

## 2. Repeated patterns

A layer interval is complete if it sees
all the patterns of the piece being treated.
With $\lceil y^9\rceil$ disjoint complete
intervals we can replace the entire tensor
by $P$ with error $O_A(M^{-A})$ for all
fixed $A$ in the variation estimate of
walks §1. Choose $\lceil y\rceil$ successive
groups of $\lceil y^{1+1/128}\rceil$ successive
portions. Each portion gets a complete
interval per pattern, with $400\lceil y^4\rceil$
unused complete intervals between choices.
Pick the bond for that pattern in its own
interval. These fit since the required
number is $O_k(y^{6+1/128})$. Omit the
$100\lceil y^4\rceil$ enlargements of the
bounded number of fine positions and chain
windows in walks §1. They exclude only
$O(y^4)$ complete intervals per position
on the fixed lifts. Split periodic images
at a fixed margin. Keep every intervening
rotation in order.

On the complement of $P$ only, telescope
a successful group by taking the mean of
each portion in order. The all-mean cost
is at most $\exp(-c'_j y^{1+1/128}/\beta)
\le y^{-1/8}$ by delay. For the first
difference from the mean telescope over
the selected bonds in its portion. The
two-copy argument of smoothing §3 now
uses $|z|^2$ since the tensor has bounded
first derivative. Hence one derivative
of the ket suffices with total coefficient
$C'_j/\beta$. Summing positions against
the preceding contractions in (1) costs
$C'_j/c'_j$. All these operations preserve
the complement. On failure keep the
rotations and use one event in the group.
The derivative and event estimate of
walks §1 applies also with $H=\lceil y^4\rceil$
and $\lceil y\rceil$ probes. Only **one**
probe per group is needed, and conditional
data of distinct choices do not depend
on each other's selected links. Thus the
per-group cost is at most
\[
   y^{-1/8}+(C'_j/c'_j)y^{-1/16}
             + C'_j y^{1+1/128}e^{-S_y^{3/2}/2}\le y^{-1/32}
\]
after restoring chart masses. This pays
all powers of $M$. The projection is
realized by the independent class products,
restoring each inverse in its original order.

If too few complete intervals occur, take
successive shortest complete prefixes,
reserving their last layers. Each remaining
piece has fewer patterns. This gives at
most $(2\lceil y^9\rceil+2)^{3^k}$ pieces
by induction. Single half-integer layers
use at most one bond per path. On a single
integer layer recurse on the remaining axes,
reorienting if needed. To protect polynomially
many straight readings first set aside the
transverse layers containing them and the
endpoint layers of every axial intersection.
On an intervening gap a path using such an
axial reading traverses the entire gap on it.
Keep that portion as one further straight
reading. The other paths avoid its bonds.
There are only polynomially many cuts in
four dimensions. Errors telescope on disjoint
bond sets, holding earlier independent class
draws fixed. Orthogonality costs a fixed
tensor dimension per error, with no such
factor raised to the number of cuts.

## 3. Fixed observations and active rays

Use the fixed representatives of graph §3
and the rays of lines §3. For an active ray
of image $\Gamma$ at resolution $\rho$
use on each physical argument
\[
  1-\psi_\rho*{\bf1}_{\{\operatorname{dist}(\cdot,\Gamma)
                                            \le3\rho/2\}},
\]
a periodic mollifier of integral one and
radius $\rho/4$, $0<\rho<d/10$. Its zero
plateau contains the whole $\rho$ tube
and derivatives cost $C_l\rho^{-l}$,
independently of the number of turns.
Active means unpaired or matched with a
different path, excluding the identity
contraction at the same anchor. First
remove by walks §1 a fixed nonaxial
representative having a point more than
$\rho/8$ from the active rays. A fixed
subinterval away from the rays, intersections
and ends supplies order $a^{-1/4}$ transverse
lines, exceeding the polynomial protected
count. Collinear overlaps are split first.
All remaining representatives stay within
$\rho/4$ of the rays including their short
endpoint corrections, as in
[the tube argument §2](../../research/overlap_e10_measured_gauge_incidence_20261229/rays.md).

On each remaining nonaxial fundamental
variable project the Borel test in Haar
two-norm onto the span of one and products
of at most $k$ adjoint entries of that
variable, where $k$ bounds the number
of additional paths including their
lift multiplicities. This space is finite
and stable under two-sided translations
and inversion. A fixed orthonormal basis
gives a bounded supremum-norm map on
Borel sections. To justify it take a
private interior straight run of length
$\ge c a^{-3/4}$ as in graph §3.
Each extra monotone path intersects in
one interval per lift, since it cannot
return to the line after leaving. Split
at the boundedly many ends and keep a
subinterval of comparable length. On its
one shared Haar product, every extra
factor has a product of entries in the
indicated space. Thus projection preserves
the integral exactly, including all center
phases in the original test by orthogonality.
Use walks §1 before and after projection.
Expand just these finitely many basis
functions and apply §2. New short arguments
are on the active rays or on the remaining
nearby paths. The protected straight
products stay intact. All new arguments
therefore have the required physical gap
of release, with a smaller fixed margin.
The deterministic subdivision is independent
of physical placements and of local columns
outside the path list. Only the exclusion
choices in the errors need those sites.
