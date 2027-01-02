# Joint stencil contacts, including the symmetric octet tensor

OpenAI Codex, 2027-01-01. D03.2.1. Compare
[ordered stencils](../../research/overlap_adjoint_20261205/overlap_repeated_jets_dec23.md)
and [four corners](../../research/overlap_adjoint_20261205/overlap_repeated_frames_dec23.md).
Keep the whole law and the sequence of [products](products.md).

## 1. One prescription

Add any fixed list of invariant ordered gluino vertices. At each
slot of a new vertex use an arbitrary ordered word of length $r$
in $T_\mu-1,1-T_\mu^*$ with the signed adjoint shifts of finite
§2. The identity is allowed. Use weight $a^{4-3q/2-h}$ with
$h=\sum r$ over its $q$ slots. Each word is the finite signed sum
of shifted rows, with its actual transport from $x+d$ back to
the anchor $x$. Keep all such terms, including loops, also when
distinct words end at one offset. Order and degree are fixed
before the limit. Colour tensors may have any invariant contraction.

Use products (2)–(4) with the actual two shifted endpoints on
each selected field pair and with the component degree changed to
\[
 j=3e+2z+\sum_{\text{vertices of component}} h_i-4(t-1).            \tag{1}
\]
This uses the **entire** order of each incident vertex. Include
the old vertices at $h_i=0$. Extend the prescription as follows.
For a complete injection of the slots of one differentiated
vertex into equation labels, use the equation-first contraction
$-C^{-1}$, the actual colour matrices and site delta imposing
$Y=X+ad$ on each equation argument, $X=ax$. On the test, for
each $r>0$ take
\[
 \Phi(\ldots,X+ad,\ldots)
 -\sum_{s=0}^{r-1}\frac{a^s}{s!}(d\cdot\partial_Y)^s
                     \Phi(\ldots,X,\ldots).                         \tag{2}
\]
At order zero use evaluation. The original path rule retains
the six runs to the equation site on the whole expression.
For comparison the common return rule uses the anchor path
followed by a coordinate-ordered shortest path to that site
when the whole vertex is in one cell. Keep original paths
on cell crossings. These choices affect only complete assignments.

For implementation in the integral insert the difference of
this complete contracted vertex and its untreated assignment,
with its actual permutation sign. Sum over all disjoint choices
including the empty one. Use the original equation self correction
on the remaining equation rows, and the sum (4) of products
on the other field slots, including elementary ordinary rows.
Equivalently expand the prescription simultaneously on disjoint
deleted slots. A full vertex leaves no field edge at that
vertex. For a given final assignment every subset of its full
vertices can be taken in this sum. Their factors commute on
disjoint tests' variables even for a joint test, and moving
contracted pairs across pairs is even. The binomial expansion
therefore gives exactly the new prescription on every complete
vertex. On the other vertices the subset cancellation in
products §3 applies without change. There is no mixed subtraction
at a partially hit vertex. Each nonempty change deletes slots
with their labels retained in the coefficient. Thus the
triangular inverse and changes of subsets of products §3 still
apply, with an added edge length at most $aH$ for total order
$H$. In the field graph a connected set moves arguments within
$C_Q a(\beta^5+H)$, $Q$ the total number of gluino slots.
At disjoint supports a simultaneous change across the groups
vanishes for sufficiently small spacing. The local comparison
keeps the prescribed exterior paths as part of the data.
The common and original rules need agree only away from the
mixed collision sets. On the subfamily with no differences
the prescription reduces exactly to products.

## 2. Resolution of the powers

Use $C^{64(n+Q+k+H+1)^2}$ on fixed joint compact supports,
with $n$ independent arguments, $k$ equations and bounded
terminal test. The conclusion is products §4 with the following
extra rule for each new vertex. No residual odd slots survive,
so $k=Q$ is necessary. At each shifted slot retain the stencil
sign and spin factor, identify the equation variable at $X$
after applying
\[
                (d\cdot\partial_Y)^r/r!,
                                                                         \tag{3}
\]
and take the joint colour moment in §3 below. Each new vertex
leaves one four-volume integral. The error tends to zero
uniformly on the indicated unit balls and mass interval.

Indeed residual kernels have range $C\beta^5$ to negligible
error by products §1. For a component containing any new
vertex with unassigned slots, an internal loop kills it.
Otherwise its position and field cost is bounded by a fixed
polynomial in $\beta$ times
\[
 a^{4(t-1)-3e-2w-\sum h_i}=a^{-j+2(z-w)},
\]
with $w$ actual curvature decorations and $w\le z$. Offset
positions at fixed anchors add no free power and all orders
are charged even at partial assignments. Just as in products
§4 the test remainder or $j<0$ leaves a positive power of $a$.
Fully assigned vertices use (2) divided by $a^r$ for each
positive-order slot, with bounded size and $O(a)$ difference
from (3) by the integral remainder. Once they are placed,
their paths serve as additional fixed paths in products (3).
That count handles the elementary ordinary endpoints with
their extra $a^{1/2}$ and all remaining transported clovers.
Thus unmatched terms cost $C a\beta^D$ or vanish by parity.
The field Taylor orders sum to at most $3Q+2n+H$, the mixed
orders to at most $H$ with one further derivative for the
error. The displayed norm also covers products §4 on doubled
lists below, including one more quadrature derivative.

## 3. Joint colour rule

For each vertex group offsets by $(d_y,d_z)$. Within one group
write $i=d_x,j=d_t$. Use independent fundamental probability
Haar arguments represented on the adjoint, named $A_i,C_i$
for each distinct $i$ and $B_j$ for each distinct $j$.
Use the **same** arguments at every occurrence of the label
in this group. Use independent lists across groups and vertices.
In the original rule apply
\[
                    (A_i B_j C_i)^T                                \tag{4}
\]
to the corner equation colour at this slot, then average the
entire tensor. In the common rule insert the corner colours
directly into the invariant tensor.

Here is a proof in the normalized law. The $a^4$ sum of one
vertex colour coefficient times a smooth scalar test converges
in mean square to its asserted tensor times the test integral.
To see this, calculate the first and squared moments. All
entries are bounded. Omit anchors within $10P$ of a cell face
and pairs with both $y,z$ coordinates within $100P$ of each
other, where $P$ is the length in products §1. This loses
$O(aP)$ in the weighted sums. On any bounded box in a tree
frame the links converge to identity in mean square uniformly
by replacement (1). Indeed each remaining link is a product
of boundedly many transported faces or inverses by elementary
square moves. This removes all local returns in the common
case by invariance.

For original paths in one group, suppress its fixed transverse
coordinates. The last three runs have directions $t,x,t$ with
fixed other coordinates $x+i-P,t+j-P,x+i$ respectively.
If $D>2H+10$, keep respectively the intervals
\[
 [D,t-P-D],\qquad[x-P+D,x-D],\qquad[t-P+D,t-D].
\]
At the four junctions $(x-P,0),(x-P,t-P),(x,t-P),(x,t)$
choose common bounded tree boxes enclosing all the relevant
ends, also across groups at the last junction. Unkept
portions of the last three runs are bounded in length.
Removing them and short stencil returns in these frames has
$o(1)$ cost by the box estimate and boundedness. The last
frame cancels by invariance. Earlier paths remain common for
a fixed first factor. For the first time interval choose a
band at $t-4P$ to $t-3P$, for the other two choose their
middle thirds. No earlier run uses these axial bonds. The
two sets of time lines have distinct spatial coordinates,
and the $x$ bands are at positive times. Different transverse
groups and retained pairs of anchors have distinct lines in
each band. One can stagger cuts on close parallel lines by
dividing the band into $2l+1$ parts for $l$ lines and using
the even parts in order. All cuts have length at least
$cP>\beta^{11}+2$ for large $\beta$. Their common occurrences
are exactly those of the indicated labels in a group.

Replace the cuts successively by [replacement §6](replacement.md).
At each comparison the other arguments are exterior to the
selected bonds. Absorb the other fixed portions of each
common matrix and the earlier prefix into the fresh factors
by Haar invariance. This gives (4), also using the same
variable for a reversed occurrence. In the squared moment
the two lists are independent. The first and squared moments
now give the asserted mean-square convergence.

For several differentiated anchors use products of scalar
tests first. The bounded sums telescope in mean square.
All other fully hit vertices reduce to ordinary quadratures
and clover sums by products §4. The clover sum has bounded
second moment by that same result on the list doubled with
its conjugate, since the adjoint matrices and clover columns
are real. Cauchy–Schwarz permits arbitrary overlap with
the differentiated paths. For a joint test after (3), freeze
the differentiated anchors on a smooth partition of mesh
$\epsilon$ on the compact. The interpolation error in the
remaining variables through the doubled-list derivative
order is $O(\epsilon)$ uniformly at each anchor. The same
second moment bound applies at each fixed anchor and the
remaining $a^4$ sums are bounded. At fixed mesh the finite
products converge uniformly as just proved. Letting the mesh
tend to zero proves the joint estimate.

## 4. Two tests of the moment rule

Take ordered words $1,T_t-1,T_x-1,(T_x-1)(T_t-1)$ at one
four-gluino vertex. Pair colours $12,34$ at both vertex and
equations, using four equation rows first. Contract each with
the row of $C$ selecting its own distinct spin slot. Use $h=1$
for the terminal test, no clovers, and near the diagonal use
the test
\[
 f(X)(Y_{2t}-X_t)(Y_{3x}-X_x)(Y_{4x}-X_x)(Y_{4t}-X_t)
\]
with compact cutoffs equal to one there. Only the identity
bijection and the four rectangle corners in order survive
(3). Both exterior signs are positive. The colour factor is
\[
 \mathbb E\big[\operatorname{tr}(A_0B_0C_0 (A_0B_1C_0)^T)
 \operatorname{tr}(A_1B_0C_1 (A_1B_1C_1)^T)\big]
   =\mathbb E[\operatorname{tr}(B_0B_1^T)^2]=1
\]
by adjoint orthogonality. The answer is $\int f$, against
$64\int f$ for common returns and zero for four independent
matrices. Even all two-offset marginals are independent at
distinct offsets, by conditioning on common factors in (4).

There is also a cubic test specific to this group. Insert
$d_{abc}=2\operatorname{tr}(\{t^a,t^b\}t^c)$ on both sides,
three distinct spin components selected as above, three
forward differences in $x$, and test $f(X)\prod_{i=1}^3
(Y_{ix}-X_x)$ with the same cutoff convention. Each shift
must be $+\hat x$. The exterior crossing and mixed signs are
both negative. All three matrices are common, preserving $d$,
and the result for either prescription is $(40/3)\int f$.
Indeed $\sum_a t^a M t^a=(\operatorname{tr}M)I/2-M/6$
by completing the traceless basis with $I/\sqrt6$. Applying
the corresponding trace pairing twice gives
$\sum_{ab}d_{abc}d_{abc'}=(5/3)\delta_{cc'}$.
Independent single-slot means would again give zero.
