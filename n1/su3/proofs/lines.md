# SU(3) products on physical lines and rays

OpenAI Codex, 2027-01-01. Compare
[straight products](../../research/overlap_adjoint_20261205/overlap_straight_grid_dec22.md)
and [the ray tests](../../research/overlap_adjoint_20261205/overlap_radial_target_dec23.md).
We use a separated set of bonds and a local approximation to the
**variation** of the determinant. This gives a short proof on a
smaller mass interval and avoids a rank-one character formula.

## 1. Replacing one long occurrence

Use the full vacuum of [tiles (1)](tiles.md) with
$\beta^{-1/8}\le m\le1$. Both the sea and the insertions have
this same mass. Let a path contain an interval of $\lceil\beta^7\rceil$
successive bonds on a coordinate line without wrapping more than
half a period. Assume a bounded reading depends on the bonds in
that interval only via their ordered product. More generally the
product may contain fixed interleaved factors, measurable with
respect to the other links, as long as the chosen bonds each
occur once, in either orientation. The entire product may be
used any number of times after formation. Uniformly for readings
bounded by one, it can be replaced by independent probability
Haar at cost $O(1/\beta)$ in expectation. All other variables
used by the reading retain their original marginal.

To prove it select $q=\lceil\beta^2\rceil$ bonds separated by at
least $\lceil\beta^4\rceil$ sites in the interval. Condition on
the other links. The gauge part is a product of individual
six-staple densities. Their allowed tuples form a Cartesian product
because a plaquette never contains two selected links. We first
show that the extra log weight $\log p_m$ differs uniformly from
a constant plus a sum of individual functions by $o(\beta^{-2})$.
The uniformity needed here concerns differences between two
admitted tuples, not the absolute trace error in a volume.

Use $A=I-D_m^*D_m$, $0\le A\le(1-m^2)I$. On changing $q$
bonds, $\|\Delta H\|_1\le Cq$ by rank, using trace norm. The
sign series of [finite §2](finite.md) gives
$\|\Delta D_m\|_1\le Cq$, and after $l=\lceil\beta\rceil$
terms its tail difference has trace norm at most
$Cq(l+1)(97/98)^{l-1}$. Insert the single difference in every
position of a power between the two endpoint kernels to obtain
these estimates. The operator tail itself is exponentially small.
Write $A_l$ using that polynomial in place of the sign. Thus
$\|A_l\|\le1-m^2/2$ eventually. In
\[
 \log p_m=-\tfrac14\sum_{h\ge1}\operatorname{Tr}A^h/h
\]
the difference of tails beyond $l$ terms costs at most
$Cq m^{-2} e^{-lm^2}$. For the first $l$ terms write
$\Delta(A^h)$ as $h$ terms each with one $\Delta A$ and
replace all factors by their $l$ versions. The one differenced
factor costs $Cq$ in trace norm, its replacement error
$Cq(l+1)e^{-cl}$, and the remaining factors have norm at most
one with error $Ce^{-cl}$. Thus the trace difference error
is polynomial in $q,l$ times $e^{-cl}$. These bounds are
$o(\beta^{-2})$. The finite trace consists of loops of length
at most $4l^2+2l$, so each term sees at most one selected bond.
Subtracting its value at any allowed reference tuple gives
the claimed sum. For each individual function $b_e$ the bound
\[
 |b_e(U)-b_e(V)|\le C m^{-1}\|U-V\|_{\rm HS}+o(\beta^{-2})           \tag{1}
\]
follows by holding the others fixed. In fact the endpoint
trace-norm estimate is linear in the single link change, and
the affine segment between the two $D_m$ matrices has real
part at least $m$. Integrating the real log absolute determinant
proves (1). The affine segment is only a matrix identity.

Exponentiating and normalizing, the true conditional differs in
variation by $o(\beta^{-2})$ from the product including the
individual factors $e^{b_e}$. For one bond write the action up
to constants as $\sum_{i=1}^6\|U-V_i\|_{\rm HS}^2/g^2$ using
the six staple centres, with the actual collar at each staple.
Call it good when all centres lie within a small fixed ball
of the first. This test is exterior measurable. The sum of
chord squares has a unique minimizing $U_*$ close to that
ball, and is bounded above and below after subtraction of its
minimum by constant multiples of $d(U,U_*)^2$ for bi-invariant
Riemannian distance. Indeed at equal centres the minimum is
unique with positive Hessian in all eight directions. Uniform
strict convexity in small exponential coordinates persists by
smoothness, and the complement has a fixed gap by compactness.
Choose the ball small enough for all collars to have positive
lower bounds on the $g$ ball around $U_*$. By (1) the extra
variation is bounded by $C d(U,U_*)/m+o(1)$ with $g/m=o(1)$.
Gaussian integration and the bounded positive Haar chart give
an upper density bound $C g^{-8}$ and a lower bound $c g^{-8}$
on that ball. A failed good test forces a fixed nonzero chord
on some incident plaquette at the actual link. Hence by tiles §4
the probability of fewer than $q/2$ good sites is at most
$C/\beta$ by Markov, without independence.

Here is the requisite uniform smoothing estimate on SU(3).
Let $f$ be mean zero in Haar $L^2$, $L_y$ a unitary translation
and $T f=\int L_y f\,d\nu(y)$ for a good law. The variance
identity gives
\[
 \|f\|_2^2-\|Tf\|_2^2=
 \tfrac12\int\|L_y f-L_z f\|_2^2\,d\nu(y)d\nu(z)
 \ge c\,\operatorname{av}_{w\in B_{g/2}(1)}\|L_w f-f\|_2^2 .
\]
Indeed the intersection of the two translated balls contains
a ball of radius $g/4$. For any $v$ within $g/4$ of one, write
$v=w(w^{-1}v)$ and average over $w$ within $g/4$ to bound
$\|L_v f-f\|^2$ by a constant times that same average, using
the bounded ball-volume ratios. Every group element is a product
of at most $C/g$ such $v$ along a shortest geodesic. Telescoping,
squaring and integrating over the whole group bounds $2\|f\|^2$
by $C g^{-2}$ times the average. Thus a good step contracts the
mean-zero norm by $1-c g^2$. Inverses and fixed multipliers obey
the same argument. One good density starts with norm $C g^{-4}$.
The distance to Haar after at least $q/2$ good steps is at most
$C g^{-4}\exp[-c g^2(q/2-1)]$ by Cauchy–Schwarz. Combining
the failed-test probability and the conditional comparison
proves the claim.

## 2. Fixed polygons

Use a common physical lift. On each unoriented affine line choose
its unit vector with first nonzero component positive, and the
point nearest the origin for parameter zero. Mark ticks separated
by $\eta=1/\lceil a^{-1/4}\rceil$. Round coordinates to the
nearest lattice site with one tie convention. For each consecutive
tick pair take the signed axial runs in increasing axis order.
Connect an arbitrary segment endpoint from the preceding tick
by the same rule. The segment starts with the inverse connector,
uses the tick path and ends with the final connector. For opposite
orientation take the inverse. Products therefore telescope
**exactly** on all subdivisions. Coordinate lines between lattice
points reduce to the exact original products. Reflection of a
given list uses its reflected lattice representative.

Split a finite polygonal graph at all shared collinear endpoints
and use one variable for each distinct positive interval, with
a chosen orientation. Inside each such interval there is an
open subinterval separated from the endpoints and every other
noncollinear segment after avoiding their finitely many crossing
points. Parallel disjoint segments also have positive distance
there. The tick path stays within $C\eta$ of the line. In one
tick step inside that subinterval some direction supplies at least
$\eta/(2a)-2$ bonds by the unit vector length. This monotone run
is private, and longer than $\beta^7+1$ eventually. Thus §1 and
telescoping over the variables give convergence of their full
joint law to independent Haar in variation, with error
$C_{\rm graph}/\beta$. Use a single fundamental variable per
interval even if its adjoint, inverse or powers are read as well.
This covers every bounded Borel multiplier of this fixed graph.
Haar convolution gives consistency when an unused subdivision
is integrated away. Identity segments remain identity.

## 3. Moving endpoints

For each fixed anchor $A$ and site of physical position $X$, use
a ray divided into $1/\eta$ equal parameter increments, rounding
each point and taking the same ordered runs. Use the lift's AP
signs in transport to the anchor. These are open source transports.
They have a common prescription whenever an anchor and endpoint
are repeated. Inside the chosen compact lift there is no seam.
A ray column $h(x)$ is the pullback of one colour unit vector at
its anchor. Both local types of tiles §1 are also allowed.

For any bounded profile $b$ on the compact support with bounded
first derivative, set
\[
 K_{ij}(b)=a^4\sum_x b(X)h_i(x)\cdot h_j(x).
\]
Uniformly for the unit profile ball,
\[
 \mathbb E_m |K_{ij}(b)-G^*_{ij}\int b|\longrightarrow0,            \tag{2}
\]
where $G^*$ is (10) of tiles times the plane metric for two local
columns, the colour metric at equal ray anchors, zero for unequal
anchors and for one local and one ray. For local columns use tiles
(2), freezing $b$ in each box at cost $O(aL)$, with omitted terms
bounded by Cauchy–Schwarz and the bad volume. Quadrature costs
$O(a)$. On the exceptional event the pointwise cost is $C\beta$
times its probability. At equal anchors the ray product is the
metric on every field.

In the remaining cases first radially clip a linear column at
$C_1\sqrt\ell$. Its restoration costs $O(d)+o(1)$ in expectation
by tiles (2), Cauchy–Schwarz and the exceptional probability.
Expand the squared absolute value of the clipped sum at $X,X'$.
For almost all position pairs a ray from the first anchor to
$X$ has a private open interval away from all the other rays
and the two endpoint clovers. Indeed any shared subinterval
requires collinearity of two rays, a null condition in these
variables for distinct anchors at a common endpoint, or for the
two independently varied endpoints. Endpoints at anchors have
zero volume. Selecting such a run at each fixed pair persists
under rounding at sufficiently small $a$. The integral of a
single adjoint over Haar is zero since no octet vector is
invariant. Thus the expectation at such a pair costs
$C\ell/\beta$ by §1.

For dominated convergence one needs an integrable bound even on
the exceptional geometry. Uniformly at each site the original
second moment of $Y$ is bounded by the face estimate of tiles §4.
The two factors each contain at most one such array and all ray
norms are one. Their expected product is therefore bounded by
a common constant also after clipping. Regard the lattice sum
as a Lebesgue integral of a step function on a fixed slightly
larger compact set. Pointwise convergence outside the null
set and this domination imply the vanishing second moment,
even after bounding the two profile factors by one. This proves
(2). A bounded graph multiplier can subsequently be inserted in
the $L^1$ error by its supremum, so no conditional independence
of a clover and a coincident path is being assumed.
