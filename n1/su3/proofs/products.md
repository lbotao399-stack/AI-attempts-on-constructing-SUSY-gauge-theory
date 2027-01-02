# Local octet polynomials, curvature endpoints and multiple currents

OpenAI Codex, 2027-01-01. D03.1, E13.1. Compare
[the six runs](../../research/overlap_adjoint_20261205/overlap_edge_target_dec23.md),
[placement count](../../research/overlap_adjoint_20261205/overlap_edge_placements_dec23.md),
[slot prescription](../../research/overlap_adjoint_20261205/overlap_local_products_dec23.md)
and [current products](../../research/overlap_adjoint_20261205/overlap_current_products_extension_dec23.md).
Use [tiles (1)](tiles.md) at $i=2j$, $\beta^{-1/8}\le m\le1$,
including $m=\beta^{-1/8}$. Thus $m$ tends to zero on the lower
sequence but $2m/a\to\infty$. All insertions use that original
mass, probability and denominator.

## 1. Fields and exact contractions

Choose grid width $ab=1/32$ with $b=3^j$. Observe any bounded
Borel function $h(W)$ of a fixed finite list of positive grid
edges. Use the actual straight fundamental products, composing
or reversing them for any shared intervals. On a common compact
lift away from all spin seams use the cell with its lower corner,
integer site coordinates $(x,y,z,t)$ relative to that corner and
$P=\lceil\beta^{14}\rceil$. For the probes, run from corner to
site in directions $2,3,1,4,1,4$ by lengths
\[
 y,\quad z,\quad (x-P)_+,\quad (t-P)_+,\quad \min(x,P),\quad\min(t,P).
\]
Write $R_v$ for the adjoint transport to the corner with spin
transition included on odd rows. These are inserted fields.
The block integration still uses the descending paths of block §2.
Use elementary fields
\[
 a^{3/2}R_v(D_m\lambda)_v,\qquad
 a^{5/2}R_v\lambda_v,\qquad a^2 R_v Y_p(v),\qquad
 Y_p=F_p/g
\]
in any numbers, all six positive planes, both spin chiralities.
Use the exact equation correction of spectral §2 for these rows.
For a local insert at a single site use
\[
 a^{4-3q/2-2s}\, T(\lambda_v,\ldots,\lambda_v;Y_p(v)^{[s]}),
 \qquad 1\le q\le32,\quad s=0,1 .                                  \tag{1}
\]
The tensor is any invariant contraction, in the given order, with
arbitrary free spin indices. For $s=0$ there is no curvature.
In particular include the $d$ and $f$ tensors and all their
higher contractions whenever their exterior projections survive.
For the current $q=s=1$, $T$ gives
$\sum_p\gamma^p\gamma_\mu Y_p^a\lambda^a$, $\gamma^p=\gamma_i\gamma_j$
for $p=ij$, summed over colours, so the factor in (1) gives
$a^{1/2}S_\mu/g$ of [ward](ward.md). Independent positions are
summed against a smooth compact joint test $\Phi$.

Before the additional subtractions every equation must pair with
an unused gluino slot at the same site, with spin factor
$-C^{-1}$ in field order, by spectral (2). With polynomial
coefficients independent of $\lambda$ this holds for every
remaining exterior monomial by extracting tags. Include all
bijections onto the selected partners with the exterior sign.
The remaining field contractions have kernel $-D_m^{-1}C^{-1}$
under the actual positive vacuum. No derivative is taken of
a normalized conditional integral. Use the local skew polynomial
\[
 U=-Q^*\sum_{l<\lceil\beta^3\rceil}(1-QQ^*)^l C^{-1},\qquad
 K=(U-U^T)/2,                                                       \tag{2}
\]
where $Q$ here denotes $D_m$ with $\lceil\beta^2\rceil$ terms
of finite §2. Its range and link dependence lie within
$C\beta^5$ of the starting point. It is covariant on both
endpoints. The sign tail costs $Ce^{-c\beta^2}$ and the inverse
series tail costs $m^{-2}\exp(-m^2\lceil\beta^3\rceil)$.
Telescoping powers costs at most $C\beta^6$ times the sign
tail, since all factors have norm at most $1+Ce^{-c\beta^2}$.
Antisymmetrization preserves the resulting error bound.
For each fixed degree all site sums, physical powers and polynomial
bounds on the remaining kernels and fields together cost at most
$e^{C_{\rm degree}\beta}$. Thus the replacement error after
contractions is negligible to every power of $a$. Only the
subtraction kernels in §3 are defined by (2).

## 2. Endpoint estimate and shared products

Count a site carrying a single adjoint transport on the prescribed
path with weight $a^2$. At fixed order there can be finitely many
extra local kernels on balls of radius $C\beta^6$, scalar factors
and additional fixed paths of total length $O(b)$, all with
polynomial bounds in $\beta$. Subdivide observed products only
when a segment is tested separately. Use [replacement §6](replacement.md)
whenever a run has a private interval of length $\beta^{11}+2$
missing all other paths and local kernels. One adjoint occurrence
there has zero Haar integral. The error even after all sums is
negligible. Fixed-radius here and below means fixed order, with
the indicated polynomial lattice distances.

Take $A=\lceil\beta^{12}\rceil$. A surviving endpoint must be
within fine maximum distance $2A$ of another endpoint's path,
a grid line, or an additional fixed path. Otherwise its final
$A$ bonds exist since the start lies on the grid, and one of
at most six runs has length at least $A/6$. Deleting a fixed
number of local balls still leaves a private interval. Associate
an arrow from the endpoint to a witness, using fixed paths as
sinks. With $l$ endpoints let there be $c$ directed cycles
using $v$ vertices. Each cycle has at least two vertices.
The coordinates of a vertex are bounded above by the corresponding
target endpoint coordinates plus $2A$, by monotonicity. Thus
within a cycle all endpoints are within $2lA$ of its first.
Choose that first site with $O(b^4)$ possibilities, the others
at polynomial cost. Work back toward incoming vertices, each
having at most $C b(1+A)^4$ possibilities by its target path
length or the total fixed grid length on the compact. Including
the $a^2$ weights the cost is
\[
 C\beta^D b^{4c+l-v-2l}=
 C\beta^D b^{-(l-v)-2(v-2c)} .                                      \tag{3}
\]
Here and below $D$ can depend on the fixed order. The finitely
many directed graphs give an upper cover. A single choice of
witness suffices for an equality. Thus all cases except unions
of pairs vanish after summation.

For the leading case use just the grid and local kernels.
Exclude pair anchors within $10(l+1)P$ of a cell face, and
anchors whose $y,z$ coordinates together are within that distance
of another pair's or of a grid pair. These exclusions cost at
least one free lattice power in (3). Each pair is now within a
single cell and both its final runs have length $P$. Different
$y,z$ in a pair make the final runs on disjoint lines, with
a private run. If they agree but $x$ differs, the last time
run at the larger $x$ is beyond every $x$ of the other path.
With $x$ equal and $t$ different the last $x$ runs are at
distinct positive times, separate from the earlier $x$ runs
at time zero. No other pair or grid edge uses the same axial
bonds. Each private run kills that placement. Consequently
only exact coincidences remain. The pairing is unique on
these positions. For coincident endpoints use a common
interior interval of their final time run avoiding all local
balls. Haar integration gives
\[
 \int R(V)_{ai}R(V)_{bj}\,dV=\delta_{ab}\delta_{ij}/8
\]
by real orthogonality and the irreducibility of the complexified
adjoint. The common prefix and suffix cancel exactly. Restore
all positions of the free pair anchors after projection, since
the exclusions still cost a lattice power. Fixed terminal edge
products can now be replaced by independent Haar using their
own long interior segments avoiding the finitely many balls.
Repeated uses share one variable. These arguments first average
the original law, without conditioning on a tile event.

For pairs of curvature columns the remaining scalar is
$Y_p\cdot Y_q/8$. The joint quadrature of any fixed list of
these scalars with a smooth test converges to that with constants
$\kappa\delta_{pq}$ from tiles (9). On the event of tiles (2)
the total absolute $a^4$ sum per pair is bounded by the energy.
For each variable the error against a bounded Lipschitz test
is $O(d+aL)$ by freezing in each box as in lines §3. Telescope
over the variables with the other absolute sums bounded.
On the exceptional event the price is a fixed power of $\beta$
times the failure probability. In particular the result does
not assume factorization of nearby curvatures. The same argument
handles any fixed number of free $a^4$ sums without a curvature.

## 3. A local prescription for every slot number

Number every unequated odd slot in (1) and every elementary
ordinary gluino, retaining their order before doing any contractions.
The list here excludes equation generators themselves. For any
partial matching $H$ of these slots insert the skew polynomial
(2) on its edges with the exterior sign of bringing the selected
pairs to the front in their given orientation. Leave all other
fields in the **original** integral. Include the empty matching.
On the joint test use the following linear operator for this term,
\[
 C_H=\sum_{F\subseteq H}(-1)^{|H|-|F|}R_F .                         \tag{4}
\]
The graph of $F$ has the actual independent positions as vertices.
A loop within one local vertex sets $R_F=0$. Otherwise take
the product over nontrivial connected components on disjoint
variables. A pair of elementary ordinary rows uses identity.
For a component with $t$ positions, $e$ edges and $z$ local
vertices of (1), set
\[
 j=3e+2z-4(t-1).
\]
Use identity if $j<0$. Otherwise subtract from the identity the
Taylor polynomial through total degree $j$ in all displacements
from their common arithmetic centroid. More precisely replace
$X_i$ by $\bar X+u(X_i-\bar X)$ within that component and sum
$\partial_u^l|_{u=0}/l!$ of the test through $j$ before setting
$u=1$ in the original term. These operations act on the **test**.
Every gauge factor, transport and coefficient stays at its original
argument. In particular no variation of a cutoff action has been
built into the prescription.

If $G$ is the final matching of all slots remaining after exact
equation hits, each subset $H\subseteq G$ can be taken in (4),
with identical full pairing sign. The selected polynomial edges
and the ultimately contracted edges have identical kernels up
to the negligible error of §1. Moving pairs past each other is
even. Thus the resulting multiplier is exactly
$\sum_{H\subseteq G}C_H=R_G$ after that approximation. Equation
hits are taken only on slots left available, and test derivatives
are taken before identifying their arguments. In particular
all loops disappear, including any number of internal Wick
pairs at one vertex.

Here is the consistency at intersections. Retain the actual
matching as a label and delete its used slots. On this finite
space the operation summing partial matchings is triangular with
diagonal identity. Its inverse is the finite geometric series
in the negative strictly slot-decreasing part. For a specified
subfamily of edges apply the same construction with that set
alone. To pass to a larger family use its map composed with
the inverse of the earlier map, keeping the earlier slot labels
and kernels as coefficients. Equivalently on an input already
contracted on a matching, the triangular map appends only
unused edges from the specified family, with (4) on the newly
selected subset acting on the present test. Products of such
maps compose with the written order of test operations. This
defines the change between any two prescriptions on the same
space, and successive changes telescope for every nested or
intersecting family. For disjoint vertex sets the maps factor
since $R_F$ and (4) do. An added edge joins positions at
distance $\le C a\beta^5$ by (2), with the analogous bound
times the fixed slot count for an entire connected component.
All altered test arguments, including those in the inverse,
stay within this distance times a fixed order constant of
their original position. A component with slots incident to
two groups cannot contribute on tests separated between groups
for sufficiently small $a$. Changes restricted to one group
therefore agree with the separate-group rule there. This is
a prescription for joint tests on intersections, with no
iteration of a distributional pullback. With only elementary
ordinary slots the multiplier is identity exactly and there
is no extra prescription. A single internal pair gives the
usual individual Wick subtraction by (4).

## 4. Power count and limiting functional

At fixed order write $Q_0$ for the total number of gluino slots
including ordinary fields, $k$ the number of equations, and $n_0$
the number of independent arguments. A sufficient joint test norm
is $C^M$, $M=12(n_0+Q_0+k+1)^2$, on the compact lift enlarged
by a fixed margin. The limit is zero unless $k=Q_0$. For equality,
place the equations first and sum all bijections onto the slots.
Use the sign $(-1)^{k(k-1)/2}\operatorname{sgn}\pi$ and
$-C^{-1}$ per mixed pair. Identify each partner's position with
its equation position. Two elementary transports cancel. At a
fully hit local vertex the $q$ identical equation transports
rotate every colour slot to the same corner, removing those
rotations by invariance and leaving a transported $Y_p$ if
$s=1$. Insert the actual tensor with these indices. Pair all
remaining curvature endpoints, including the original explicit
ones, by $\kappa\delta_{pq}\delta_{ab}$ with joint argument
identification. Odd numbers of endpoints give zero. Integrate
one Lebesgue four-volume for each final independent argument,
and the original $h$ against product probability Haar. For other
orders of the odd rows include their permutation signs.

To prove the estimate consider any component of the final gluino
matching with $z\ge1$, no internal loop and $t\ge2$. If $w$ of
the vertices carry curvature, $0\le w\le z$. Choose one site
at cost $C a^{-4}$ and all offsets at polynomial cost in $\beta$
by (2). Every equation hit supplies exactly the missing factor
$a^{3/2}$ at that slot. An elementary ordinary site also has
weight $a^{4-3/2}$. Thus the total position and field power is
\[
 C\beta^D a^{4(t-1)-3e-2w}
          = C\beta^D a^{-j+2(z-w)} .                               \tag{5}
\]
This counts partly hit vertices and all their remaining transports.
The latter are bounded and can afterwards be treated as the
additional fixed paths in (3). For $j\ge0$ the integral Taylor
remainder costs $(Ca\beta^5)^{j+1}$ times the test norm, giving
at least one net power of $a$. For $j<0$ (5) already gives it.
The total orders of derivatives for products on disjoint
components and one further quadrature derivative fit in $M$.
Positions with $a^4$ after full hits but no remaining colour
path cost bounded free sums. Full hits carrying one curvature
supply $a^2$ each. Count remaining elementary ordinary pairs
along with those curvature endpoints by (3), with an extra
$a^{1/2}$ for each ordinary slot. Include every local kernel
before the placement estimate. Thus every remaining term with
an unmatched slot before final Gaussian contraction costs
$C\beta^D a$ or vanishes by parity. The all-hit terms use §2
and its joint quadrature, giving error
$o(1)\|h\|_\infty\|\Phi\|_{C^M}$ uniformly. In particular
two equations hit the invariant bilinear $\lambda^T C\lambda/2$
with a nonzero mixed spin contraction proportional to $C^{-1}$
and equal corner colours. A common bump on the three arguments
gives a nonzero diagonal.

## 5. Why there are additional diagonals

Use the individually Wick-subtracted field
\[
 O(f)=\tfrac12\sum_x a f(ax)\lambda_x^TC\Gamma\lambda_x
\]
with its one-vertex correction (2)–(4) understood, real smooth
$f\ge0$ of compact support. Write $B=D_m^{-1}$. Before adding
any cross correction the two exterior cross pairings give
\[
 -\tfrac12\operatorname{tr}(\Gamma B_{xy}\Gamma B_{yx})
 =-\tfrac12\|B_{yx}\|_{\rm HS}^2 .
\]
Indeed the sign for slots $13,24$ is minus, the sign for
$14,23$ is plus and the skew vertex interchanges those two
slots with a minus. Cyclically move the charge matrices in
the trace and use $\Gamma$-hermiticity. Products of residual
one-vertex errors have the negligible bound of §1. Now
\[
 \operatorname{Re} D_m-D_m^*D_m=m(1-m)(1-D^*D)\ge0,\qquad
 \operatorname{Re} B\ge I,                                         \tag{6}
\]
where $\operatorname{Re}$ on matrices means Hermitian part.
The second inequality is the first conjugated by $B$.
At each $x$, the 32 diagonal entries of $B_{xx}$ have real
part at least one. Keep only $x=y$, with all other terms of
the same sign. Positivity of the actual vacuum gives
\[
 -a^2\operatorname{Re}\langle O(f)O(f)\rangle_{\rm individual}
 \ \ge\ 16\int f^2-o(1).
\]
Thus defining the bilinear alone fails. With (4) on the full
product the limit is zero by §4.

For the unmodified current write
$M_{\mu a}(x)=\sum_p\gamma^p\gamma_\mu Y_p^a(x)$,
$J_{\mu}(x)=a^{1/2}(M\lambda)_{\mu}(x)$, with $M$ site diagonal.
Since the curvature coefficients are real,
$C^{-1}M_{\nu a}^TC=-M_{\nu a}^*$, with star denoting the
Hermitian adjoint. Right multiplication by $C$ on the second
spin index of the ordered raw pair gives exactly
$a\langle M B M^*\rangle$. For a smooth complex vector-spinor
test $f$, evaluated at $ax$ in the lattice sums, (6) gives
\[
 a^3\operatorname{Re}\sum_{xy}
 f_\mu(ax)^*\langle J_\mu(x)J_\nu(y)^T\rangle C f_\nu(ay)
 \ \ge\ a^4\sum_x\langle|M^*(x)f(ax)|^2\rangle
 =64\kappa\int f^*P f+o(1),                                         \tag{7}
\]
where $P_{\mu\nu}=I\delta_{\mu\nu}-\gamma_\mu\gamma_\nu/4$.
In fact §2 gives the tested second moment
$8\kappa\delta_{pq}$ for the colour dot product. The Clifford
sum $\sum_p\gamma^p\gamma_\mu\gamma_\nu(\gamma^p)^*$ equals
$6I$ on the diagonal and $-2\gamma_\mu\gamma_\nu$ otherwise
by counting planes meeting $\{\mu,\nu\}$ in one index.
This is $8P$. The gamma trace divided by two is a coisometry
with kernel the image of $P$. In particular (7) gives a
nonzero singular contribution for every nonzero test in that
kernel, without replacing the numerator by an absolute bound.
The complete extended current pair without spectators tends
to zero, including its unmatched contraction, by (5).

## 6. A signed pair with spectators

Order two equations with corner indices $(a,\alpha),(b,\eta)$,
then currents $(\mu,r),(\nu,l)$, then elementary curvature
rows $(a,p),(b,q)$, with $a\ne b$. Use $h=1$. Choose the test
as a product of one common nonnegative bump for the first
equation, first current and first curvature, and another such
bump with disjoint support for the other three arguments.
The swapped equation association has zero integral. The
crossed curvature association vanishes by colour. The limiting
coefficient is
\[
 -\kappa^2
 [C^{-1}(\gamma^p\gamma_\mu)^T]_{\alpha r}
 [C^{-1}(\gamma^q\gamma_\nu)^T]_{\eta l}
 \int f^3\int g_0^3 ,
\]
where $f,g_0$ denote the two bumps. The minus sign is the
crossing of $13,24$. Both spin matrices are invertible, so
entries giving a nonzero value exist. This checks the joint
extension already for two currents, with no normalization
change on the external rows. The contacts in §§4–6 are on
the bare-mass domain of §1. Identification of the stress
tensor on the tuned trajectory is a further requirement.
