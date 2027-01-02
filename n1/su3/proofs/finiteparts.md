# Spatial collision estimates with a fixed number of energy powers

OpenAI Codex, 2027-01-01. Use [compression](compression.md)
and [locality](locality.md). Compare
[the slab argument §§2–5](../../research/overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md).
Here we use interpolation at *distinct* Euclidean times
to estimate spatial products. The comparison works for
any fixed number of sites, including three.

## 1. Smooth profiles and costs

Write $\mathcal Q_w$ for the centered quotient,
$M=m_l$ and $\widehat V=I_l^{-1}V$ as in inversion.
For any $\eta>0$,
\[
 |\widehat V|\le C_\eta M^{w-4+\eta}|V|,\qquad
 |(I_l v)_u|\le C_\eta M^{4-u+\eta}|v| .                          \tag{1}
\]
Here $u$ counts the weight and all test derivatives.
Use nested quotient bases adapted to the filtration
for the second bound. Indeed jetmaps (5) and wick (5)
give the first, projecting in interior coordinates
along planes converging by nulls. For the other
direction use jetmaps (4) on rows of weight $\ge u$.
Only columns of weight $\ge u$ can contribute. Each
costs $L^{-u}$ times a pre-ratio bound and the ratios
of profile units $b_{s+1}^{2|\gamma|}/b_s^{2|\gamma|}$.
An index $\gamma$ can only increase on passage to the
parent, so the product of these ratios costs at most
$b_l^{2w}$. The remaining accumulated loss is
$C_\eta M^\eta$ by the increasing ratios. Projection
to the fixed nested representatives does not raise weight.

For centered fields we use a cost at each location.
An expression in the smooth labels and remainders of
compression §3 costs the sum of the products of their
costs, multiplying each term by its absolute coefficient.
It need only agree against all separated exterior
insertions in the four-space theory. When estimating
several expressions together choose the finite layouts
and converging subnets of their internal coefficients
together. The estimates are uniform. A centered remainder
can be used at twice cost up to fixed constants, by
testing it against 1. Null fields disappear at separation
even with further remainders present since at fixed
scales these are finite sums of products of smooth fields.
We measure costs for margins $\delta$ in and between
cells as in compression, allowing a fixed enlargement
of the small support ball inside that margin.

For any interior $l$, let $\psi_{l,z}=a_l^{-4}
\psi((\cdot-z)/a_l)$ have integral one. We first prove
that for $M\ge\delta^{-4}$ the cost of $V(\psi_{l,z})$
is $\le C\delta^{-K}|V|$ uniformly in $l,z$. Fix its
actual top bound $w$. For successive interior levels
$n,n^+$ the ratio $m_{n^+}/m_n=m_n^{o(1)}$. Indeed
the only exclusions are the two end windows of size
$O(Z_n^5)$ at changes of index. The delays of common §1
separate these windows and $\log L=O(Z_n^{1/10})$.
Start at the first interior $n_0$ with $m_{n_0}\ge
\delta^{-4}$, so $m_{n_0}\le C\delta^{-5}$.
Compress the singleton at $n^+$ to $\psi_{n,z}$
using scale $n$, centering both sides. It is a sum
of thin inputs at that scale with total coefficient
$\le C_\eta m_n^{w+\eta}$ by (1), including the
normalization of the test, and shape loss $m_n^{o(1)}$.
Take the nearest site and retain the bounded shift
on the output profile. Thus the error costs
\[
                       C\delta^{-K}m_n^{-1/2}|V|.                  \tag{2}
\]
In the fixed quotient the output map is $1+O(m_n^{-1/2})$.
To see this, use finitely many fixed smooth exterior
tests separating the quotient at the point, subtracting
means. They exist by locality §1 and translations of
the tests that detect the single-field quotient.
After translating back, their response matrix on
$\psi_{n,z}$ is the point matrix plus $O(m_n^{-1})$,
by analytic separated densities. The error costs in
these tests use **fixed** margins in (3) of compression,
for the very same coefficients. Indeed that estimate
uses the same rooting and numerical extraction at
all margins. Detect at the actual grid location,
translating the exteriors to it and using a large
cell with grid faces. This proves the assertion.
Iterate down to $n_0$, using summability of $m_n^{-1/2}$
for both the matrix products and (2). The initial
smooth field has polynomial cost in $\delta^{-1}$
by energy (1). This proves the claim. The argument
also covers a fixed family of translated or reflected
shapes with bounded seminorms and unit integral.
We may use a radially symmetric signed $\psi$ with
any fixed finite set of initial moments zero, by
finite linear combinations of dilates.

For a cluster of ordinary fields of tops $w_i$ write
$D=\sum_i w_i$. Use smooth tests normalized as measures,
with centers at $z+r c_i$ and radii at most $C r$.
For now assume support separations $\ge r^{1+\kappa}$
and scaled test norms (in $r$ units) at most
$C r^{-b\kappa}$, with fixed $b$. Take the last
interior level $l$ with $a_l\ge r$, so
$a_l=r^{1-o(1)}$. By (1) the thin input coefficients
cost at most $C_\eta r^{-D-\eta}$. Apply compression
at order $w$ with $B\le C r^{-2\kappa}$, allowing
the subpower shape loss. Its **support** in units
$a_l$ stays bounded. The centered group then equals
a centered field of vector $U$ on $\psi_{l,z}$ plus
a remainder of cost
\[
 C\delta^{-K} r^{w+1/2-D}, \qquad
             |U_u|\le C r^{u-D-1/16}.                             \tag{3}
\]
Take $\kappa>0$ sufficiently small for the finite
orders in question, by (1), compression (1),(3),
and subpower growth of $P_l,R$. This also applies
to finite sums with bounded coefficients.
The vector $U$ can be chosen at one reference location
for all locations, at the expense of the same error.
Indeed on the fixed exterior tests the difference of
the two output vectors is $O(r^{w+1/2-D})$ by the
inverse matrix argument above and translation invariance
of the original group. Use the uniform single-field
cost just proved on this difference. The choice can
also be made by exact inversion on the centered
group on these tests.

## 2. Between heat factors

For region width $\le t/2$ centered midway between
the two planes at distances $t$, with spatial projection
in a ball of radius $1/16$, the smooth remainder in (3)
has operator norm
\[
                   \le C t^{-K} r^{w+1/2-D},\qquad
                       r^{1/6}\le t\le1 .                          \tag{4}
\]
For $t=1/(4m)$ apply jointspace §2 with $2t$ as the
interval length, $\delta=c t$ in §1, and $m$ consecutive
intervals in each half-unit cell. Choose $c$ small and
fixed. Here $m_l\ge\delta^{-4}$ for small $r$.
The single-field reexpansions start with supports of
radius $O(\delta^4)$, inside the available margins.
After the common translation aligning the cells,
use (3) separately at each translated position and
its reflected positions. Fill each interior cell
by reflections. The estimate of compression §3
applies to every term including mixtures of different
levels. The end cells with fixed preparation factors
have the finite bounds of jointspace (3) without
reexpansion. Their costs disappear in the increasing
root for the alternating column. This proves (4)
on the whole space. Intermediate $t$ follow by heat
contraction, using a comparable smaller width with
the same margin conditions. At fixed distances the
same bound holds for separated vacuum tests by (3).

## 3. Equal times

For spatial points $r c_i$ at mutual distances $\ge c r$
we give details of the interpolation. Use distinct real
numbers $v_i$ in a fixed bounded set with gaps bounded
below. Move their Minkowski times to $v_i u$ for one
complex $u$, keeping outer heat factors of length $t$.
For $\tau=\min(t,r,1)$ the product between those heats
is holomorphic in a disk $|u|<c_0\tau$ with norm
$\le C\tau^{-K_0}$ on the half disk. In the upper
half plane order by $v_i$, in the lower use the reverse
order and graded sign. In either open half disk energy
(4) gives the bound $C|\Im u|^{-K_0}$ by splitting
the exterior heats and all intermediate gaps.
For the continuation across the interval first
test between ordered Euclidean vectors of locality
§1. At a real $u$ the points have spatial separations
$\ge cr$ and time separations $\le C c_0 r$.
A small common imaginary boost in a direction with
all projected spatial distances $\ge c' r$ puts
them in a tube in the projected order. Such a direction
exists by excluding finitely many narrow bands.
For agreement with both original tubes one can
proceed as follows.

At $u=0$ choose velocities **in projected order**
(for this proof fix $v_i$ equal to these projections
in units $r$). A fixed small boost of either sign
therefore extends the corresponding germ exactly
as in locality §3. At real $|u|<c_0\tau$ the same
boost still puts all internal increments in the
appropriate cone, by the smallness of $c_0$.
The exterior points need attention since the
preparation vectors can have arbitrarily remote
spatial supports. Use ordered point vectors with
spatial separations from the origin bounded by a
fixed multiple of their time distances, in a
narrow open cone on each side. They span a dense
set by analyticity of ordered vector functions
and locality §1. For any fixed such exterior
configuration one may shrink the boost angle to
keep *all* exterior gaps inside their tubes,
including gaps inside the preparation. The joining
gaps have heat margin at least $t$ before the
boost, so that too is possible. Both continuations
agree near zero by the Euclidean densities for
distinct points, and on the interval by continuation.
For the norm bound multiply the scalar matrix element
by $(1-u^2/(c_0\tau)^2)^{K_0}$ on the boundary
circle. The zeros pay $|\Im u|^{-K_0}$ at its two
real endpoints. The maximum principle gives the
asserted bound on the half disk for unit vectors,
independent of the continuation angle. Use a slightly
smaller circle first if necessary. Density and Cauchy
estimates now give the operator assertion. At the
center this is the spatial product, agreeing also
with vacuum matrix elements continued to real
spacelike configurations. Locally one may vary the
real spatial arguments too in this proof. On the
dense vector tests the boosted expressions are
holomorphic near the configuration. They continue
the ordered product, hence give its distributional
boundary there by locality §1. The bounds at the
center are uniform for all such positions.

For $t\ge r^{1/6}$ recover the central value by
interpolation at $u=i j r^{1+\kappa/3}$ for
$j=1,\ldots,J$. The error is bounded by
$C_J r^{-K_0+J\kappa/3}$ by Cauchy's formula or
Taylor expansion. The interpolation coefficients
are independent of $r$. The displaced Euclidean
points now have time gaps $\ge c r^{1+\kappa/3}$.
Approximate each by a signed unit mollifier of
width $r^{1+\kappa}$ with moments zero through
$J$. By energy (4), each further spatial or time
derivative costs at most an additional inverse
gap by the cone and the split heat estimate.
Thus the error is bounded by
$C_J r^{-2K_0+2J\kappa/3}$ after increasing $K_0$
for the finite product. The power $b$ needed in
(3) depends on fixed norms of the test functions,
**independently of $J$**. Their constants can depend
on $J$. Choose $\kappa$ first and then $J$ large.
Apply (3)–(4) to this fixed linear combination.
Replace the single output profile by a point using
moments of $\psi$ zero through $J$ and energy (4)
with $t$ as margin. Its error is at most
$C_J r^{-D-1} t^{-K'}(C a_l/t)^J$, again adequate.
The numerical part may be taken to be the actual
vacuum value by testing against $\Omega$.

## 4. Covariant coefficients

For the same product and for its rotations the
centered separated vacuum expansion has error
$C_W r^{w+1/2-D}$ on fixed separated exterior tests.
For spatial positions this follows by (3) and
the same interpolation. For arbitrary fixed exteriors
one can also use locality §1 directly on the
approximation errors. Rotate any finite list of
distinct Euclidean points to create time gaps at
least a fixed multiple of their smallest separation.
Energy (4) then bounds every further derivative by
one extra inverse separation. Smear the exterior
after this estimate, using separated exterior
profiles. For other orientations of the cluster
rotate it back, keeping the exterior in a compact
family. Use a fixed inverse system of point tests
for $\mathcal Q_w$ to define a continuous coefficient
from these vacuum values, then average equivariantly
over $\operatorname{Spin}(4)$ on both points and
inputs. This changes the coefficient in quotient
norm by $O(r^{w+1/2-D})$. By energy (4) this is
allowed in (4), increasing $K$. The angular dependence
on a rotation orbit is now in a finite matrix
representation. For the collinear configurations
used below it is a finite sum of spherical harmonics.
We may project onto the actual charge and colour
symmetries in the same way.

For a spatial configuration write $A_r$ for its
product and $U_r$ for this coefficient. The forms
on heat ranges are consistent by translation and
density. With $R_H=1+H$ and $p$ sufficiently large,
\[
 \left\| R_H^{-p}
   (A_r-\omega(A_r)1-\Phi_{U_r}) R_H^{-p}\right\|
                        \le C r^{w+1/2-D}.                         \tag{5}
\]
Indeed on heat margins $\ge t$, for $t<r^{1/6}$
use the central bound in §3 and the polynomial
bound on $U_r$ from (3), at cost $(rt)^{-K''}$.
For larger $t\le1$ use (4). The two Laplace integrals
reduce to integrating these bounds against
$C_p t^{p-1}dt$ and the bound at 1, as in energy §4.
Take $p>K+K''+6(K''+w+2)$. Differentiating in the
center, or acting by a supercharge on a form, is
allowed with a fixed increase of $p$ by fullcone §2.
For use with real-time smearing, the central value
on the dense tests agrees with the spacelike product
as above. Smear all sites in disjoint spacelike
neighborhoods and pass with the same estimates, or
use the continued matrix elements there before the
common translation. This proves the fixed-energy
interpretation of (5), with no uniformity in the
number of fields assumed.
