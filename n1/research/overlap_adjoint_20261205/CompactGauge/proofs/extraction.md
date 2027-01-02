# Sparse readings of the complete output

## Local operators of weight at most four

Use the logarithm on the good domain of [compact integration](compact.md),
including its full scalar. Use real jets through at least order five.
Keep the rooted coefficient norm with exponent $s$ and jet radius
$\rho$, reducing both to at most one. The ordered paths need not
be invariant under coordinate rotations. Thus we first use the full
translation-covariant gauge-invariant family. The microscopic rotation,
axial and contact laws act on its reassembled functional.

Write $G$ for a Clifford blade of length $l$ in this section.
The transpose rule of [channels](channels.md) makes $CG$ skew for
$l=0,3,4$ and symmetric for $l=1,2$. For each symmetric color
pairing the complete spin list in the retained field $\chi$ is

$$
 \chi^TCG\chi/2\quad(l=0,3,4),\qquad
 \chi^TCG\nabla_\mu\chi/2\quad(l=1,2).
$$

Use every axis $\mu$ and the actual centered signed difference.
For a skew color pairing interchange the two blade lists by
integration by parts. The color matrix is inserted between the
slots. On a simple ideal only the metric occurs. On the torus
keep every matrix before the component projection. There is no
simple–torus bilinear. Gauge variation of the one-derivative term
fixes its connection by the inhomogeneous derivative of the gauge
parameter. An independent symmetric three-color tensor with a bare
connection fails this test. Two spinors and a curvature have weight
five. Four spinors start at six. The contact-subtracted symmetry
is not imposed as a bare sitewise phase on the retained field.

For the gauge part keep the vacuum and every ordered pair of curvature
planes with its allowed color pairing. For equal planes only the
symmetric color matrix enters. For distinct planes order them
lexicographically, allowing both color symmetries. Take simultaneous
component invariants after forming the full matrices. A gauge-invariant
central curvature of weight two and its ordinary derivatives are
possible before using the action. Derivatives sum to zero.
In the local central sector the action is even in the torus curl,
the adjoint is neutral, and the torus logarithms enter only through
face sums. Indeed the tree-fixed reference crossings contribute just
the coarse curl in a parallel frame. Negate the central free logs
and coarse torus logs together at the identity germ. Every Haar
factor and real character is unchanged. Hence the linear bulk
reading vanishes. This is a local statement and does not impose
an inversion on the full disconnected group or on its shifted fluxes.

For the completeness of this list one must also exclude a
Chern–Simons density times a constant one-form. Here are the details
for the summed local action. At the identity all Taylor coefficients
needed for a fixed order have connected expansions with an exponential
length margin. For comparison with the cover, replace every fixed
background propagator by its periodization at identity. For $H_W$
this is immediate for each finite power. The geometric series of
[lift](lift.md) and the inverse Hessian power estimates in
[fiber](fiber.md) give the same limit with exponential tails.
Equivalently, on the periodic cell cover, each constant-coefficient
weighted inverse has an absolutely summable kernel. Periodizing it with
the prescribed signs gives an inverse by direct multiplication and
hence the finite inverse. The finite polynomial $T_J$ is unchanged
under lifting on every nonwrapping support. A tag-free connected
term of size below a quarter of the shortest period has the same
value in a lift with the cuts moved outside. Differences are bounded
by $C(g)e^{-c N_{\min}}$ in each fixed moment by the spare exponent.
Keep the finite-volume difference in the remainder.

Sample smooth periodic connections by their ordered segment transports
on a unit torus of mesh $1/N$. Taylor expansion of a transport follows
by successive integration along the segment. The anchored position
moments above bound expansions about its base. A fifth derivative
cost after summing sites is bounded by $C(g)/N$. Smooth periodic
quadrature has errors smaller than any fixed inverse power by Fourier
summation. Comparing powers $N^{4-j}$ in gauge-related configurations
shows invariance of each integrated local term through weight four.
For simple color there is no linear term. The two-field momentum
kernel $K_{ij}$ satisfies $p_iK_{ij}=K_{ij}p_j=0$ in Euclidean matrix
notation and $K_{ij}(p)=K_{ji}(-p)$. Its constant vanishes. The
linear coefficient is alternating and has the Chern–Simons completion.
The transverse homogeneous quadratic part has the curvature completion
with coefficients

$$
 \tfrac16(\partial_r\partial_s K_{ij}
 -\partial_i\partial_s K_{rj}
 -\partial_r\partial_j K_{is}
 +\partial_i\partial_j K_{rs}).
$$

Contraction with the two momenta in slots $r,s$ gives $K_{ij}$
since transversality and homogeneity give factors $2,1,1,2$.
Keep the fully alternating curvature pairing separately. Once these
completions are subtracted, the lowest remaining degree $j\ge3$
is transverse in the first $j-1$ independent momenta. It vanishes
when any such momentum is set to zero, by the linear coefficient
in that Ward identity. Its momentum degree must be at least $j-1$,
but is at most $4-j$. No other cubic or quartic completion remains.
For a torus the explicit curl dependence already excludes an
undifferentiated potential.

For each omitted axis sample a pure gauge constant along that axis
from a long-root $SU(2)$ of unit winding on the other three.
The map on a ball $\cos f+i\hat x\cdot\sigma\sin f$ with $f$ linear
near zero, rising to $\pi$ and constant near the boundary, gives
absolute integral of the trace cube
$12\cdot4\pi\int_0^\pi\sin^2 f\,df=24\pi^2$ in the defining doublet.
Maurer–Cartan gives $8\pi^2$ for the absolute Chern–Simons integral,
multiplied by the positive restriction index of the chosen trace.
The projection to the actual global form gives a legal site gauge
change. The scalar logarithm is real and unchanged. The weight-three
term would grow linearly with $N$ while the rest after the vacuum
is bounded. Hence its coefficient vanishes for each omitted axis.

## Fermion readings

At identity use the retained skew quadratic $CM$ and take its
site-averaged symbol. For each pair $x,y$ average $e^{ip\cdot r}$
times the spin cut sign over shortest displacements $r$ from $x$
to $y$, including both lifts at a tie. Multiply the block $M_{xy}$
by this average, sum over $y$ and average over $x$ to form
$\widehat M(p)$. In a simple block of dimension $d_o$ read

$$
 \frac{\operatorname{Tr}(G^\dagger\widehat M(0))}{4d_o},\qquad
 \frac{\operatorname{Tr}(G^\dagger\partial_\mu\widehat M(0))}{4i d_o}.
$$

The indicated blades have squared trace norm $4d_o$ and are orthogonal.
For the torus first take the spin trace divided by four in each color
entry, then take the required symmetric or skew part. The signed
centered difference has first moment one also at period two. There
the two paths reach the same neighbor with opposite signs, and the
signed shortest lifts each supply half the first moment.
This is a left inverse on $6+40$ fermion entries per simple metric.
For any invariant color projection one can use orthogonal averaging
on these entries.

## Eighteen two-link probes and three four-link probes

Use the forward positive face $B_p(x)$ and the real Lie projection
$F_p^+(x)=\Pi(L(B_p)-L(B_p)^*)/2$ on the small sheet. The gauge
representatives are the sums over $x$ of
$H_{pq}(F_p^+(x),F_q^+(x))$ with $p\le q$ and the color forms above.
Use the scalar at identity per site for the vacuum.
The following extraction directly isolates one plane pair per test.
Link arguments are $\exp(tX)$ in the direction of a Lie vector $X$,
with **independent** variables on different links. Write $(y,i)$
for the positive link in axis $i$ based at $y$ and $\hat i$ for
its unit displacement.

* For $p=q=(r,s)$ use $(\hat s,r),(\hat r,s)$. The only common
  positive face base is zero and both faces have plane $p$. The mixed
  derivative gives $-2H_{pp}(X,Y)$.
* For distinct planes sharing axis $j$, write $i$ for the other
  axis of $p$ and $k$ for that of $q$. Use $(\hat j,i),(\hat k,j)$.
  The only common base is zero and the derivative gives $H_{pq}(X,Y)$
  times the product of the two boundary signs. This includes the
  skew part on the torus.
* For $p=(r,s)$ and $q=(k,l)$ disjoint in increasing order use
  $(0,r),(0,s),(\hat r,s),(\hat l,k)$. The first three directions
  in color are the same $X$ and the fourth is $Y$. The skew projected
  face has first and third derivatives $X,\Pi(dL(X)^3)$ along
  repeated commuting $X$. Its even derivatives vanish for such a
  single direction. For these four distinct edges the only common
  base is zero. At that base the third and fourth edges can occur
  only in $p$ and $q$ respectively. The other two cannot occur in
  $q$. Consequently no noncommuting two-plus-two derivative enters.
  The mixed fourth derivative is exactly
  $H_{pq}(\Pi(dL(X)^3),Y)$, since the boundary signs are $+,-,+,-$.

For all three rules a link $(x,i)$ occurs in a forward plane through
$i$ at $x$ or $x-\hat j$ for the partner axis $j$, with opposite signs.
This gives the asserted intersections even if $-\hat j=\hat j$.
[The incidence check](../checks/extract.py) exhausts all sixteen
identification patterns. For a unit $X$ in one faithful block the
pairing of $\Pi(dL(X)^3)$ with $X$ is
$-2\operatorname{tr}_L(dL(X)^4)\le-1/(2l)$ by Cauchy.
Hence the cubic directions span the whole block. More quantitatively,
for each unit $Y$ take the unit vector representing
$H_{pq}(\,\cdot\,,Y)$ divided by its norm if nonzero.
The supremum of the fourth readings bounds that norm divided by
$2l$. For the actual fourth jet, which need not have this form, the
following fixes a bounded linear extension. At each basis $Y$ use
the whole cubic polynomial of $X$ in the mixed derivative. Obtain
its coefficients by three-slot polarization with eight signed sums.
On the range of the structured map each recovered **component**
has functional norm at most $2l$ in supremum norm on the unit
sphere, by the preceding argument. Extend to all cubics with
the same norm, and among such extensions choose the unique one
of least squared Euclidean coefficient norm in the monomial basis.
Existence follows by extending one direction at a time. For a new
vector $v$ and old functional $f$ of bound $B$, require its value
at $v$ to be between
$\sup_x(f(x)-B\|x-v\|)$ and $\inf_y(f(y)+B\|y-v\|)$
over the old space. The interval is nonempty by the triangle
inequality. Homogeneity gives the bound on the enlarged space.
The final feasible set is closed and convex in finite dimension,
so the strictly convex minimum exists and is unique.
This is an actual left inverse on the representative subspace
and a fixed prescription on the remaining data. The norm
bound on that prescription does not follow from an arbitrary
least-squares projection. No representation-specific choice of Cartan spectrum
is required. In particular the orientation-odd fourth-order column is
retained at period two.

## Bounds and restoration

Denote the good logarithm bound in [compact](compact.md)
by $E$, with the radius reduced for the indicated kinetic frame.
The vacuum costs $E$. Each spin entry costs at most $2E$, or $2E/s$
with one derivative, since a displacement is at most the size of
its connected support and $n e^{-sn}\le1/s$ for $n\ge1$.
For a gauge test all mixed derivatives are on distinct links.
Anchor at the first link. The order-$j$ mixed evaluation on unit
directions costs at most $j!d^{j/2}E\rho^{-j}$ by expanding the
frame coefficients. Thus per color entry one may use

$$
 B_{\rm read}=2E(1+1/s)+2d E\rho^{-2}
                           +48l_{\max}d^2 E\rho^{-4}
$$

with $l_{\max}$ the largest representation dimension. Use the
unprojected entry count when applying a color projection.
Here the fourth-order term bounds each extended component of the reading
$H_{pq}(\Pi(\mathrm dL(X)^3),Y)$ and its recovered two-color
form by the bounded extension. It does not bound
an arbitrary unstructured fourth-order vertex from those readings.
A finite common norm bound $D_*$ for the representatives is obtained
by taking their actual support sums on a single root neighborhood,
including the derivatives through $k$ on the closed small chart.
More explicitly one can take $16e^{16s}$ times the maximum sum of
absolute exterior and Taylor coefficients of one site summand over
all its placements through the root, with the $4d$ coordinate fields
at radius two. These maxima are over finitely many links on a compact
set, independent of volume. Let $N_*$ count the unprojected entries.
The remainder after subtracting the readings has bound
$E+N_*D_* B_{\rm read}$. For any degree $j\ge3$, at smaller field
radius $h\le2$ the unchanged tail at degree at least $j$ costs at
most $(h/2)^j E$. Original tags are retained. In the full disjoint
representation reattach any extracted terms and the complete
remainder before the next integral. There is no truncation of higher
degrees or pointwise imposition of the microscopic symmetries on
the asymmetric average.
