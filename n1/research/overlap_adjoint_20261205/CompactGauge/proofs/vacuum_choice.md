# A supported vacuum with the prescribed physical tests

## One sequence of scales

Use the spaces and measure of [the fibre construction](vacuum_fibres.md).
At level $q$ take a finite product of separated profiles in
the scaled box, with each simple field in reference coordinates
$a_r^{-4}\mathcal L_{q,r}^{-1} B_q e_q(v)$ of
[the short-distance comparison](wick.md). For a mixed
field make the [triangular change](factors.md) first and
scale central derivatives by their actual degrees. Include
the preceding scalar changes, including singleton means.
Write $A_q$ for the slab of the resulting product placed
strictly inside scaled time width $b$, of physical width
$a_q b$. Write $l$ for its free reading and $g_q=c_{A_q}$.
For every fixed real $T>0$,
$$
 \int_X g_q\,d\nu\longrightarrow l,\qquad
 \int_X|g_q|^2\,d\nu=\|E A_q\Omega\|^2
                  \le \|e^{-T a_q H}A_q\Omega\|^2.                 \tag{1}
$$
The first limit is (4) of the comparison with the central
kernels. The last square is the reflected product with
scaled additional empty interval $2T$. For fixed $T$ all
crossing pairs have positive separation. Reverse the order
and reflect the scaled fields on one side. The covariance,
Wick polynomials and transport on that side are the reflected
ones, by equivariance of the columns and contractions. Thus
the same comparison gives the limiting free reflected square.
Every crossing spin or curvature contraction tends uniformly
to zero as $T$ increases, with each prescribed derivative.
The remaining terms give $|l|^2$. Taking the upper limit
in (1) at fixed $T$ first proves
$$
             \int_X |g_q-l|^2\,d\nu\longrightarrow0.               \tag{2}
$$
Separated joint profiles follow by the summable smooth
expansions with the orders on both copies. This also
works with bounded changes of coordinates having limits.
In particular apply it to both levels of the pair $q,p$
in [the interaction test](cycle.md) with the common
physical matrix there. The two-level argument needs
no comparison mixing both scales in one product.

For every positive threshold $\epsilon$, the measure
of the set $|g_q-l|\ge\epsilon$ is bounded by (2)
divided by $\epsilon^2$. Use the following countable
family, enumerating tuples and their means separately.

* At each top, parity, finite reference and copy support,
  take a finite set of smooth profiles in a positive
  half ball detecting the full quotient of the
  [free jets](rank.md), including all central and
  mixed products. Test every entry of their reflected
  Gram matrices. The free null space is the intersection
  of the kernels by the Cauchy data test there, and
  a finite intersection suffices in finite dimension.
* Where the Lie algebra is nonzero take the invariant
  even spin bilinear and odd curvature-spin field on
  every available orbit, including the contractions
  of central colours using the given kinetic form.
  At $n$ distinct positive times use smooth bumps
  sufficiently small to preserve the positive mirror
  rank for each integer $n$. Indeed at spatial zero,
  after the fixed reflected spin contraction the
  matrix is a positive constant times $(s+t)^{-k}$
  with $k=6,7$ respectively. It is the Gram matrix
  of the independent exponentials $e^{-s u}$ for
  $u^{k-1}du/(k-1)!$ on the positive axis.
* Take every finite Fourier sum, individual profile,
  endpoint square and fixed smeared sublist in the
  [two-distance and fourth-order tests](cycle.md)
  for each simple orbit. Include also the frame
  coordinates before summation. The uncentered endpoint
  squares suffice for the tail bound since centering
  subtracts a nonnegative square.

Select one increasing subsequence of pairs on which
all converge almost everywhere. Explicitly at position
$n$ require failure probability at most $2^{-n}$ at
threshold $2^{-n}$ on each of the first $n$ tests.
For any fixed test the sum of those probabilities
on its tail is finite. The first Borel–Cantelli lemma
and countable intersection prove the assertion. See
[the Lean proof](../lean/Selection.lean) with the
pair index as its sequence argument. Intersect with
the preceding conull set and all its finite frame
translates.

At each such point the centered Gram ranks are at
least the free quotient dimensions at sufficiently
late positions of this subsequence. All changes of
coordinates are invertible on the enlarged space.
Every original separated null acts as its mean on
the whole smooth domain by [locality and the local
cores](locality.md), hence also by (2) of the fibre
proof. The matching upper dimension in
[the product quotient](physical_jets.md) implies
that **exactly** the same space acts as scalars
there. In particular no extra cubic relation can
be imposed in choosing the vacuum. Infinite rank
in both parities follows from the second family.
For the last family, (1) in each direction of
reflection and the recovered covariance in the
fibre give the tail bound (4) of the cycle proof
with the bounded endpoint squares there. Choose
the truncations first for the common limiting
bounds, then one sufficiently late pair for
both the full and chosen readings and all the
finite orbit tests. Their errors fit the same
$1/128$ entry allowance and the same nonzero
fourth-order test. Freeze these finite choices
for both readings. The original coefficients and
the calibration are unchanged.

## Physical subspace and extremality

For a point $y$ as above take the closed span of
**invariant words** on $\Omega_y$. These are the
averages of complete words, including the invariant
contractions of open coordinates at different points.
One need not implement the group by unitaries fixing
$\Omega_y$. This is a cyclic representation of the
invariant polynomial algebra. To see all the requisite
density statements simultaneously, include also the
following countable approximations in the conull set
before fixing the point. For each full word averaged
under the finite group, approximate its vacuum vector
in the original space by averaged real-time local
words and by averaged ordered Euclidean vectors in
each of the small boxes. These approximations exist
by the bounded finite projection on the original
space. Require summable squared errors and use (1)
of the fibre proof again. Density on the averaged
words follows for arbitrary tests by the same graph
bounds, using the finitely many transformed inputs.
Thus the physical subspace is the same for all these
spans. It reduces real translations and carries the
group, parity and the invariant charge rows and
adjoints by their equivariance and graph bounds.
The heat-core argument for their closures works
within this subspace. Its invariant line is still
exactly the vacuum. Any component-invariant field
which is scalar here has zero centered Gram norm
on the vacuum, so the rank conclusion above restricts
also to the invariant labels. The finite flat case
has just the unit physical space by
[the finite count](count.md).

In this representation take forms $F_R$ of fixed
parity and absolute bound one in the product of
the two graph norms of $(1+H_y)^k$, $k\ge0$.
Require for each homogeneous invariant local word
$A$ supported in $|t|+|\mathbf x|<R$ the identity
$$
 F_R(A^*v,w)=(-1)^{|F_R||A|}F_R(v,Aw)
$$
on the local polynomial core. For fixed graph vectors,
uniformly over this class,
$$
 F_R(v,w)-\langle v,w\rangle F_R(\Omega_y,\Omega_y)
                                 \longrightarrow0.                 \tag{3}
$$
Indeed any sequence with $R$ increasing to infinity
has a subsequence converging on a countable graph
dense set and hence pointwise. Its limit has the
identity for every compact word. Apply it to translates
of $A$ between two vacua. The two sides are Fourier
transforms of finite complex measures on opposite
cones, by the graph bound, joint spectral theorem
and antilinear first argument. They must be supported
at zero by uniqueness. This projection is the vacuum
line. Hence the value with $A\Omega_y$ on the right
is its vacuum coefficient times the vacuum value.
Move the other polynomial across using the identity.
For odd forms the vacuum value is zero. For even
forms there is no sign. Density in each graph norm
gives (3) by the subsequence criterion. Finite nets
extend it to compact sets of graph pairs.

The proof for ordinary commuting forms omits the sign.
In a convex splitting of the vacuum functional each
positive summand is bounded on polynomial vectors
by domination of the positive diagonal and Schwarz.
Associativity gives ordinary weak commutation, hence
each normalized summand equals the vacuum functional.
This proves extremality. A fixed translated homogeneous
local word with $|\mathbf x|-|t|$ increasing to infinity
obeys the exterior condition by graded locality and
has a uniform energy bound there. Thus (3) gives
spatial cluster. Finite-rank approximation extends it
to positive densities with finite trace weighted by
$(1+H_y)^k$ on both sides, using the bound on the
remaining weighted trace. For bounded exterior
detectors one takes $k=0$.

Use the trivial exterior centre background, zero
theta, no imposed flux and the exhausting four-space
sequence. All charge limits use compact spatial
plateaux increasing to all space, with the time
tests specified in the charge construction. Finite
energy vectors belong to this vacuum representation.
Opposite asymptotic values of a bounded local detector
cannot be obtained there by (3). No states imposing
domain walls, strings or external centre defects or
their possible surface charges enter the domain.
There is no mass-gap hypothesis.

## Fixing the point

Use the [support selection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/sector.md)
with orbit neighbourhoods. Choose a compact subset
of this simultaneous conull set of measure greater
than $1/2$ by regularity. Enlarge by its finitely
many frame translates, restrict the measure to
their union and take its support $K$. A countable
base shows that no further measure is lost.
Successively minimize the real and imaginary parts
of a countable separating family of generators on
$K$, retaining the full compact minimizer set at
each step. The intersection is a single point
$y_*$ by compactness and separation. Keep this
choice and the associated tests throughout.

With a compatible metric use $B_j$ equal to the
union of the frame translates of the relative
$1/j$ ball around $y_*$ in $K$. It has positive
measure. In the original frame space put
$$
    \psi_j=\nu(B_j)^{-1/2}\widehat{\mathbf1_{B_j}}\,\Omega .
$$
These are even invariant unit vectors of energy zero.
For every invariant word $A$ in the compressed algebra,
$$
 \langle\psi_j,A\psi_j\rangle
   =\nu(B_j)^{-1}\int_{B_j} c_A\,d\nu\longrightarrow c_A(y_*).
                                                                    \tag{4}
$$
Indeed $c_A$ is continuous and constant along the
chosen orbit, so the maximum deviation on $B_j$
tends to zero. The projection on the full tensor is
essential in (4). Neither an atom nor a canonical
choice independent of the coordinate order is
required.

## Distant preparation on the original sequence

The cyclic small boxes of [the slab proof](central_slabs.md)
give finite sums of strictly ordered polynomial words
$W_j$ in the same box of side $1/4$ inside $1<x_4<2$
such that $\|[W_j]-\psi_j\|\le2^{-j}$. Keep the even
part and average the **entire** word under the components,
both contractive. All tops are allowed for this
approximation. With $t_j=3j$ and $F_j=T_{t_j e_4}W_j$,
a fixed completed interior $B$ supported in $|x_4|<b$
satisfies for $t_j>b$
$$
 \begin{aligned}
 \omega((\vartheta F_j) B F_j)
  &=\langle v_j,A_{2b}(T_{b e_4}B)v_j\rangle,\\
 v_j&=e^{-(t_j-b)H}[W_j],\qquad
 \|v_j-\psi_j\|\le2^{-j}.
 \end{aligned}
$$
The error in replacing both vectors is bounded by
$3\cdot2^{-j}\|A_{2b}(T_{b e_4}B)\|$. By (4) this
prepares the chosen phase, including on the unit.

To pull this statement back to the original finite
integrals it matters that the profile order on a
fixed interior stays fixed. For $p$ interior labels
through top $\Delta$ in a fixed product box take
$$
 D=\max(5,4+\lceil p(\Delta-4)_+\rceil),\qquad
 m=D+2p+12+\lceil\Delta\rceil,\qquad r=(m+4)p+2 .
$$
At fixed $j$ treat the interior as one group and
each strictly separated exterior letter as its own
group. Use [the within-group estimates](source_limit.md)
at their respective orders. A diagonal counterterm
has no cross-group support. In a cross contraction
between central legs the moving shells above the
fixed positive gap no longer connect the groups,
and the remaining smooth kernels admit the
[closed shift expansions](tiled_jets.md) with
arbitrary fixed orders on the two ends separately.
Thus an increased exterior order raises the kernel
constant and the exterior norms only. For simple
arrays above the same gap use the mixed-entry cover
bound (2) of [density](density.md) with the maximum
of the powers required by the evaluated groups.
Below it finitely many steps act on those evaluated
arrays. At fixed period the discrete covariance error
uses the same separate estimates, since at fixed
$j$ every negative power of $a_N$ in the discarded
compact regions is dominated by the central coupling,
and a fixed power of $H_t$ times $a_N^{1/4}$ vanishes.
The joint Fourier expansion applies to the interior
alone. The resulting bound on its smooth joint test
$\Phi$ is $C_{j,D_0}\|\Phi\|_{C^r}$ for large cutoff
and $C_j\|\Phi\|_{C^r}$ for the continuum values at
large periods by the one-tile estimate, with the
exterior profiles fixed.

Enumerate the interior basis lists on integer boxes.
At step $j$ take the first $j$ fitting inside
$[-j,j]^4$ and the unit. Choose an increasing selected
side $D_0>j t_j$ giving error at most $2^{-j}$ to
the volume limit for the pairing on each unit
$C^{r+1}$ ball. Then choose increasing cutoff depth
on the selected sequence for that side with the same
tolerance to its cutoff limit. Both choices follow
by finite nets in $C^r$ and the two preceding bounds,
in this order. The error is eventually at most
$2^{1-j}\|\Phi\|_{C^{r+1}}$ for each fixed list.
Thus the original normalized finite expectations
with these distant even insertions converge on the
full compact polynomial family to $\omega_{y_*}$.
Their value at the empty interior tends to one.
This [diagonal preparation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/prepare.md)
keeps the vacuum divisor, zero-mass antiperiodic
sequence and all contact coefficients. The periodic
states without exterior insertions can retain the
mixture.
