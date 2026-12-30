# The adjoint index on tori of every side

[Regulator](regulator.md) · [Axial identity](sources.md#axial-rotation) · [Step 4 in Lean](../formal/overlay/Paper/Step04.lean)

For periodic SU(2) links on the fine torus of side $2N$, use the two-link
hops, signs and half-overlap operator $D$ of the
[regulator](regulator.md). With the trace over sites, spin and adjoint
color, the following implication holds for **every** positive integer $N$.

$$
\max_{\text{fine plaquettes }p}\|U_p-1\|_{\rm op}\le 2^{-67}
\quad\Longrightarrow\quad
\nu=\operatorname{Tr}\gamma_5(1-D)\in4\mathbb Z .
$$

This sufficient bound is deliberately small. It gives a choice of cutoff
independent of $N$. The condition $\|U_p-1\|\le1/1000$ on its own is
outside this proof. The existing Lean theorem uses $N=2MB$ with a
sufficiently large block size $B$ and an existential cap depending on $B$.
The all-side result below is an analytic proof.

## Comparing ranks

For a representation $R$, let $r_R$ count the positive eigenvalues of its
Hermitian Wilson operator $H_W$, with multiplicity. The
[plaquette comparison](regulator.md#2-which-plaquettes-enter-the-sign-function)
bounds every matter plaquette in the doublet by $4\cdot2^{-67}=2^{-65}$
in distance from one, and in the adjoint by $2^{-64}$. Both kernels
have $H_W^2\ge1/2$. This bound persists for arbitrary unit complex phases
on the seams, since those phases cancel around each square.

There are $12N^4$ adjoint spin-color-site slots and
$\operatorname{Tr}\gamma_5=0$. Hence

$$
\nu=-\tfrac12\operatorname{Tr}\operatorname{sign}H_W
=6N^4-r_{\rm Ad}.
$$

For a singlet, each free momentum has four spin slots, two positive and
two negative, because $H_W$ is traceless there and its square is a positive
scalar matrix. Thus $r_{\mathbf1}=2N^4$. We will prove

$$
r_{\rm Ad}+5r_{\mathbf1}=4r_{\mathbf2}.
$$

It follows that $\nu=4(4N^4-r_{\mathbf2})$.

## Why one may work on a cover

Repeat the matter links with period $N$ on a torus of side $3BN$, where
$B=2^{20}$. Impose the antiperiodic condition on the large torus by
extending spinors to its cover. The translations by $N$ in the four axes
commute with one another and with the kernel. Each has $(3B)$-th power
$-1$. For each tuple of phases $z_\mu^{3B}=-1$, an arbitrary spinor on the
small box extends uniquely to a simultaneous eigenvector by the rule
$\psi(x+N\hat\mu)=z_\mu\psi(x)$. The sectors are orthogonal and their
dimensions sum to the dimension of the full space.

On each sector we have the original operator with seam phases $z_\mu$.
Along any continuous motion of these phases to $-1$ the gap stays open.
The positive rank, an integer and the trace of a continuous projection,
is constant. Each of the three ranks is therefore multiplied by exactly
$(3B)^4$. We can cancel this common integer from a rank equality.
This argument uses **no** division of a congruence modulo four.

## A slowly varying pair of doublets

Work on the enlarged matter lattice. Divide it into cubes of side $B$.
There are $3N\ge3$ cubes along each direction. In each cube order the
four relative coordinates and cut along the ties. This gives $4!$ simplices
whose induced face subdivisions agree. There are at most $2^4 4!=384$
incident simplices at any grid vertex.

At each grid vertex choose a unit vector $p$ in two copies of the
doublet, regarded as the real unit sphere in dimension eight. For each
simplex transport its five vertex values to the lower corner of its cube,
using a fixed coordinate order. All transports of these auxiliary vectors
are periodic and use the two-link doublet transports without spin signs.

Choose the vertices successively. In each incident simplex exclude the
vectors that after transport have distance at most $1/8$ from the real
span of the earlier transported vectors. This span has dimension at most
four. Enlarge it to a four-plane. For uniform surface measure the squared
distance to this plane has density $6t(1-t)$ on $[0,1]$. Indeed split a
standard real Gaussian into two four-dimensional blocks. Their independent
squared lengths each have density $s e^{-s/2}/4$ for $s>0$ by radial
integration. Substituting the total squared length and the fraction in the
orthogonal block leaves $t(1-t)$ with integral $1/6$. Consequently the
excluded fraction at one vertex is at most

$$
384\int_0^{1/64}6t(1-t)\,dt
\le\frac{384\cdot3}{8^4}<1 .
$$

Thus a choice exists at every stage, uniformly in the number of cubes.
For each simplex the real matrix with the five transported vectors as
columns has product of singular values at least $8^{-4}$ by successive
orthogonal projection. Their squared sum is five, so the largest four
have product at most $(5/4)^2$. Its smallest singular value is at least
$16/(25\cdot8^4)$. Every convex combination of these columns has norm at
least

$$
\frac{16}{25\cdot8^4\sqrt5}>\frac1{16384}=\frac{64}{B},
$$

since five nonnegative coefficients summing to one have Euclidean norm
at least $1/\sqrt5$.

At a matter site $x$ take the barycentric combination with each contributing
vertex first transported to $x$, in fixed coordinate order. Denote this
unnormalized vector by $v(x)$. On a common face only the face vertices
contribute, and the coordinate paths lie in that face whenever a coordinate
is fixed. On a tie inside a cube the same rule uses the same endpoints
and paths. The result is single valued and periodic.

To compare with the combination at the lower corner with these same
coefficients, continue the paths from $x$ to that corner. Their lengths
are at most $8B$. Sort the directed steps by coordinate, preserving order
within each coordinate, then cancel backtracking. Every intermediate
path stays in the cube because every one-coordinate projection follows
the original sequence. Each swap costs at most $2^{-65}$ by unitarity and
the matter plaquette bound, including reversed orientations. There are
fewer than $(8B)^2/2$ swaps, hence

$$
32 B^2\,2^{-65}=1/B,\qquad \|v(x)\|>63/B .
$$

A unit lattice edge lies in a closed simplex. Along it the one moving
coordinate never crosses a fixed integer coordinate in its interior.
The barycentric coefficients are successive differences of the ordered
coordinates divided by $B$, including the two endpoints $0,B$.
Their total absolute change is $2/B$. For the vertex transports at the two
ends, first continue along the edge, then apply the same sorting argument
to paths of length at most $4B+1$. Writing $V_\mu(x)$ for the two-link
doublet transport acting on both copies, this gives

$$
\|V_\mu(x)v(x+\hat\mu)-v(x)\|\le 2/B+1/B.
$$

For nonzero vectors $u,w$ the identity

$$
\|u-w\|^2=(\|u\|-\|w\|)^2+
\|u\|\|w\|\left\|\frac{u}{\|u\|}-\frac{w}{\|w\|}\right\|^2
$$

gives the unit extension $p(x)=v(x)/\|v(x)\|$ with

$$
\|V_\mu(x)p(x+\hat\mu)-p(x)\|\le3/63=1/21 .
$$

## The eight-dimensional comparison

Use the [matrix in the port](../formal/overlay/YM/CF/Index/Clutch.lean).
For the two columns $p_0,p_1$ of the pair, let $P_j$ be the quaternionic
matrix with first column $p_j$ for $j=0,1$. Explicitly, for a column $(z,w)^T$ it is

$$
\begin{pmatrix}z&-\bar w\\ w&\bar z\end{pmatrix}.
$$

It satisfies $P_j^\dagger P_j=P_jP_j^\dagger=\|p_j\|^2 1$ and
$P_j(gp)=gP_j(p)$ for $g\in SU(2)$. On two complex two-by-two matrices
$v,w$ with the Hilbert–Schmidt norm the map is

$$
K(p)(v,w)=(vP_1+P_0 w,\ -P_0^\dagger v+wP_1^\dagger).
$$

The cross terms in its squared norm are twice the real part of

$$
\operatorname{tr}(P_1^\dagger v^\dagger P_0 w)
-\operatorname{tr}(v^\dagger P_0 wP_1^\dagger)=0 .
$$

Hence $K(p)^\dagger K(p)=\|p\|^2 1$ even off the unit sphere.
Real linearity in $p$ gives $\|K(p)-K(q)\|=\|p-q\|$.
If $(v',w')=K(p)(v,w)$, direct substitution yields

$$
K(gp)(gvg^\dagger,w)=(gv',w'g^\dagger).
$$

On the left the traceless part of $v$ gives the adjoint, its scalar
part and all four entries of $w$ give five singlets. On the right the two
columns and the two dual rows are four doublets, since the determinant
form intertwines the doublet with its dual.

Act by $K(p(x))$ at each site and leave spin untouched. The preceding
transport estimate bounds the difference between the corresponding
conjugated forward shifts by $1/21$. Taking adjoints gives the same bound
for the reverse shifts. The seam signs are common to both sides. The
coefficients of the two shifts in the Wilson operator are
$-(1-\gamma_\mu)/2$ and $-(1+\gamma_\mu)/2$, each of norm one.
The Hermitian kernels after identification therefore differ by at most

$$
4\cdot2/21=8/21<1/\sqrt2 .
$$

Every point on the line segment between them has norm on each unit vector
at least $1/\sqrt2-8/21>0$. No eigenvalue crosses zero. Equality of
positive ranks and additivity over the indicated summands give the
claimed equality on the cover and hence on the original torus.

The argument concerns periodic SU(2) gauge fields with no imposed center
background. [The one-plane twist](twist.md) instead uses two matrix
transports with the same central sign. The periodic result gives an exact
finite selection rule. It supplies no bound
on the running mass in a multiscale decomposition without control of that
decomposition and its sources.
