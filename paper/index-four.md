# The adjoint index on tori of every side

[Regulator](regulator.md) · [Axial identity](sources.md#axial-rotation) · [Step 4 in Lean](../formal/overlay/Paper/Step04.lean)

For periodic SU(2) links on the fine torus of side $2N$, use the two-link
hops, signs and half-overlap operator $D$ of the
[regulator](regulator.md). With the trace over sites, spin and adjoint
color, the following implication holds for **every** positive integer $N$.

$$
\max_{\text{fine plaquettes }p}\|U_p-1\|_{\rm op}\le 2^{-30}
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
bounds every matter plaquette in the doublet by $4\cdot2^{-30}=2^{-28}$
in distance from one, and in the adjoint by $2^{-27}$. Both kernels
have $H_W^2\ge(1-30\cdot2^{-27})1$. This bound persists when each
direction has its own constant unit seam phase. The phases cancel
around each square.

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
$B=384$. Impose the antiperiodic condition on the large torus by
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
whose induced face subdivisions agree. Each grid vertex lies in
**120 simplices**. For each of the $4!$ permutations of the axes and
each of the five positions in the corresponding chain of corners,
subtract the steps preceding that position. This recovers the unique
lower corner. No two positions coincide on this torus.

At each grid vertex choose independently a uniform unit vector $p$ in
two copies of the doublet, regarded as a real space of dimension eight.
For each simplex transport its five vectors to the lower corner of its
cube in a fixed coordinate order. These transports are periodic and use
the two-link doublet matrices without spin signs. They are deterministic
orthogonal maps, so the five resulting vectors are independent and uniform.

Call a simplex bad if **some convex combination** of the transported
vectors has norm at most $1/64$. This is a measurable event since the
minimum over the compact set of coefficients is continuous in the vectors.
At least one coefficient is at least $1/5$. Project onto the orthogonal
complement of the real span of the other four vectors. The corresponding vector must have
distance at most $5/64$ from that span.

Condition on the other four and enlarge their span to a four-plane.
For a uniform direction the squared distance to this plane has density
$6t(1-t)$ on $[0,1]$. Indeed split a standard Gaussian into two
four-dimensional blocks. Each squared length has density $s e^{-s/2}/4$
for $s>0$ by radial integration. Changing variables to the total squared
length and the fraction in the orthogonal block leaves a factor $t(1-t)$
whose integral is $1/6$. The union bound over the five positions gives

$$
\Pr(\text{bad simplex})
\le 5\int_0^{(5/64)^2}6t(1-t)\,dt
\le \frac{9375}{64^4}
<\frac1{600}\left(\frac{599}{600}\right)^{599}.
$$

The last comparison is the integer inequality
$9375\cdot600^{600}<599^{599}64^4$.

### A simultaneous choice independent of the volume

Two simplices are neighbors if they are distinct and share a vertex.
There are at most $5(120-1)=595$ neighbors of a simplex. Its bad event
is independent of the **joint** event that any collection of
non-neighbors other than itself is good, since their vertex sets avoid
all five of its vertices.

For a set $S$ of simplices write $p(S)$ for the probability that all
of them are good. Put $c=599/600$. For $i\notin S$ we claim

$$
p(S\cup\{i\})\ge c\,p(S).
$$

Induct on the size of $S$. Delete the neighbors of $i$ in $S$, leaving
$T$. Restore the deleted simplices one at a time. The induction
hypothesis applies at each restoration, so $p(S)\ge c^{599}p(T)$.
This also holds for the empty set, with no restorations. Therefore

$$
\begin{aligned}
p(S)-p(S\cup\{i\})&\le\Pr(T\text{ good and }i\text{ bad})\\
&=p(T)\Pr(i\text{ bad})\le(1-c)c^{599}p(T)\le(1-c)p(S).
\end{aligned}
$$

Starting from $p(\varnothing)=1$ gives probability at least
$c^{24(3N)^4}>0$ of avoiding every bad simplex.
[The Lean proof](../formal/overlay/Paper/Simplex.lean) checks this
finite probability argument and the numerical threshold. The geometric
probability bound and the construction below are written arguments.

### Interpolation on the matter lattice

At a matter site $x$ take the barycentric combination with each contributing
vertex first transported to $x$, in fixed coordinate order. Denote this
unnormalized vector by $v(x)$. On a common face only the face vertices
contribute, and the coordinate paths lie in that face whenever a coordinate
is fixed. On a tie inside a cube the same rule uses the same endpoints
and paths. The result is single valued and periodic.

To read the same combination at the lower corner, follow its ordered
path to $x$ and then the ordered path from $x$ to the vertex. The
matrices transport vectors back to the path origin. Sort the combined
word by coordinate, preserving order on each axis, then cancel
backtracking. Only a step of the second path passing a higher axis
of the first path costs a swap. There are six such ordered pairs of
axes and at most $B^2$ swaps per pair. Each intermediate path stays in
the cube since each one-coordinate projection keeps its original order.
Each swap costs at most $2^{-28}$, including for reversed orientations.
Thus

$$
\|v(x)\|>\tfrac1{64}-6B^2\,2^{-28}=\tfrac{101}{8192}.
$$

A unit lattice edge lies in a closed simplex. Its moving coordinate
cannot cross a fixed integer coordinate in the open edge. The barycentric
coefficients are the successive differences of the ordered coordinates
including $0,B$, divided by $B$. Their total absolute change is $2/B$.
To compare a vertex transport at the two ends, prepend the edge to the
ordered path from its head. Only that one step needs to move, past
at most $3B$ others. With $V_\mu(x)$ the two-link doublet transport
acting on both copies,

$$
\|V_\mu(x)v(x+\hat\mu)-v(x)\|
\le \tfrac2B+3B\,2^{-28}=\tfrac{32795}{6291456}.
$$

For nonzero vectors $u,w$ the identity

$$
\|u-w\|^2=(\|u\|-\|w\|)^2+
\|u\|\|w\|\left\|\frac{u}{\|u\|}-\frac{w}{\|w\|}\right\|^2
$$

gives the unit extension $p(x)=v(x)/\|v(x)\|$ with

$$
\|V_\mu(x)p(x+\hat\mu)-p(x)\|\le\tfrac{32795}{77568}<\tfrac37 .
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
conjugated forward shifts by $3/7$. Taking adjoints gives the same
bound for the reverse shifts. The seam signs are common to both sides.

For each axis write $\Delta$ for the forward shift difference. The
coefficients of the forward and reverse shifts in the Wilson operator
are the negatives of the orthogonal projections
$P_\mp=(1\mp\gamma_\mu)/2$. Both commute with $\Delta$ and
$\Delta^\dagger$ since all transports act trivially on spin. For any
spinor $\psi$,

$$
\begin{aligned}
\|(P_-\Delta+P_+\Delta^\dagger)\psi\|^2
 &=\|\Delta P_-\psi\|^2+\|\Delta^\dagger P_+\psi\|^2\\
 &\le(3/7)^2(\|P_-\psi\|^2+\|P_+\psi\|^2)=(3/7)^2\|\psi\|^2 .
\end{aligned}
$$

Multiplication by $\gamma_5$ is unitary. The two Hermitian kernels
therefore differ by at most $4\cdot3/7=12/7$ in norm. Every point
on their segment lies within $6/7$ of **one** endpoint. Both endpoint
kernels have norm on each unit vector at least
$\sqrt{1-30\cdot2^{-27}}>6/7$. The segment stays invertible.
Equality of positive ranks and additivity over the indicated summands
give the claimed equality on the cover and hence on the original torus.

The argument concerns periodic SU(2) gauge fields with no imposed center
background. [The one-plane twist](twist.md) instead uses two matrix
transports with the same central sign. The periodic result gives an exact
finite selection rule. It supplies no bound
on the running mass in a multiscale decomposition without control of that
decomposition and its sources.
