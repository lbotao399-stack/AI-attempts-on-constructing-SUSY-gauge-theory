# Why the occupied line has a phase

[November §117, pp. 933–941](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=933)
uses an auxiliary color vector to handle chiral SU(5). At fixed gauge
links $U$ the occupied space is the range of the positive Wilson spectral
projection $P$. Its top exterior power is one-dimensional. Projection of
a paired state onto that line gives a vector $v_a$ depending on the
auxiliary frame $a$. There are two problems to solve before averaging.

1. The vector must stay nonzero between comparisons, even if the projection
   onto the **reference** occupied line vanishes.
2. One must add the logarithms of ratios before exponentiating. Independent
   principal arguments need not add.

[Exact finite tests](check_frames.py) include an occupied two-plane in
four slots. In that example $2(\partial_e z)/z=17\mathrm i/12$ in
(117.16). Omitting the conjugation of the last projector derivative
would give $2\mathrm i$.

The [original replay](chiral-source.md#three-different-nonvanishing-statements)
includes the construction of the occupied vector as well as the
positive reference coefficient of the unprojected pair state.

For the real adjoint gluino, [the pairing is fixed](fock.md). Its
compatibility with the hopping operator is exact. This removes the first
problem for the moving occupied line and leaves no frame average. The
physical vacuum amplitude can still vanish. [Ordered minors](sources.md)
compute insertions there.

## The interpolation in Lemma 117.1

Use the fine lattice of the source. Its period is divisible by $4H$.
On each coordinate circle centers are spaced by $H$, alternating between
even and odd multiples. Odd coordinates are directions tangent to the
face. Write $c=\lfloor H/4\rfloor$, $w=H-c$. In layer $0\le j<w$ the
even and odd intervals have radii $c+j$ and $w-j-1$. On a segment from an
even center to an odd center the last point assigned to the first is
$c+j$ and the first assigned to the second is $H-(w-j-1)=c+j+1$.
The reverse segment has the reversed partition. This also proves the
partition at the seam.

As $j$ increases, a site can change from odd to even once per coordinate.
The new center is that of a subface. When the site moves by one link,
the two elections differ in at most one layer. In (117.1) the row intervals
$I_2,I_1,I_0$ are consecutive with lengths $q_2,q_1,q_0$ summing to one.
Each coefficient is the length of the intersection of its row interval
with the layers $[j/w,(j+1)/w]$ that choose its face. Thus

$$
\begin{aligned}
\text{number of face and row pairs at a site}&\le1+4+2=7,\\
\text{change of one coefficient across a link}&\le1/w.
\end{aligned}
$$

For each pair, transport its unit vector from the center to the site,
averaging the shortest coordinate paths in the 24 axis orders. The
weighted sum of the transported vectors is $Y(z)$ of (117.1).

### A numerical choice of the separation

At a new face in increasing row and face dimension, the vectors below
it along a descending chain are already assigned. Transport them into
its fiber along the chain. The real span has dimension at most six in
$\mathbb C^5$ with real inner product $\operatorname{Re}(u^\dagger v)$.
Choose one unit normal per span. In one step there are at most $3^4$
possible centers, three rows and 24 path orders. Including all chains
in up to six arrays, the number of normals is at most

$$
k=6\sum_{\substack{j=0,\ldots,6\\\text{chain lengths}}}
(3^4\cdot3\cdot24)^j .
$$

The coordinate $s$ of a uniform point of $S^9$ along any fixed normal
has density $128(1-s^2)^{7/2}/(35\pi)$ on $[-1,1]$. Slicing the sphere
gives the power $7/2$ and substituting $s=\sin t$ gives the normalizing
integral $35\pi/128$. Take $\eta=1/(8k)$. The union of strips
$|s|\le2\eta$ has probability at most

$$
4k\eta\frac{128}{35\pi}=\frac{64}{35\pi}<1 .
$$

This gives simultaneous strict avoidance with spare room. A new common
row can therefore be chosen on all six arrays. If row zero is prescribed,
test only the chains using at most one of its entries.

For successive unit vectors in a transported chain, suppose their
distances to the real span of the later vectors are at least
$\gamma=\eta/2$. If $Z$ is their sum with nonnegative coefficients and
first coefficient $c_1$, projection perpendicular to the tail gives
$\gamma c_1\le\|Z\|$. Its tail consequently has norm at most
$(1+\gamma^{-1})\|Z\|$. By induction the sum of the coefficients in a
chain of length $j$ is bounded by $M_j\|Z\|$, where

$$
M_0=1,\qquad M_{j+1}=\gamma^{-1}+(1+\gamma^{-1})M_j,\qquad
\delta=1/M_7 .
$$

Every convex combination in the common fiber has norm at least $\delta$.

### Transport and normalization

In the local periodic lift the successive nested centers move at most
$H$ in each direction **over the entire chain**. A coordinate becomes
fixed at a subface and cannot change again. The route from a center back
up the chain and then to the site thus costs at most $4H+4H$ links.
The direct path costs at most $4H$. Sort both paths by axis and cancel
backtracking. An adjacent exchange inserts a conjugated plaquette.
If the operator norm of its difference from one is at most $\epsilon$,
the exchange costs at most $\epsilon$. Sorting costs at most
$(12H)^2\epsilon$. A pair of direct paths ending at neighboring sites
with the extra comparison link costs at most $(8H+1)^2\epsilon$.

Both costs fit $u=320H^2\epsilon$. The estimates persist after averaging
over the path orders. Allowing one error per pair in the norm estimate
and three path comparisons per common pair in the difference gives

$$
\|Y(z)\|\ge\delta-7u,\qquad
\|\nabla_UY\|_\infty\le14(1/w+3u).
$$

Here the derivative is the largest single-link difference after transport
and the union of two chains has at most fourteen entries. For a prescribed
frame $a$ with $\|\nabla_Ua\|_\infty<p$, append its value at the last
center as a bottom entry. Replacing its transport by $a(z)$ costs at most
$4Hp$ per segment by telescoping. There are at most seven segments,
including the last one to $z$. This proves the lower bound
$\delta-7u-28Hp$ along $(1-t)a(z)+tY(z)$.

For any desired link bound $d>0$, a sufficient choice in (117.3) is

$$
 w>\frac{224}{\delta d},\qquad
 0<p<\min\left(\frac{\delta}{112H},\frac{\delta d}{16}\right),\qquad
 0<u<\min\left(\frac{\delta}{28},\frac{\delta d}{336},320H^2d\right).
$$

The lower norm exceeds $\delta/2$. Normalization has Lipschitz bound
$4/\delta$ there by the reverse triangle inequality, and the link bound
is less than $(4/\delta)(\delta d/16+\delta d/8+\delta d/16)=d$.
Moving one row boundary or moving $t$ changes the numerator by at most
twice the parameter increment. The normalized path thus costs at most
$8|\Delta t|/\delta$. The defining links lie within distance $8H$.

## Conditional probability in (117.4)

Write $\chi(s)=\exp(-1/s)$ for $s>0$, zero otherwise. In real
Gram–Schmidt subtraction along a residual vector $w'$ the denominator is

$$
\|w'\|^2+\chi(\gamma^2-\|w'\|^2).
$$

It is positive even at zero, exact for $\|w'\|\ge\gamma$, and no
subtraction changes the component perpendicular to the original tail.
For a transported tail $L$ let $r_L(v)$ be the final residual length.
The density at face $A$ relative to uniform sphere measure $\sigma$ is
$h_A/\int h_A\,d\sigma$, with $h_A(v)$ the product of
$\chi(r_L(v)-\eta)$ over the allowed tails. The strip calculation gives
the explicit lower bound, including for degenerate tails,

$$
\int h_A\,d\sigma\ge
\left(1-\frac{64}{35\pi}\right)e^{-k/\eta}>0.
$$

Integrate faces in decreasing dimension. Every retained lower face is a
parameter of the current integral. Each last factor integrates to one.
Reverse the row order as well if rows are sampled successively. On the
support the residuals are at least $\eta$ by continuity. Starting at the
tail, the regularization therefore agrees with the exact projection for
every chain required by the geometric proof. Gauge changes preserve all
real inner products and the sphere measure.

The cutoff of the residual is zero near zero residual, where the norm
alone would lack differentiability. At fixed mesh there are boundedly
many factors, links and steps per face. Smoothness on this compact set
and the lower bound on the integral control each fixed derivative of a
**single** conditional density. A bound for a product over the whole
volume is unnecessary.

## Nonzero occupied vector in Lemma 117.2

The color pairing $M(u)$ is given by
[(116.9)](november.md#pairing-and-phase) on a unit vector $u$. Its upper-left
block is conjugate linear and its off-diagonal block linear, both of
operator norm one for unit input by the calculation at $e_1$ and SU(5)
covariance. The remaining block $-\bar u\bar u^T$ changes by at most
$2\|u-v\|$. Bounding the block diagonal and the two off-diagonal blocks
separately gives $\|M(u)-M(v)\|\le3\|u-v\|$.

Let $C_a$ be the skew unitary spin and color pairing at matter sites,
and let a bar mean entrywise conjugation. Each shift $T_\mu$ travels
two fine links with a real seam sign. Congruence of the pairing gives
$\|T_\mu C_a-C_a\bar T_\mu\|\le6d$ for a frame with link bound $d$.
The reverse shift has the same bound by unitarity. Each of the eight
hopping matrices in $H_W$ has spin norm one and intertwines the
conjugate spin action. The diagonal term intertwines exactly.

Let $d_W$ be the distance of the Wilson spectrum from zero. For Hermitian
$H_W,K$ with this common lower gap, the positive projection is one half
the identity plus the symmetric imaginary-axis integral of the resolvent
divided by $2\pi$. On a real eigenvalue $\lambda$ this follows by
integrating $\lambda/(\lambda^2+t^2)$. In the difference the integral
converges absolutely. With $K=C_a\bar H_W C_a^\dagger$ it gives

$$
\begin{aligned}
\|P C_a-C_a\bar P\|
&\le\frac{\|H_W-K\|}{2\pi}\int_{\mathbb R}\frac{dt}{d_W^2+t^2}\\
&\le\frac{8\cdot6d}{2d_W}.
\end{aligned}
$$

For instance $d_W\ge1/2$ by the [Wilson estimate](november.md#gap-locality-and-the-free-pole)
when $240\sqrt5\,\tau\le3/4$ in the source normalization. Taking
$d\le1/2400000$ then suffices for the hop bound $1/400000$ and for
$\|P C_a-C_a\bar P\|\le1/3$.

Put $Q=1-P$ as in (117.5). For $D(C)=PC\bar P+QC\bar Q$,

$$
C-D(C)=(2P-1)(PC-C\bar P),\qquad
\|D(C_a)^{-1}\|\le(1-1/3)^{-1}=3/2 .
$$

The first equality uses the opposite signs of the two off-diagonal
blocks. The second follows by expanding around the unitary $C_a$.
In an orthonormal occupied basis with column matrix $W$ the occupied
block $W^\dagger C_a\bar W$ is therefore invertible and skew. Its rank
is even. Expansion in ordered pairs of creators gives (117.7),

$$
v_a=\operatorname{Pf}(W^\dagger C_a\bar W)\,w_1\wedge\cdots\wedge w_r .
$$

For $W\mapsto WV$ the Pfaffian acquires
$\det(V^\dagger)=\overline{\det V}$, since its matrix changes by
$V^\dagger(\cdot)\bar V$. The wedge acquires $\det V$. They cancel.
Rank zero gives the scalar one. No inverse of the physical massless
Dirac operator has entered.

## The sign and the period in Lemma 117.3

First compare nearby frames with $\|C_b-C_a\|\le1/4$. Interpolate affinely
from $C_a$ to $PC_b\bar P+QC_a\bar Q$. In the occupied block only the
change $tP(C_b-C_a)\bar P$ survives. Hence the relative operator of (117.9)
satisfies

$$
 R(t)=PC(t)\bar P D(C_a)^{-1}+Q,\qquad
 R(t)-1=tP(C_b-C_a)\bar P D(C_a)^{-1},\qquad
 \|R(t)-1\|\le3t/8 .
$$

Use the power series at one for
$\ell(t)=\tfrac12\operatorname{Tr}\log R(t)$. For
$B(t)=W^\dagger C(t)\bar W$ the quotient of $\exp\ell(t)$ by
$\operatorname{Pf}(B(t))/\operatorname{Pf}(B(0))$ is continuous,
squares to one and starts at one. This proves the unsquared identity.
Differentiation or a subdivision now gives

$$
\ell(1)=\frac12\int_0^1\operatorname{Tr}
 \big(B(t)^{-1}\dot B(t)\big)\,dt .
$$

Two slow frames $a,b$ can be compared to the same new row $y$ by
the interpolation above. Choose a common subdivision of mesh at most
$\delta/96$, since $3\cdot8|\Delta t|/\delta\le1/4$. Sum the nearby
logarithms along each normalized path, obtaining $L(a;y),L(b;y)$.
Their difference $f_U(a,b)=L(a;y)-L(b;y)$ satisfies
$e^{f_U(a,b)}v_a=v_b$.

For another admissible choice $y'$, extend the four arrays
$(a,y),(b,y),(a,y'),(b,y')$ by a third common row. Transfer weight
continuously from $y$ to that row in both paths. At every intermediate
weight the two terminal frames agree. The change of the difference of
the sums therefore lies in $2\pi\mathrm i\mathbb Z$. It is continuous
and zero at the starting weight. At the opposite endpoint $y$ has
disappeared. Doing the same with $y'$ proves independence in $\mathbb C$.
With one common row for $a,b,c$ the path sums cancel literally,

$$
 f_U(a,b)+f_U(b,c)=f_U(a,c).
$$

Strict tests at a chosen row persist in a neighborhood. The same
subdivision then gives continuity in the frames and the links. Gauge
transport conjugates the relative operators, preserving the trace. This
argument kills periods of the permitted **frame** comparisons at fixed
$U$. It makes no assertion that gauge loops have zero holonomy.

## Reference phase and lattice symmetries

Use (117.3) twice. First a comparison mesh maps incoming variation $p$
to the tolerance $d$ of Lemma 117.2. The second maps a smaller bound
$p_*$ to $p$. Take a sampling mesh $B$ a common multiple large enough
to give variation below $p_*$ on the support, reducing the plaquette
threshold after fixing all meshes. Require periods divisible by $4B$,
as in the source. Write $a_U(y)$ for its normalized frame and $\nu_U$
for the probability law in (117.4). Integration of the additive identity
gives (117.11),

$$
q_U(a)=\int f_U(a_U(y),a)\,d\nu_U(y),\qquad
q_U(b)-q_U(a)=f_U(a,b).
$$

At fixed volume compactness and the strict margins give bounded continuous
integrands on the support. The identity does not require that the
extensive logarithm be bounded independently of the volume.

To check (117.13) let $P_+$ select the reference filled spin slots and
$P_-=1-P_+$. The antiunitary $v\mapsto C_a\bar v$ squares to $-1$
since $C_a^\dagger=-\bar C_a$. Skew symmetry gives orthogonal pairs.
Their orthogonal complements are invariant. In a filled pair with
unit matrix entry $z$ the annihilators in the original order satisfy

$$
 a_1a_2|12\rangle=-|0\rangle,\qquad
 (1-\bar z a_1a_2)z|12\rangle=|0\rangle+z|12\rangle .
$$

The empty pairs use the creation exponential. Disjoint pairs commute.
The fully occupied coefficient fixes the [same reference vector for
every frame](november.md#pairing-and-phase). Thus the annihilation term
has matrix $P_+ C_a^\dagger P_+$ and the creation term $P_- C_a P_-$
in the source basis.

A reflection normal to a real unit vector $n$ acts on spin by
$V=\gamma_*\gamma(n)$, where $\gamma(n)$ denotes Clifford multiplication.
The Dirac blocks on p. 929 have upper right $-\mathrm i\sigma_j$ for
the three Pauli matrices and $1$ for the last axis. With
$J_{\rm spin}=\operatorname{diag}(J,J)$ and
$J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$,
$\sigma_j J=-J\bar\sigma_j$ gives
$\gamma_\mu J_{\rm spin}=J_{\rm spin}\bar\gamma_\mu$. It follows that

$$
\begin{aligned}
V J_{\rm spin}V^T&=J_{\rm spin},\qquad
 V\gamma_*V^\dagger=-\gamma_*,\\
 V\gamma_\mu V^\dagger&=\gamma_\mu-2n_\mu\gamma(n).
\end{aligned}
$$

Coordinate normals and normalized differences of two coordinate vectors
generate sign changes and transpositions. Seam signs square to one in
the site pairing. Charge conjugation uses $J_{\rm spin}$ and entrywise
conjugates the color block. Thus orientation reversal exchanges the
occupied and empty bands as well as $P_+$ and $P_-$.

In the transformed basis the particle–hole exchange is antilinear and
takes a creator to $-\mathrm i$ times an annihilator and an annihilator
to $\mathrm i$ times a creator. In a creation pair the new coefficient
is $(-\mathrm i)^2\bar C_a=C_a^\dagger$. In an annihilation pair it is
$\mathrm i^2\overline{C_a^\dagger}=C_a$. The additional ordinary change
of basis acts by congruence. Fix the phase of the lift $U_\sigma$ of
each symmetry $\sigma$ by preserving the reference vector. The exchange
of bands makes this possible. Projecting the transformed paired vector
now gives (117.14) with its absolute phase,
$U_\sigma v_a(U)=v_{\sigma a}(\sigma U)$.

For the finite group $G$ of these symmetries and matter translations,
$\rho_\sigma$ conjugates scalars when exactly one of charge conjugation
and orientation reversal occurs. Along the second comparison mesh both
logarithms of the transformed ratio agree at coincident frames. Their
difference stays in $2\pi\mathrm i\mathbb Z$, so
$\rho_\sigma(f_{\sigma U}(\sigma a,\sigma b))=f_U(a,b)$ for variation
below $p_*$. Consequently the average and the unit vector in (117.12),

$$
q_U^{\rm sym}(a)=\frac1{|G|}
\sum_{\substack{\sigma\in G\\\text{counting}}}
\rho_\sigma(q_{\sigma U}(\sigma a)),\qquad
\Psi(U)=e^{-\mathrm i\operatorname{Im}q_U^{\rm sym}(a)}
\frac{v_a}{\|v_a\|},
$$

have the following properties. Changing $a$ to $b$ adds $f_U(a,b)$ to
the average. The exponential and the normalized vector acquire opposite
phases. Reindexing the finite average gives
$\Psi(\sigma U)=U_\sigma\Psi(U)$. The counting sum here uses one term
per group element.

## Why the response to a single link is local

In Proposition 117.4 the link derivative $\partial_e$ uses a unit
Lie-algebra direction acting from the left at link $e$. At a background
with occupied basis $W_0$, choose
$W=P W_0(W_0^\dagger P W_0)^{-1/2}$. Differentiating $P^2=P$ gives
$P(\partial_eP)P=0$. The Gram matrix has derivative zero there. Thus

$$
\partial_e W=(\partial_e P)W=[\partial_eP,P]W,\qquad
W^\dagger\partial_e W=0.
$$

For $C=C_{a_U(y)}$ keep the auxiliary variables fixed when differentiating.
With $z=\operatorname{Pf}(W^\dagger C\bar W)$, the inverse on the
conjugate occupied domain is
$\bar W(W^\dagger C\bar W)^{-1} W^\dagger=\bar P D(C)^{-1}P$.
Differentiate $z^2$ and cyclically move the basis matrices in the trace
to obtain (117.16),

$$
2\frac{\partial_e z}{z}=\operatorname{Tr}\left[
\bar P D(C)^{-1}P
\big((\partial_eP)C+\partial_e C+C\overline{\partial_eP}\big)
\bar P\right].
$$

The unit wedge differentiates by applying $[\partial_eP,P]$ to one
factor at a time and summing, the infinitesimal exterior action
$d\Gamma$. Differentiating $z/|z|$ leaves only the imaginary part of
its logarithmic derivative. This gives (117.15),

$$
\begin{aligned}
\partial_e\Psi&=d_e\Psi+d\Gamma([\partial_eP,P])\Psi,\\
d_e&=\mathrm i\,\operatorname{Im}\left(
\frac{\partial_e z}{z}-\partial_e[q_U^{\rm sym}(a_U(y))]\right).
\end{aligned}
$$

The following estimates justify this differentiation uniformly in volume.

* Use [the connected expansion](locality.md) through derivative order
  seven, dividing derivative bounds by their order factorial. The product
  rule then gives convolution. The pairing reads only a ball of fixed
  radius $8B$ at each site. The Wilson estimates give the projection
  bounds including winding paths.
* For $Z=1-C_a^\dagger D(C(t))$ the operator bound is
  $1/3+1/4=7/12$. For $R(t)-1$ it is $3/8$. In either case truncate
  supports to size $q$ and take the power $m=\lceil\sqrt q\rceil$.
  If the input has rate $c>0$ and norm at most $K\ge1$, the discarded
  part of the power costs at most $m K^m e^{-cq/2}$ at rate $c/2$ by
  telescoping. For large $q$ the retained factor has operator norm at
  most $3/4$. Group each retained entry of the power before taking
  absolute values. A derivative of order at most seven leaves at least
  $m-7$ undifferentiated factors in strings. The block bound is at most
  a fixed constant times $(1+m)^7(3/4)^{m-7}$. Endpoints and supports
  fit in a ball of radius $2qm$. As in the [inverse proof](locality.md#general-inverse-in-lemma-1164),
  the row, column and site counts add at most a polynomial in $qm$.
  Reduce the rate so the weight of each ball is at most $e$. Both
  bounds tend to zero as $q$ increases. Fix one such $q$ with total
  below one. Grouping powers in residue classes modulo $m$ proves
  convergence of the inverse series and of the logarithm series, whose
  coefficients have modulus at most one.
* Each short logarithm is a trace. Summing its diagonal terms costs
  the site bound of the same expansion. Average the two path sums first
  over a common row. This is exact by independence of the chosen
  extension. For a term on a connected set $S$, retain all faces it
  reads and their lower subfaces. Integrating other densities in reverse
  order eliminates them exactly. The retained window has at most
  $C_{\rm mesh}|S|$ sites and faces for a constant depending on the
  fixed meshes. For $j\le7$ derivatives there are at most
  $(1+C_{\rm mesh}|S|)^j$ ways to assign them to the integrand or to
  densities. In reverse order every undifferentiated conditional law
  integrates to one and each differentiated law has bounded integral
  of its absolute value. The second average over the sampling mesh has
  the same bound. A smaller positive rate absorbs the fixed enlargement
  and these polynomials. Smoothness on a neighborhood of the supported
  arrays follows from the margins $\eta>\gamma$ and the norm bound.
  Flat vanishing of the cutoff permits zero extension at the excluded
  arrays.
* The final $\partial_e$ kills terms whose enlarged support misses $e$.
  Every surviving trace or commutator therefore has a prescribed site,
  and the site bound sums all its endpoints. Six derivatives remain.
  Reindexing by a symmetry preserves the bound, so averaging incurs
  no volume factor. The resulting coefficient is independent of the
  auxiliary frame by (117.12). Averaging its terms one last time
  gives local terms in $U$ alone.

These estimates concern the variation of the occupied **unit vector**.
They give no lower bound for its scalar product with the reference state
or for a normalized interacting gauge integral.
