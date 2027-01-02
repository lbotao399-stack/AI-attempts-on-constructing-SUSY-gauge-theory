# Triality on compact observations and the 729 external classes

OpenAI Codex, 2027-01-01. D11. For the analogue see
[compact surfaces](../../research/overlap_adjoint_20261205/overlap_joint_covariance_surface_dec27.md)
and [external anchors](../../research/overlap_d11_nonexact_center_flux_20261226/anchors.md).
Use [flux §§1, 5–6](flux.md) on the collar of [finite](finite.md).
The vacuum always has periodic fundamental links, all four AP signs,
$B=0$, $\theta=0$. Couplings are those of [common](common.md).

## 1. Linked observations

Let $S$ be an oriented finite cubical three-chain modulo three on
the nested physical grids, supported in a bounded lift. Subdivide
into dual cells with a common positive half-step shift in each
coordinate. Define $\ell(e)$ by oriented intersection on the bond
in increasing coordinate direction, with sign chosen to give the
positive dual cochain. Put $B=\delta\ell$. This is the cochain of
the oriented boundary, with the dual orientation fixed by Stokes.
Replacing $U_e$ by $U'_e=z^{\ell(e)}U_e$ is a Haar bijection with
inverse displacement $-\ell$. It preserves the corrected face,
the entire AP Wilson operator, its overlap and oriented source
coefficients. Thus $Z_{B,m}=Z_{0,m}$ exactly. Use the lift
$z^{-\ell(e)}U'_e$ in all neutral tests, subtractions and auxiliary
draws, including the actual clover faces on the sheet. A raw
fundamental argument on a path $\gamma_a$ reads
\[
              z^{\ell(\gamma_a)} U(\gamma_a).                        \tag{1}
\]
Use the conjugate phase on a conjugate argument and no phase in
the octet. In particular a mixed array of the same raw and lifted
path gets the phase **only** on the raw input. Two compact fillings
differ by a boundary in a containing contractible cubical box,
so the two lifts differ by a center site gauge. Keep the endpoint
frames for open arguments.

Here is why (1) gives a fixed Borel pullback on the actual graphs
of [grids §1](grids.md). Require each limiting named path to miss
$\partial S$ by a positive margin. For closed walks the exponent
is eventually the oriented linking number modulo three. Each tick
and connector of the polygonal approximation can be straightened
inside its vanishing tube with common endpoints at repeated
occurrences. Grid segments move by endpoint interpolation and
a one-layer tie interval contracts. The displaced boundary moves
by at most $2a$. Thus the closed intersection is unchanged by
the chain boundary formula, including retraced walks. At an
open endpoint choose a nearby point with all coordinates off
the finite set of face levels, in a small box disjoint from
$\partial S$. Join by axial runs in fixed order. Intersection
with a three-face is determined by straddling its normal level
with the appropriate orientation and lying inside its three
transverse intervals. Every level has been shifted by $a/2$.
Strict comparisons stabilize. At equality the endpoint is at
an eventual fixed integer offset in lattice units by the two
rounding layers and common selection of whole §2. A comparison
with a half-integer is therefore fixed too. The two moved
endpoints can be joined by a return path with all fixed
coordinates off the face levels. Closing the walk and subtracting
these connector intersections proves stabilization on open paths.

Apply (1) before either limit of whole (3). The supremum and
variation costs are unchanged. Include positive-width stencils
on this graph if read raw, and keep shrinking local readings
neutral. Subdivision, reversal and superposition of sheets give
respectively addition, negation and addition of exponents.
For transported graphs move the chain as well and retain the
endpoint convention. A simple rectangle going through the
interior of a three-box once and returning outside it gives
$X=\operatorname{tr}_{3} W$ with $W$ Haar by grids §1. Therefore
$\mathbb E X=0$, $\mathbb E|X|^2=1$ by irreducibility, and
$\mathbb E|X-zX|^2=3$ in the coupled graph law. This is a
nontrivial action even though the separate Haar laws coincide.
It concerns the joint graph functions before reflection quotient.

## 2. Periods and chiralities

Cellular cohomology of the product of four circles over
$\mathbf F_3$ has a basis of six degree-two classes. The products
of pairs of outgoing cut cochains give explicit duals to the six
periods $b_{ij}$. They are supported on double wraps. Closure makes
the period independent of the transverse coordinates by summing
over the intervening prism. Any bounded lifted support has all
six periods zero on large sides by choosing the coordinate tori
outside the support. Dual contraction in a containing box gives
a compact filling there. Conversely no nonzero period can stay
in a bounded lift. A closed change of bonds still has four
periods. Taking it on one cut multiplies a product of fundamental
traces by $z$ to the total oriented winding number, with conjugate
traces counted negatively. Thus the undivided integral against
unchanged adjoint data vanishes for nonzero total triality on
any cut. We use no independence assertion for a distant sheet.

Write $r\in\{-1,0,1\}$ for the centered representative of $q(b)$,
$h=|r|$, $k_\pm=\dim\ker D|_{\Gamma=\pm1}/2$ on a given field.
These are integers by the quaternionic structure. Then
\[
 k_+-k_-\equiv r\pmod3,\qquad
 p_m^\natural=m^{-h}\operatorname{Pf}(CD_m)\quad(m>0),\qquad
 p_0^\natural=[m^h]\operatorname{Pf}(CD_m).
\]
The factor on the right at $m>0$ has a polynomial continuation.
Indeed by finite §3 its value is the square root of the product of
the singular values of $D_m$ after skipping the first $2h$ in
increasing order, for $0\le m\le1$. The vacuum starts in degree
$k_++k_-\ge h$. **Its parity need not be $h$.** On the support
of $p_0^\natural$ the kernel has precisely $2h$ coordinates, of
chirality $r$ when $h=1$. Pair the three electric periods with
the signed three complementary magnetic periods. The zero electric
vector gives 27 zero residues, each other vector gives nine of
each residue. Thus 261 classes allow the constant term and 234
of each orientation require at least the linear term. The
centered source rotation by $\pi/3$ gives $z^r$ even on strata
of higher nullity.

## 3. A rank-three reference of minimal nullity

For every nonzero $b$ take an even coordinate permutation putting
a nonzero pivot in position 12. Use integer lifts
$a=b_{12}=\pm1$, $b'=b_{13},c=b_{14},d'=b_{23},e=b_{24}$
of magnitude at most one. Set
\[
 M=(a\,dx_1-d'\,dx_3-e\,dx_4)\wedge
     (dx_2+a b'\,dx_3+a c\,dx_4),\qquad
 N=a r\,dx_3\wedge dx_4 .
\]
Then $M+N$ lifts $b$, since its Pfaffian is $r$ and the missing
coefficient is fixed modulo three by this equation. $M,N$ are
simple and $\operatorname{Pf}(M-N)=-r$. For $b=0$ use two
zero forms. Take the direct sum of lines with flux $M,N,0$.
For either integral form $F$ and a constant real vector $\xi$,
at a lattice site $0\le x_\nu<n=d_{\rm phys}/a_{\rm lat}$ put
\[
 \phi_\nu^F(x)=2\pi n^{-2}\sum_{\mu<\nu}F_{\mu\nu}x_\mu+
 \xi_\nu/n-\mathbf1_{x_\nu=n-1}2\pi n^{-1}
                             \sum_{\rho>\nu}F_{\nu\rho}x_\rho .
\]
These are sampled smooth unitary transports with seam transitions
on the unit torus. Use the three diagonal exponentials with phases
$\phi^M,\phi^N,0$, independently choosing the first two flat
vectors. Multiply by $\exp[-i(\phi^M+\phi^N)/3]$ on each link.
The forward curl of each phase is $2\pi F_{\mu\nu}$ times
$n^{-2}$ minus the double-wrap indicator times $2\pi F_{\mu\nu}$,
so the SU(3) reference $Q$ has precisely the required double-wrap
correction. Its corrected faces have chord $O(n^{-2})$ and
its nonwrap links have chord $O(n^{-1})$.

The adjoint consists of two neutral AP lines and the six lines
of flux $\pm M,\pm N,\pm(M-N)$. In a real orthogonal frame
put each constant curvature into two skew blocks $if$.
For skew derivatives $X,Y$ on the block the positive Dirac
square contains $-X^2-Y^2-if\gamma_X\gamma_Y$.
The first two terms sum to at least $|f|$ by squaring
$X\pm iY$. When both blocks are nonzero a zero requires both
spin eigenvalues fixed, hence a single chirality, unchanged
by reversing both signs. By flux §5 the index per such line
is $-\operatorname{Pf}(F)$, thus precisely $r$ for each of the
last pair when $r\ne0$. For a degenerate block choose a
primitive integral null vector in the kernel of its curvature.
A zero must be covariantly constant along it. Holonomy on
that circle is independent of base point by zero contraction
of curvature. Choose the two flat vectors outside the finite
union of proper phase conditions giving trivial combined
holonomy on these root lines. The Cartan lines already have
the all-AP gap. This proves continuum nullity $2h$.

## 4. Uniform lattice comparison

For $n$ sufficiently large, with $V=n^4$,
\[
 \dim\ker D(Q)=2h,\quad \sigma_{2h+1}\ge c/n,\quad
       \#\{j>2h:\sigma_j\le t\}\le C V t^4 .                        \tag{2}
\]
To prove this put $S=|X|$, $T=|X^*|$ for the Wilson matrix of
finite §2. Both are at least $1-C/n^2$ by the corrected faces
and at most seven. The polar identity
$4DSD^*=S+T+X+X^*$ thus gives
$\sum A_\mu\le14D^*D+C/n^2$ by normality. If along a subsequence
$n\sigma_{2h+1}\to0$, take the first $2h+1$ orthonormal right
singular vectors. The unscaled covariant differences cost $C/n$
in counting two-norm. In fixed smooth charts localize by a
partition and extend $n^2$ times the vectors by piecewise
constants. Their physical differences are bounded in $L^2$
since transitions of a step and changes of cutoff in those
frames cost $C/n$. Multilinear interpolation is bounded in
$H^1$ and differs in $L^2$ by $O(1/n)$ by integrating the
edge differences on each cube. Compactness on finitely many
charts gives strong limits with the same orthonormality. On
a smooth test sampled with factor $n^{-2}$, $X$ acts by
$-1+\not\nabla/n+O(n^{-2})$ and $X^*$ by the opposite derivative.
Hence $S^2-1$ costs $O(n^{-2})$ on that test, and the gap gives
the same for $S^{-1}-1$, also for $T$. Thus $2nD^*$ converges
there to $-\not\nabla$. Duality puts all the limits in the
continuum kernel, contradicting §3. Flux supplies at least
$2h$ exact zeros.

For $t\ge c/n$ apply min–max to the Laplacian bound above.
The diagonal heat trace for $\sum A_\mu$ at time $u$ is bounded
by $32(n^{-1}+\sqrt{\pi/(8u)})^4$. Indeed expand the exponential
in unitary paths and dominate each by the scalar periodic path.
The periodic momentum sum uses $1-\cos(2\pi k/n)\ge8k^2/n^2$
on the centered interval. Take $u=(t^2+n^{-2})^{-1}$ to prove
(2). Constants are uniform since the list is finite. By the gap
in (2), the flux constraint and continuity in an open link
neighbourhood one obtains $Z^\natural_{B,0}=\int p_0^\natural
d\mu_B>0$ at each sufficiently fine cutoff. Here $d\mu_B$ is
the original corrected weight with product Haar. The physical
denominator remains $Z_{0,0}$.
