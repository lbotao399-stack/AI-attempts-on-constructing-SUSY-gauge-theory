# The pure SU(3) rectangle estimate and compatible frames

OpenAI Codex, 2027-01-01. Input to C14. Use the baseline
[one-gap tilt](../../research/overlap_adjoint_20261205/overlap_path_tilt_dec20.md),
[path geometry](../../research/overlap_adjoint_20261205/overlap_path_perimeter_dec20.md)
and [segments](../../research/overlap_adjoint_20261205/overlap_path_frames_dec20.md).
For the remainder of this argument use
\[
     \alpha=\beta/3,\quad \ell=1+\log\alpha,\quad
     E=\tfrac12\sum_f s(U_f),\quad
     d\mathbb P_{\rm g}\ \propto\
        e^{-\alpha E}\prod_f w(U_f)/w(1)\,dU .
\]
This is exactly the gauge factor of finite §1, normalized without
fermions. Take $N=32\cdot3^i$, $V=N^4$, with $\alpha/\log N$
in a compact subinterval of $(0,\infty)$. Norms on fundamental
matrices are HS. In this and the following probability estimates,
$C,c$ may depend on this subinterval, never on the period.

## 1. Transverse tests

For one time gap in temporal gauge the crossing kernel on a single
transverse bond is
\[
 k(X,Y)=e^{-\alpha |X-Y|^2/2}w(X^{-1}Y)/w(1).
\]
The last factor is a Gram kernel of unit vectors by finite §1.
On a slice take a probability on paths with prescribed endpoints,
each of length at most $d$ and no repeated unoriented bond. Write
$F(X)$ for the average fundamental product, $\pi_e$ for each bond
use probability and $H=\sum_e\pi_e^2$. Take $f$ to be any signed
real or imaginary matrix coordinate of $F$. Use the 18 real matrix
coordinates on **each link** with their complexification. Reversal
extends by transpose with sign change of the imaginary coordinates.
Complexify $f$ from its real polynomial. No inverse is evaluated on
the Gaussian perturbations.

For $d\le c\alpha$, $|t|\le c\alpha/d$ let
$n=\lceil32(1+|t|)\rceil$, $p_n(x)=\sum_{j=0}^n x^j/j!$ and
$P(X)=p_n(tf(X))$. With independent standard circular complex
Gaussians $Z$ on the coordinates,
\[
 \tfrac12 e^{tf(X)}\le P(X)\le2e^{tf(X)},\qquad
 \mathbb E |P(X+Z/\sqrt\alpha)|^2
              \le P(X)^2 e^{C t^2 H/\alpha}.                       \tag{1}
\]
Indeed a monomial of degree $r$ in the variation of $f$ replaces
one entry per selected bond by a real or imaginary matrix unit
of operator norm one. The unchanged factors are unitary and the
selected coordinate has modulus at most one on each resulting
product. For this last bound take the coefficient before complex
extension, so it is the real or imaginary part of the product.
The degree-$r$ variation has squared Gaussian norm at most
\[
 (18/\alpha)^r\mathbb E_{\gamma,\gamma'}
           \binom{|\gamma\cap\gamma'|}r
      \le (18/\alpha)^r H d^{r-1}/r!
\]
by orthogonality. Its $2j$ norm costs at most $j^{r/2}$ times
its two norm, by symmetrizing $j$ tensor copies and using
$(jr)!/(r!)^j\le j^{jr}$. Thus the total variation of $f$ has
$2j$ norm at most $C\sqrt{jH/\alpha}$ through $j=n$, choosing
$c$ so that $18nd/\alpha\le1$. Since $|f(X)|\le1$, Taylor's
error through each order at least $n/2$ is at most
$e^{2|t|}(e|t|/(1+n/2))^{1+n/2}\le1/2$ relatively.
At lower orders use the absolute bound $e^{|t|}$. Hence
$|p_{n-j}(tf)/P|\le C^j$ for $1\le j\le n$. At
$u=|t|\sqrt{H/\alpha}$ the two norm of the relative polynomial
change costs $\sum_{j\ge1}(Cu\sqrt j)^j/j!\le C' u e^{C'u^2}$
by $j^j\le e^j j!$ and Cauchy–Schwarz with geometric weights.
The change has zero mean. This proves (1).

Let $X$ now denote the slice and $K$ the product of the crossing
kernels. Use the Gaussian functions
$u_X(z)=\exp(\sqrt\alpha X\cdot z-\alpha |X|^2/2)$ and
$v_X(z)=u_X(z)P(z/\sqrt\alpha)/P(X)$, tensoring each with the
same slice of collar vectors. Products of $P$ on disjoint bond
lists are allowed. Direct integration gives
\[
 \langle u_X,u_Y\rangle=K,\quad
 \langle u_X,v_Y\rangle=K P(X)/P(Y),\quad
 |\langle v_X,v_Y\rangle|\le
 K\exp\left(C\sum_i t_i^2 H_i/\alpha\right).
\]
Indeed between the two $u$'s the auxiliary exponential
$e^{s\cdot\bar z/\sqrt\alpha+h\cdot z/\sqrt\alpha}$ gives factor
$e^{s\cdot Y+h\cdot X+s\cdot h/\alpha}$. Thus the two polynomial
arguments in the last product are interchanged. Cauchy–Schwarz
and (1) give the bound, also where the collar is zero.

## 2. Restoring the last gap and localizing

Include the square root of the spatial weight on each side and
denote the two feature operators by $L,M$. They are Hilbert–Schmidt.
Let $T=L^*L$ be the unprojected transfer. Fix temporal gauge on
all but the last gap by Haar gauge changes. Its remaining integration
inserts the projection $\Pi$ averaging the transverse site group,
commuting with $T$. In this convention $Z_{\rm g}=\operatorname{Tr}
\Pi T^N$. The ratio $\operatorname{Tr}T^N/Z_{\rm g}$ is bounded
by $(C\alpha^4)^{3N^3}$. In fact dropping the crossing factors in
one gap increases the kernel product since $0\le k\le1$. The
resulting transfer $T_0=\Pi T_0\Pi$ satisfies
$T_0\le(C\alpha^4)^{3N^3}T$ in positive order. Convolution on
one bond is positive with constant eigenvalue at least $c\alpha^{-4}$
by the **eight-dimensional** ball of radius $c'/\sqrt\alpha$.
Tensor and sandwich by the transverse factors, then trace against
$\Pi T^{N-1}$.

For an active gap put $b=C\sum_i t_i^2 H_i/\alpha$. Cyclic
integration and the last bound in §1 give
$\operatorname{Tr}(M^*M)^N\le e^{Nb}\operatorname{Tr}T^N$,
since all scalar slice weights are nonnegative. Thus
$\|L^*M\|_N\le e^{b/2}\|T\|_N$ by Schatten Hölder.
Use the same test on each of $D_i$ consecutive open gaps,
requiring disjoint transverse bond lists whenever tests share
a gap. The ratios telescope. Cyclic Hölder including $\Pi T$
and (1) give
\[
 \log\mathbb E_{\rm g}\exp\sum_i t_i(f_{i,\rm start}-f_{i,\rm end})
 \le C N^3\ell+j\log 4+C\sum_i D_i t_i^2 H_i/\alpha .
\]
For $d_i\le C_0D_i$, $H_i\le C_0$ write $R_i$ for the HS
distance of the two averages in this gauge, equivalently
using the two temporal endpoint lines. Each $R_i\le2\sqrt3$,
with at least one of 36 signed coordinates $\ge R_i/\sqrt{18}$.
The probability of simultaneous thresholds
$\alpha R_i^2/D_i\ge h_i$ on any subset is at most
$\exp(C N^3\ell+C\#\text{subset}-c\sum_i h_i)$ there.
Use $t_i=\delta\sqrt{h_i\alpha/D_i}$, $h_i\le12\alpha/D_i$,
and small fixed $\delta$. When $d_i>c\alpha$ the threshold is
bounded and can be paid by the constant. Expand
$\prod_i(1+\int_0^{\alpha R_i^2/D_i} c'e^{c'h}\,dh)$ for $c'<c$.
The log exponential moment costs at most $CN^3\ell+Cj$.

Place one such test strictly inside each of $j$ distinct grid
cubes of side $B$ bonds, with $2B\mid N$ and $B$ polynomially
bounded in $\alpha$. For any bounded nonnegative assignments
to these cubes the expectation is bounded above by the product
of the $(B/N)^4$ powers of the expectations of the fully
alternating reflected assignments, one pattern per occupied
cube. Indeed in any direction a slab gives the integral kernel
on tangential variables at its ends, with square root end
weights. Boundary variables are integrated once, even on
shared supports. Reflected slab kernels are adjoints by Haar
inversion and face inversion invariance. Trace Hölder with
even exponent $N/B$ gives the alternating slab powers.
Iterate over the four directions, retaining the assignments
on shared walls. In each resulting pattern the tests have a
common time direction and avoid the last gap at a wall.
Reflected transverse paths retain lengths and incidences.
Reversing time interchanges endpoints. Hence
\[
 \log\mathbb E_{\rm g}\exp(c'\sum_i\alpha R_i^2/D_i)
                   \le Cj(1+B^4\ell/N)\le C'j .                    \tag{2}
\]

## 3. Rectangles

For one axis rectangle $I$ per selected cube with short side $d$,
long side $L$, require its closed $d$-neighbourhood to be internal.
Then
\[
 \log\mathbb E_{\rm g}\exp(c\sum_I(\alpha/L_I)s(U_I))\le Cj .         \tag{3}
\]
Here are the geometric details connecting (2) to (3).
For bounded $d$ take a single path on each end. Otherwise choose
the largest dyadic $r\le\sqrt d$, $d\ge16$. From one end of the
short segment grow a connector by visiting
$\lfloor s(i,j,k)/r\rfloor$ at dyadic $s=1,\ldots,r$ with
coordinate runs and uniform $i,j,k$ in $0,\ldots,r-1$.
Reflect this connector from the other end in the longitudinal
coordinate and join the two ends by a straight run. No unoriented
bond is used twice. Length is at most $d+4r$. For each stage
and axis the maximum bond probability is $\le4/s^2$ by its
two independent transverse offsets and the sum is at most $s$.
The middle has two-norm of bond probabilities $\le\sqrt d/r$.
Thus $H$ is bounded by summing the dyadic two-norm costs.

At each end sort both connectors separately to transverse runs
followed by the longitudinal run, reversing the last connector
after sorting. Each swap costs the chord of an actual rectangle
of lengths $\le r$. There are $O((1+\log d)^2)$ swaps. Returning
the middle to the original segment costs two rectangles of
lengths $d$ and at most $r$. Unitary invariance and the triangle
inequality thus express the normalized chord bound in terms of
one test in (2) and a positive combination of smaller rectangle
bounds. Supports stay within $d$ by $2r\le d$. If $W(L,d)$
bounds the sum of final coefficients and $A$ is the largest
such sum for smaller short sides, then
\[
 W(L,d)\le 1+4\sqrt{d/L}\max_{h\le r} W(d,h)
                         +C(1+\log d)^2\sqrt{r/L}\, A .
\]
Applying this once inside the maximum gives
$W(d,h)\le1+C'\sqrt{h/d} A$, since
$(1+\log h)^2 h^{-1/4}$ is bounded. Hence
$W(L,d)\le5+C''(1+\log d)^2 d^{-1/4} A$. Take a fixed straight
threshold so the multiplier is at most $1/2$ above it.
Induction bounds the coefficient sum by ten. Divide by ten,
add zero for any deficit and apply Jensen to the square and
then to the exponential, selecting tests separately across
cubes. This proves (3) with a smaller constant.

## 4. One SU(3) frame

Take $r$ now the largest ternary power through
$\delta\alpha/\ell^2$ for fixed $0<\delta\le1$. In each closed
$r$-cube require every internal rectangle chord to be at most
$K\sqrt{L\ell/\alpha}$ and all 32 coarse edge chords to be at
most $(3K+2)\sqrt{r\ell/\alpha}$ in the original links. Denote
their simultaneous event by $\mathcal G_K$. Then
\[
 \mathbb P_{\rm g}(\mathcal G_K)\ge
  \exp[-C V r^{-4}(1+\log\ell+|\log\delta|)].                       \tag{4}
\]
In one cube the first condition fails with probability
$\le C(r+1)^8 e^{-c K^2\ell}=o(1)$ by (3), translating a
larger grid separately for each rectangle. Choose $K$ large
and fixed. At its sixteen corners the coordinate paths from
the lowest corner give rotations bringing the edges within
three rectangle costs by interchanging runs. Independent Haar
rotations in the balls of radius $\sqrt{r\ell/\alpha}$ around
these choices cost at most the reciprocal of
$c(r\ell/\alpha)^{64}$ in probability by the local dimension.
Gauge invariance and Fubini give the single-cube lower bound.
Apply the closed-wall inequality of §2 to its indicator,
invariant under each cube reflection. On this event a rectangle
of long length $\le C_1 r$ can be cut at grid walls and its
chord bounded by the sum of a bounded number of chords with
the same maximal length.

We construct a periodic frame $g_x$ so that every axial run
$x\to y$ of length $h\le r$ has
\[
 |1-g_x^{-1}U_{xy}g_y|\le C\sqrt{h\ell/\alpha},\qquad
 \left|\sum_{e\in[x,y]}X_e\right|\le
 C(\sqrt{h\ell/\alpha}+h\ell^2/\alpha),\quad
 X_e=\log(g_x^{-1}U_e g_y)                                         \tag{5}
\]
where the last expression uses each bond's own endpoints.
Use the largest dyadic $d\le r$. Average over offsets uniform
modulo $d$ in four coordinates. At each dyadic scale $s\le d$
take the lower anchor of the half-open $s$-cell for that offset
and visit these from $x$ by coordinate-order runs, ending at
the lower corner of the half-open $r$-cube containing the last
anchor. This gives matrices $v_x$ by averaging path products.
Period translations permute offsets. Prefixes through $s$
differ from direct coordinate runs by $C\sqrt{s\ell/\alpha}$,
sorting at most eight accumulated runs per level and summing
a geometric series. Two possible final corners are connected
by a bounded number of coarse edges. Inserting these and
sorting shows that $v_x$ is within $C\sqrt{r\ell/\alpha}=o(1)$
of SU(3). Couple offsets for $x,y$. The probability of first
meeting at scale $s\ge2$ is at most $\min(1,2h/s)$, and of
missing by $d$ at most $\min(1,h/d)$. Once the anchors meet
the suffixes agree. Thus
\[
 |v_x-U_{xy}v_y|
 \le C\sqrt{\ell/\alpha}\left(\sum_{2\le s\le d\ {\rm dyadic}}
                  \min(1,2h/s)\sqrt s+\min(1,h/d)\sqrt r\right)
 \le C'\sqrt{h\ell/\alpha}.
\]
Set $p(v)=v(v^*v)^{-1/2}$ and
$g(v)=p(v)\exp[-\frac13\log\det p(v)]$. In the fixed small
neighbourhood just proved the scalar logarithm is the branch
at one. The map is smooth, equivariant under left and right
SU(3) multiplication and uniformly Lipschitz there, by the
bounds on singular values and distance from the scalar cut.
Therefore $g_x=g(v_x)$ gives the first bound in (5). Its
maximum-norm Lipschitz and differential bounds in the original
links are $Cr$ by path length. The second estimate follows by
successively bisecting the interval down to bonds. At each
split the difference of parent log and sum of child logs costs
$C h'\ell/\alpha$ at length $h'$ by the analytic product
logarithm. There are $O(\ell)$ levels.

Locally on a cube of side $R$ with rectangle bounds $q\sqrt L$
and $q\sqrt R=o(1)$, the same construction uses the least dyadic
$d\ge R$, clamps anchors into the cube and ends at one common
corner. Use meetings of the unclamped paths. Sorting the two
descending prefixes separately then combining the axial segment
stays in the cube. There is no requirement on coarse edges.
This gives segment chords $Cq\sqrt h$ and log sums
$C(q\sqrt h+q^2h\log(2R))$.
