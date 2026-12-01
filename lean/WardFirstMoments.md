# First-moment-preserving truncation of the three-link Ward kernel

**Input and scope.** Use the three-link part $K_N$ of the cubic gluino
variation in [Section 11 of the pinned construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/quartic_compatibility.md#11-norms-of-the-cubic-supersymmetry-variation-on-the-compact-lattice).
Factor out the constant supersymmetry parameter. The input is the
period-uniform bound $\|K_N(n)\|\le C(1+|n|)^{-13}$ in the twelve relative
coordinates, and zero total kernel sum. These statements concern this
homogeneous coefficient, not the complete variation or the Ward identity.
Take odd $N$, shortest signed coordinate representatives, $|n|=|n|_\infty$,
and $1\le R<N/4$. The input bound still holds after changing its constant.

## Finite construction

Define $M_0=\sum_{|n|>R}K_N(n)$ and $M_j=\sum_{|n|>R}n_jK_N(n)$ for
$1\le j\le12$. The replacement kernel is

$$
 K_{N,R}=\mathbf 1_{|n|\le R}K_N
   +M_0\delta_0+\sum_{j=1}^{12}\frac{M_j}{2R}
           (\delta_{R e_j}-\delta_{-R e_j}).
$$

The anchor contributes only to the total mass. Each pair has mass zero
and contributes exactly $M_j$ to its own first moment and zero to all
others. Thus the difference annihilates every affine input in the chosen
relative coordinates. The formulas hold for coefficient tensors componentwise.
The coordinates, not just the residues, enter the moments.

[WardFirstMoments.lean](WardFirstMoments.lean) proves the denominator-free
finite mass, coordinate moments, stencil support, and corrected affine
output identities after multiplying by $2R$. Its scalar integer statement
allows arbitrary dimension and a list of distinct active coordinates;
using each coordinate once tests all first moments. The example checks
two nonzero moments with opposite signs. The four audited theorems
report only propext and Quot.sound in Lean 4.19.0.
The analytic estimates below are separate proofs, not Lean theorems.

## Bounds from absolute decay alone

In twelve dimensions the number of offsets at radius $r\ge1$ is
$(2r+1)^{12}-(2r-1)^{12}\le24(2r+1)^{11}$: cover the shell by its
twenty-four faces. Summing the assumed decay over the omitted shells gives
absolute moments of orders zero, one, and two bounded respectively by
$C/R$, $C[1+\log(N/R)]$, and $CN$. Consequently

$$
 \|K_N-K_{N,R}\|_{\ell^1}\le C\frac{1+\log(N/R)}{R}.
$$

The same estimate bounds the trilinear operator norm from
$\ell^6\times\ell^6\times\ell^6$ to $\ell^2$: translations preserve site
norms and Hölder applies to each product separately. This bound does not
require smooth inputs. If the first tail moments vanish, the constant-only
correction already suffices and has the sharper $C/R$ rate.

**The logarithm cannot in general be dropped using only the source's
absolute decay and zero total mass.** For example, take the scalar odd
kernel $\operatorname{sgn}(n_1)(1+|n|)^{-13}$ on the shortest
representatives. At each omitted radius $r$, the two faces $n_1=\pm r$
alone give a positive first moment of at least $c/r$. For any correction
$A$ supported in $|n|\le R$ with the same first moment,
$R\|A\|_1\ge |\sum_n n_1A(n)|=|M_1|$.
Thus the worst-case absolute correction cost is at least
$c\log(N/R)/R$ for sufficiently large $N/R$. This example has zero
total mass. It is not a lower bound for the actual Ward kernel or
its trilinear operator norm.

**Prescribed smooth inputs.** Write $a=\ell/N$ with fixed physical
period $\ell$. Suppose the three inputs are sampled from periodic fields
with uniformly bounded physical $C^2$ norms in a common frame.
Their tensor product as a function of the twelve translations has an
affine Taylor polynomial in $a n$ and remainder bounded by $C a^2|n|^2$.
Apply the difference kernel to the remainder. The original tail contributes
at most $C a^2N$; the correction contributes at most
$C a^2R[1+\log(N/R)]$. This is $O_\ell(a)$ pointwise, in particular
at $R=\lceil\sqrt N\rceil$, where the physical support shrinks as
$O(\ell/\sqrt N)$. For comparison, bounding the constant-only tail
with only the first absolute moment and a Lipschitz test gives
$O(a[1+\log(N/R)])$ by the same shell count.
Common-frame smoothness is not assumed for generic fluctuating compact
links. No estimate on the full quantum Ward identity, the physical
running-coupling limit, or reflection positivity follows.

## Removing the logarithm for the actual three-link symbol

The size-only example above does not satisfy the full symbol hypotheses of
the source construction. For this three-link component, Sections 7 and 11
supply a periodic symbol $m$, with $m(0)=0$, smooth away from the common
origin and satisfying $\|\partial^\alpha m(\theta)\|\le C_\alpha
|\theta|^{1-|\alpha|}$ there. The lattice kernel is the normalized inverse
discrete transform of the samples of $m$. These hypotheses imply the
uniform signed-moment estimate $\|M_j\|\le C$, for every $j,N,R$ in the
stated range.

Split the punctured frequency neighborhood into smooth dyadic annuli
of size $b$, plus a smooth piece away from zero at $b\asymp1$. For each
piece, its infinite Fourier coefficients $c_b(n)$ satisfy

$$
 \|c_b(n)\|\le C b^{13}(1+b|n|_\infty)^{-14}.
$$

Indeed each derivative of order $k$ of the piece is bounded by $C_k
b^{1-k}$ on support of volume $O(b^{12})$. Use the undifferentiated
bound and integrate by parts fourteen times in a maximal coordinate
of $n$. The differentiated Fourier series converges absolutely.
Its value at zero vanishes because the piece is identically zero
near zero, so $\sum_n n_j c_b(n)=0$ (independently of Fourier sign
convention). For an integer $L\ge1$, the centered box moment is then
bounded both by the absolute sum inside the box and by the absolute
sum outside it:

$$
 \left\|\sum_{|n|_\infty\le L}n_j c_b(n)\right\|
 \le C\min\{(bL)^{13},(bL)^{-1}\}.
$$

For the inside sum use $C b^{13}\sum_{|n|\le L}|n|$; for the outside
sum use $C b^{-1}\sum_{r>L}r^{-2}$. The smooth piece away from zero
obeys the same estimates.

On the periodic lattice retain annuli down to $b\asymp1/N$ and combine
the rest into a low-frequency piece. Exact discrete orthogonality
gives the annular grid kernel as $\sum_{k\in\mathbb Z^{12}}c_b(n+Nk)$;
absolute Fourier summability justifies this sum. For centered
representatives, $|n+Nk|_\infty\ge N|k|_\infty/2$ when $k\ne0$. For
$L\le (N-1)/2$, the contribution of these nonzero images to the
first box moment is at most

$$
 C L^{13} b^{13}(Nb)^{-14}
       \sum_{k\ne0}|k|_\infty^{-14}\le \frac{C'}{Nb}.
$$

The image sum converges in twelve dimensions. Both the image bound
and the two sides of the minimum are summable geometric series over
the retained dyadic scales, uniformly in $N,L$. The remaining frequency
ball has radius $O(1/N)$ and only $O(1)$ grid frequencies. Since
$\|m(\theta)\|\le C|\theta|$, its grid coefficients are $O(N^{-13})$,
giving an absolute box first moment $O(1)$. Thus every centered box
first moment of $K_N$ is bounded uniformly. The signed tail moment
$M_j$ is the difference of the full-box and radius-$R$ moments.

**Consequences.** The affine-exact correction costs $O(R^{-1})$ in
$\ell^1$, including every dipole, just like the omitted absolute mass.
Thus the actual map has $O(R^{-1})$ operator error from
$\ell^6\times\ell^6\times\ell^6$ to $\ell^2$. On the same prescribed
common-frame $C^2$ inputs the constant-only stencil also attains $O_\ell(a)$
pointwise: its signed first moment contracts the linear Taylor coefficient
with size $O(a)$, and the absolute second moment bounds the quadratic
remainder by $O(a^2N)$. Use the affine-exact stencil if exact agreement on
affine inputs is required. The analytic cancellation is not part of the
Lean certificate. It does not extend this result beyond the three-link
map or establish an interacting Ward identity.
