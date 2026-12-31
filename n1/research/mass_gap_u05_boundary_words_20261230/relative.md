# Controlling insertions relative to a positive sea

The [fixed-lattice estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/71a41639990b9144dbbb217b5c75eb1747f2412e/n1/research/mass_gap_u05_heat_identity_20261230/minors.md) controls an absolute
error. To use a heat time proportional to $\log(1/a)$, the
vacuum normalization matters. Write $D$ for sharp overlap,
$D_u$ for its heat approximation, $D_m=D+m(1-D)$ with $0<m\le1$,
$C$ for charge and $v_m=\operatorname{Pf}(CD_m)$ in the original
slot order. The comparison below still uses **massless** external
words and the massless target vacuum.

## A finite-row estimate

Let $M$ be a skew contraction on $s=12n^4$ slots. Insert
$k$ rows of $X$, indexed by an arbitrary list $w$, in the
ordered Berezin functional with kernel $M$. Write $J(M,X,w)$
for the result and $r=\lfloor(s-k)/2\rfloor$ with truncated
subtraction. Then

$$
 |J(M,X,w)|\le\|X\|^k,\qquad
 |J(M',X,w)-J(M,X,w)|
 \le \|X\|^k e^{r\delta}r\delta
$$

for skew $M'$ with $\|M'-M\|\le\delta$. The exponent may be
omitted when both are contractions.

[Triangularize the selected rows](Triangular.lean) with a right
unitary, allowing zero pivots. [Alternation](Rotation.lean)
leaves the product of the first $k$ diagonal entries of the
triangular array times one coordinate insertion in the rotated
kernel. The same rotation works for both kernels. The determinant
has unit modulus. This proves [the unit ball bounds](RowBounds.lean)
from the coordinate minor estimates. For the [larger ball](PairRadius.lean)
rescale both kernels by $(1+\delta)^{-1}$ and use the remaining
degree $r$. Words longer than the slot count vanish.

## A massive change of frame

On a field of nonzero gauge density use
$T=(1-(1-D_m))^{-1/2}$ from the [convergent binomial series](ReferenceBall.lean).
The [charge identities](FrameCharge.lean) give

$$
 T^{\mathsf T}C=CT,\qquad T^2D_m=1,\qquad
 T^{\mathsf T}CD_m T=C,\qquad \det T\,v_m=1 .
$$

The last identity uses the even-box orientation. Since
$D^*D+(1-D)^*(1-D)=1$ with vanishing cross sum,
$D_m^*D_m=D^*D+m^2(1-D)^*(1-D)$. The
[normal matrix estimates](SharpRadius.lean) give
$\|T\|\le m^{-1/2}$ and $\|D D_m^{-1}\|\le1$.
For any $S$, take the skew part of $T^{\mathsf T}C S T$.
[Changing variables](RelativeIdentity.lean) multiplies its row
reading with source matrix $T$ by $v_m$. For $S=D$ this is a
contraction by charge symmetry and commutation. For $S=D_u$
the [change of the transformed kernel](FrameError.lean) is at
most $e^{-u}/m$.

Consequently the [sharp bound](RelativeRows.lean) for each word
is $|v_m|m^{-k/2}$. Its heat error costs at most this number
times $e^{r\delta}r\delta$ with $\delta=e^{-u}/m$. Neither
argument divides by $v_0$.

## The relative heat clock

For a polynomial $P(U)=\sum_w p_w(U)w$ use

$$
 W_m(P)=\sum_w|p_w|m^{-|w|/2},\qquad
 A_m(P)=\int g_\beta(U)|v_m(U)|W_m(P(U))\,dU .
$$

Here $g_\beta$ is the actual gauge density.
[Linear extension](RelativePolynomial.lean) and the small
[residual log action](RelativeFactor.lean) give an integrated
estimate. Write $p=6n^4$, $\xi=p e^{-u}/m$. Assume $u\ge0$,
$10\xi\le1$, $d\ge16u$ and $d\ge1$ on the even box. For
continuous finite-coefficient sources in `Good`,

$$
 |I_{\rm soft,\,residual}(P)-I_{\rm sharp}(P)|
 \le14\,\xi A_m(P).
$$

These are [undivided integrals](ReferenceIntegral.lean). The
first uses $e^R$ from the [interface construction](interface.md).
The exponential of the residual differs from one by at most
$10\xi$ and its modulus is at most two. The kernel replacement
costs at most $2\xi$, giving $10+2\cdot2=14$.

To achieve error $\eta>0$, [it suffices](RelativeResolution.lean)
to take

$$
 u\ge\log\left(1+\frac p m\left(10+14\frac{A_m(P)}{\eta}\right)\right).
$$

Put $\eta=\rho Z_0$ with $Z_0$ the original massless partition
function. [`SeaGrid`](SeaGrid.lean) imposes this requirement
simultaneously on the vacuum and every matrix entry. For the
vacuum $A_m(1)=Z_m$. If $Z_m/Z_0$ and $1/m$ are polynomially
bounded, the [field cost](powers.md) is polynomial as well.
Hence [one schedule](LogGrid.lean) suffices for any fixed
finite family and fixed $\rho>0$, for every sufficiently
large fixed integer $\ell$ followed by sufficiently fine
cutoffs. The auxiliary $m$ is absent from the signed path
whose control is still [required](boundary.md).
