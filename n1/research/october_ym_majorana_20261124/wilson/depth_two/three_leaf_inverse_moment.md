# A fractional inverse moment under the twice-blocked gauge law

Use the [two physical side-three blocks](cross_scale_gap.md), arbitrary compatible thermal volume, bare mass $m\ge0$, first gauge-kernel stiffness $t\ge0$ and zero final field and sources. Integrate all final gauge links. At a fixed fine and intermediate history let $A=D_W(m)+(Q_2Q_1)^\dagger Q_2Q_1/4$ be the twice-lifted matrix, with $|A|=(A^\dagger A)^{1/2}$. Its normalized Pfaffian times the Wilson weight and the normalized incoming transitions defines the positive history law. The following estimates also hold conditionally on the fine field for almost every such field under its marginal.

## Three leaf links in one block

The 81 intermediate sites of a second-level block form the original increasing-coordinate rooted tree. Each of the 27 sites whose last offset equals two is a leaf. Choose three distinct such sites and their entering edges. Fix the other intermediate links and all fine links. Let $J_B$ embed the root spin-color space isometrically into a $9^4$ block $B$ by inverse fine transports along the comparison paths of the [gap proof](cross_scale_gap.md), with weight $1/81$. Thus $J_B^\dagger=Q_{\rm fine}$ on the block. The actual row $Q_2Q_1J_B$ acts on color by the real matrix
$$
 M_B=\frac1{81}\sum_{y\in B\;{\rm subcells}}R_y .
$$
Each $R_y$ is the actual intermediate root transport composed with the inverse of its fine straight-triple counterpart. The fine-cell transports cancel, since $81(1/9)(1/81)=1/9$ after the first average. The spin action is identity in the cell seam convention. Changing a chosen leaf edge changes only its own summand. Under independent probability Haar measure on the three varied links, their $R_y$ are independent Haar rotations, by left and right invariance and the surjection from $SU(2)$ to $SO(3)$.

For a fixed real unit color vector $v$, each random $R_yv$ is uniform on the unit two-sphere. The sum of two independent such vectors has radial density $r/2$ on $0<r<2$, since their dot product is uniform on $[-1,1]$. Its spatial density is $1/(8\pi r)$ there. Convolution with the third unit sphere therefore has spatial density at most $1/(8\pi)$ everywhere: the sphere average of $|x-u|^{-1}$ at $|x|=r$ equals
$$
 \tfrac12\int_{-1}^{1}(1+r^2-2rz)^{-1/2}\,dz
 =\frac{(1+r)-|1-r|}{2r}=\min(1,1/r)
$$
with value one at $r=0$. Translating by the other 78 summands preserves this bound.

Let $s_B$ be the smallest singular value of $M_B$. For $0<h\le1$ choose a maximal $h$-separated set of unit real vectors in chord distance. Caps of chord radius $h/2$ are disjoint up to boundaries and each has normalized area $h^2/16$, so there are at most $16/h^2$ vectors. Since $\|M_B\|\le1$, the event $s_B\le h$ implies $|M_Bv|\le2h$ for at least one vector of this net. Real vectors suffice for a real matrix. The preceding density estimate gives
$$
 H^{\otimes3}\{s_B\le h\}\le\frac{16}{h^2}\frac{(162h)^3}{6}
 =\frac{8\cdot162^3}{3}h.                                       \tag{1}
$$

## Conditional domination by product Haar

On one intermediate edge, the exact conditional density is proportional to $e^{ts\cos\theta}F(U)$, where $0\le s\le1$ and $F\ge0$ restricts to trigonometric degree at most 24 on each great circle by the [rank-twelve Pfaffian argument](physical_edge_tail.md). The angle $\theta$ here is measured from the polar part of the incoming fine path mean. For a bound on the density at any other point $U_*$, parametrize radial geodesics **from that point** by $u$. Set $n=49$, $\delta=(1+t)^{-1}$ and $L=\delta/(4n)$. Use one interpolation point in each of the intervals $[\delta/2+2kL,\delta/2+(2k+1)L]$, $0\le k<n$, where $F$ is at most its interval mean. Interpolate $z^{24}F$ at $z=1$ on the unit circle. The numerators are at most $\delta$, and distinct denominators are at least $2L/\pi$. Summing the disjoint interval integrals yields
$$
 F(U_*)\le L^{-1}(2\pi n)^{n-1}
       \int_{\delta/2}^{\delta}F(U(u))\,du .
$$
The normalized radial Haar measure is $(2/\pi)\sin^2u\,du$ times uniform axis probability. On this interval $\sin u\ge\delta/\pi$. The real kernel exponent varies by at most $t\delta\le1$ on the ball. After radial and axis integration the full normalized conditional density at $U_*$ is bounded by
$$
 D(t)=2e\pi^3 n(2\pi n)^{n-1}(1+t)^3 .                         \tag{2}
$$
A conditioning with identically zero Pfaffian has zero marginal mass. Conditioning further down to any subset of the other links preserves (2) by conditional expectation. Applying the resulting successive conditional kernels to the three leaf variables bounds their joint conditional law by $D(t)^3 H^{\otimes3}$. The conditional probability in (1) thus costs at most $B(t)h$, where $B(t)=8\cdot162^3D(t)^3/3$.

## Singular values of the physical fine matrix

Write $\psi_B=J_B u+z$ with $u=J_B^\dagger\psi_B$ and $J_B^\dagger z=0$. The path-variance calculation gives $\|z\|^2\le\Lambda G_B$, where $G_B$ sums squared covariant fine differences on the internal edges of $B$ and $\Lambda=209952$. The actual block row has norm one. Thus
$$
 s_B^2\|\psi_B\|^2\le 2\|Q_2Q_1\psi_B\|^2+3\|z\|^2 .
$$
Summing over distinct blocks and using $\sum_B G_B\le2\operatorname{Re}(\psi,D_W(0)\psi)$ gives the quadratic-form bound
$$
 \operatorname{Re} A\ \ge\ mI+\frac1{6\Lambda}
                  \sum_{B\;{\rm blocks}}s_B^2\mathbf1_B .
$$
Indeed $2/(6\Lambda)\le1/4$. On the subspace supported in blocks with $s_B^2>6\Lambda u$, the Rayleigh quotient of $\operatorname{Re} A$ exceeds $m+u$ and hence $\|A\psi\|>(m+u)\|\psi\|$ for nonzero $\psi$ there. Singular-value min–max bounds the number of singular values at most $m+u$ by the total spin-color dimension of the complementary blocks. With $d$ the full fine spin-color dimension, (1)–(2) give at every $u>0$
$$
 \frac1d\,\mathbb E\,\#\{\operatorname{singular\ values\ of\ }A\le m+u\}
 \le \min\{1,B(t)\sqrt{6\Lambda u}\}.
$$
In particular there is no atom at zero at $m=0$, although individual singular histories exist. For every $0<p<1/2$, integrating $p u^{-p-1}$ times this last bound, split at $u=1/(6\Lambda B(t)^2)$, gives
$$
 \frac1d\,\mathbb E\operatorname{Tr}|A|^{-p}
 \le\frac{[6\Lambda B(t)^2]^p}{1-2p}.                          \tag{3}
$$
The bound is uniform in fine gauge field (almost surely under its marginal), volume, $m\ge0$ and original Wilson inverse coupling at each stated $t$. Its explicit constant grows with $t$. Equation (3) controls a normalized fractional moment of the twice-lifted history matrix. Composite insertions, the unlifted critical trajectory and their physical normalization remain open.

## A moment uniform along the weak-coupling ray

Set $t=\kappa\beta$ at any fixed positive $\kappa$. Write $\delta$ for the lesser of one and four times the right side of the [physical alignment estimate (3)](physical_alignment.md). On every block with $D_B\le1/4$ the gap proof applies to vectors supported in the union of such blocks, with the identical internal-edge comparison and a nonnegative discarded boundary form. The fraction of singular values below $m+1/(4\Lambda)$ is at most the fraction of the complementary blocks. Its expectation is at most $\delta$. The explicit entropy bound therefore gives $\delta\le C_\kappa\log(2+t)/t$ for $t\ge1$. The expectation here is over the full physical history.

Write $D=\sqrt{6\Lambda}\,B(t)$ and $u_c=1/(4\Lambda)$. For $0<u<u_c$, the expected fraction below $u$ is bounded by $\min(\delta,D\sqrt u)$. Integrating this bound up to $u_c$ costs at most its integral up to infinity, split at $(\delta/D)^2$. Using the trivial fraction bound above $u_c$ gives
$$
 \frac1d\,\mathbb E\operatorname{Tr}|A|^{-p}
 \le u_c^{-p}+\frac{D^{2p}\delta^{1-2p}}{1-2p}
 \quad(0<p<1/2).
$$
Now $D=\sqrt{6\Lambda}\,B(0)(1+t)^9$. For $t\ge1$ the second term is bounded by a constant times $t^{20p-1}[\log(2+t)]^{1-2p}$. For $0\le t\le1$, use (3) directly. This proves a **volume-, mass- and coupling-uniform physical fractional inverse moment at two steps for every $0<p<1/20$**, including $m=0$. The argument integrates the actual gauge history before this last uniform bound. It gives no corresponding unlifted massless source insertion estimate.
