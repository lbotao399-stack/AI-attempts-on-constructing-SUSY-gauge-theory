# Uniform matter estimates across the resonant holonomies

We need a large-box bound for the **flat** matter integrals on the right of [localization (2)](localization.md). The gauge background there is arbitrary in $\mathcal F_*$. In particular a spin cut may be canceled by a color holonomy. A normalized propagator bound uniform in that holonomy is false. We give the corresponding statement for the actual, undivided exterior products.

Take lattice spacing $a$, common even period $N$, $L=Na$. Choose
$$
                         t=N^{-2} .                                          \tag{1}
$$
This corresponds to a scalar mass $1/L$ in physical units. In the flat integral $\mathcal W=0$ and $g=0$ in the matter vertices. Give the scalar physical factor $a^{-1}$ and the matter or gauge spinor factor $(\sqrt2 a^{3/2})^{-1}$. Use the original spinors as physical labels. The free algebraic partners integrate to one. Use ordinary transports inside a fixed box of diameter less than $L/3$ avoiding the seams. Put the flat links there into a common parallel frame. The estimates below hold also for every fixed number of covariant finite differences with one $a^{-1}$ per derivative and a bounded stencil. For clarity we use forward, backward and central differences and compositions of these.

## 1. Empty weights

Complexify $W$ and simultaneously unitarily diagonalize its four commuting color holonomies. For each character use $\theta\in[-\pi,\pi)^4$ for its scalar angle and $\vartheta=\theta+(\pi,\pi,\pi,\pi)$ reduced to the same box for the spin angle. The real structure sends every character to its conjugate with the same multiplicity. Trivial color has $\theta=0,\ \vartheta=\vartheta_*=(\pi,\pi,\pi,\pi)$ mod $2\pi$. Write $p=(2\pi k+\alpha)/N$ modulo $2\pi$ in the relevant shifted grid $\mathcal P_\alpha$. With
$$
 \begin{aligned}
 b&=\sum_\mu(1-\cos p_\mu)-1,\qquad w=(b^2+\textstyle\sum_\mu\sin^2 p_\mu)^{1/2},\\
 D(p)&=\tfrac12\left(1+\frac{b+i\gamma_\mu\sin p_\mu}{w}\right),\qquad
 s(p)=(1+b/w)/2,\qquad
 A(p)=4\sum_\mu\sin^2(p_\mu/2)+N^{-2},
 \end{aligned}
$$
we have $D^\dagger D=sI$, $\det D=s^2$, $s(p)=|p|^2/4+O(|p|^4)$ near its unique zero at zero. For one character define
$$
 R_s(\vartheta)=\frac{\prod_{p\in\mathcal P_\vartheta}s(p)}
                        {\prod_{p\in\mathcal P_{\vartheta_*}}s(p)},\qquad
 R_b(\theta)=\frac{\prod_{p\in\mathcal P_0} A(p)}
                   {\prod_{p\in\mathcal P_\theta} A(p)} .
$$
The full positive free empty weight relative to trivial holonomies is the product of $R_b R_s$ over characters, interpreted as zero at an exact spin resonance. The scalar factor is complex Gaussian integration. For the spin factor, square the oriented Pfaffian, diagonalize the determinant, and use [regulator (4)](regulator.md) to choose its nonnegative root. No independent Pfaffian orientation on a nonreal character is needed.

There are constants $0<c<C<\infty$ independent of $N$ and the angles such that
$$
           c\le R_b\le C,\qquad
           c\|\vartheta\|^2\le R_s\le C\|\vartheta\|^2 .                      \tag{2}
$$
Here the norm is distance to zero on the angle torus. To prove this use a smooth even function $\eta$ equal to one on $|v|\le1/2$, zero for $|v|\ge1$, between zero and one elsewhere. Replace $s$ temporarily by $s_N=s+N^{-2}\eta(Np)$ in the small chart. For $f=\log s_N$ or $\log A$, derivatives of positive order $j$ satisfy
$$
                     |\nabla^j f(p)|\le C_j (|p|+N^{-1})^{-j}
$$
using distance to the period lattice. This follows by the quadratic bounds at zero and smoothness off it. For $j>4$ their $L^1$ norm is $O(N^{j-4})$. By integration by parts, at nonzero $m\in\mathbb Z^4$ one has $|\widehat f(Nm)|\le C_j N^{-4}|m|^{-j}$. The sum of $f$ on the shifted grid differs from its zero Fourier term times $N^4$ by at most
$N^4\sum_{m\ne0}|\widehat f(Nm)|\le C$. This proves the uniform two-sided comparison for the modified products. Only the nearest momentum can be modified, and there $s/s_N$ is comparable to $\|\vartheta\|^2$ for $\|\vartheta\|\le1$. Outside that range the norm is bounded above and below by constants. This proves (2).

The integral of the relative empty weight over $\mathcal F_*$, divided by its metric volume, is bounded above and below by positive constants independent of $N$. For the lower bound it is important that the distribution of the **holonomies** does not shrink away from the trivial ones. In tree coordinates the measure is probability Haar on the $V-1$ tree transports times a constant on the allowed tuples, up to overall normalization. In fact tree transports can be changed arbitrarily by root-fixed site isometries. At tree identity, use the seam representatives of [localization section 3](localization.md#3-dominant-tube-and-leading-constant). The metric Gram of tree variations is the same for every tuple since the adjoint seam matrices are all identity. In right-translated Lie coordinates their columns are the vertex gradients, and the four central angle columns are the seam indicators times their central generators. This gives the same Gram and cross terms on every allowed component. The metric volume on the tuples is hence the uniform mixture on the finitely many commuting component products with normalized central Haar in each. The identity component and a fixed small holonomy neighborhood in it have positive fraction independent of $N$. Apply (2) there. This includes discrete centers and the purely finite case.

## 2. Image errors without division by a zero

In the interior frame let $\ell$ be a separation in graph units, $|\ell|<N/3$. Use the infinite-lattice covariances at the **same** $a,t$ as reference. In Fourier variables before the physical rescaling these are $1/A(p)$ and $-D(p)^{-1} C^{-1}$ with the appropriate invariant color metric. The minus sign follows from the positive Grassmann exponent. The spin integral is locally integrable at $p=0$. For a total of $j$ derivatives on the two entries, we have the following estimates for the difference from that reference, **including physical factors**:
$$
 \begin{array}{c|c}
              \text{entry} & \text{absolute error}\\ \hline
 u_+(x)u_-(y) & C_j L^{-2-j}\\
 \text{spinor pair with the low part removed} & C_j L^{-3-j}\\
 \text{exact Gaussian curvature pair from localization} & C_j L^{-4-j}.
 \end{array}                                                               \tag{3}
$$
The low part removed in row two means multiply the finite-grid propagator by $1-\eta(Np)$ and use zero at an exact zero. The reference on that row has **no** removal. The curvature row uses $P$ with zero constant Fourier mode and factor $a^{-2}$ per entry. Use the symbols of the chosen differences in both readings.

Here is a common proof. With $m=2,1,0$ respectively, the differentiated unscaled symbols have derivatives of order $k$ bounded by
$C_{j,k}(|p|+N^{-1})^{j-m-k}$ near zero, uniformly smooth away from zero. For curvature use the exact discrete symbol $q\wedge\iota_{\bar q}/|q|^2$ of [torus section 2](torus.md#2-exact-haar-reduction-including-magnetic-flux), multiplying by $1-\eta(Np)$ as well. That changes no finite-grid values with the specified zero mode. For spin use $D^{-1}=D^\dagger/s$ away from zero. The $j$ differences contribute trigonometric factors vanishing to total order at least $j$. For $k>\max(4,4+j-m)$ the $L^1$ derivative cost is at most $C N^{k+m-j-4}$. The alias terms at $\ell+Nn$ with $n\ne0$ in the grid sum are therefore bounded in sum by $C N^{m-j-4}$, since $|\ell+Nn|\ge 2N|n|/3$. Restoring the missing ball in the reference spin or curvature integral costs at most the same by direct integration. Multiply by $a^{m-4-j}$ to get (3). This argument includes $\ell=0$, where the unrenormalized reference itself need not stay bounded.

For $0<\|\vartheta\|<1$ the omitted spin part has kernel entries at most
$$
                     C_j L^{-3-j}/\|\vartheta\| .                            \tag{4}
$$
Indeed there is only one low momentum, with $\|D^{-1}\|\le C N/\|\vartheta\|$, grid weight $N^{-4}$ and difference factors at most $C N^{-j}$. Combine a conjugate pair of character spaces, of total complex dimension $h$ including multiplicities. In the full skew covariance this low part has rank at most $4h$. In a Wick polynomial of any fixed number of sources it occurs to degree at most $2h$ after the antisymmetric sums. This follows by taking exterior powers of the two-form, and holds for every selection of the other pairings or derivatives by multilinearity. The corresponding product of empty factors in (2) is bounded by $C\|\vartheta\|^{2h}$. Thus **after multiplication by the empty weight** all terms with at least one low pairing are bounded by at least one factor $L^{-3}$ times the bounds for the remaining entries, for $L\ge1$. Apply this argument to each distinct conjugate block. Estimates are independent of the diagonalizing basis, whose matrices are unitary.


At $\vartheta=0$ on a real block of dimension $h$ the low pairing is undefined. Split off the $4h$ constant spin coordinates in the shifted frame. The empty integral on them is zero, and all must be saturated. Each such field in a physical row has coefficient at most $C a^{-3/2} N^{-2}$. Positive differences of a parallel constant mode vanish in the patch. Relative to the trivial empty integral the nonzero-mode Pfaffian on this block is bounded by $C N^{2h}$, since it is the product with the single factor $s_N(0)=N^{-2}$ removed for each color in the modified comparison above. Hence the net saturation cost is at most
$$
              C N^{2h}(a^{-3/2}N^{-2})^{4h}= C L^{-6h}.                      \tag{5}
$$
This proof uses a real orthonormal mode splitting, or equivalently the absolute determinant of its complementary block. Signs of saturated minors need not be chosen to obtain (5). It covers a single real sign character that cannot be perturbed through conjugate pairs on the given group.

## 3. Wick labels and the resulting uniform comparison

For a local polynomial label at a site subtract all internal pairs with the infinite-lattice reference above, including derivatives and the spin contact. Equivalently apply the usual Wick map to its ordered tensor, using the exterior signs. The subtraction is invariant under the single site color action. On a flat patch, with the finite covariances excluding their low spin parts, Wick expansion now has only cross-label pairs and the **difference** (3) for each internal pair. This follows by expanding the subtraction: every internal pair can come from the finite pairing or from the negative reference contraction. These choices sum to the difference. The low spin two-forms act by exterior contractions on this already subtracted expansion. In particular their rank bound is applied before taking absolute values. At a true zero the same expansion holds with the required top saturation (5) instead of a low pairing. This ordering of the argument prevents a spurious negative power of $a$ from a reference self-pair.

For fixed words at mutually separated physical points inside a fixed compact set, the cross-label reference entries and all fixed derivatives are uniformly bounded, as proved in [the four-space limit](singlets.md). The extra harmonic $K_*$ in [localization (2)](localization.md) has finite moments and enters a physical curvature as $K_*/L^2$. It has zero covariant differences on the flat patch. Combining (2)–(5) therefore gives the following bound. Divide the flat inserted integral only by the trivial-holonomy empty integral and by the metric volume if integrating the flat tuple. Subtract its **relative empty weight times the infinite-lattice Wick answer**. The absolute error is $O(L^{-2})$, uniformly in the flat tuple for separated Wick labels, $a$ sufficiently small and $L$ sufficiently large. Group factors and fixed test seminorms are included in the constant. This also holds on bounded smooth joint smears of elementary fields where different labels may coincide. In that case use the bounded Fourier test pairings of [the four-space limit](singlets.md) for the reference pairs. Equivalently expand the smooth joint test into a rapidly summable series of decomposable tests. The individual contractions in each Wick matching use disjoint slots. Supremum bounds for the error kernels and polynomial seminorms for the reference pairs then suffice.

The uniform lower bound in section 1 permits the one common division over flat tuples. At no step are the fixed-background expectations at a zero defined by deleting that background or by a pseudoinverse alone.
