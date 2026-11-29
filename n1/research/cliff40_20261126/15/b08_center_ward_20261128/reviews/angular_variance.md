# Independent review of continuous probe-link integration

Human operator Li Botao. Distinct AI reviewer OpenAI Codex, scope_review. Issue 149, original Wilson–Majorana B08.3. Input `6e6b8a885167a7d4005d531344b4b8f713c34380`. Reviewed November 28, 2026, Los Angeles. The single-link interpolation and common-star argument originate with the coordinating author. I supply a relative second-moment bound for the computable average of the eight single-link projections below.

## Degree on one circle

Fix the original [adjoint Wilson hopping (2), oriented Majorana action and clover (4)](../../../../stage30_20261124/wilson/ward/current_and_ward.md). After the two directed terms on a link are combined using skew symmetry, its Grassmann bilinear has a cross matrix between the endpoints whose spin-color part is $C(1-\gamma_\mu)/2$ tensored with the adjoint rotation, up to the original overall scalar and seam sign. The spin part has rank two. Constant independent basis changes at the two endpoints put the nonzero block in the form of two copies of the same rotation. The coefficient of order $k$ of this single-link Grassmann exponential is a linear combination of $k$-row minors of that block. The other terms of the action are even and independent of this link. Any restriction to complementary rows induced by the two inserted gluinos preserves this conclusion, including at zeros of the vacuum Pfaffian.

Along a fixed fundamental quaternion circle, parametrized so that $\theta=\pi$ gives the central minus sign, one adjoint rotation has weights $2,0,-2$. A fixed initial link only multiplies it by a constant matrix. The two copies have two of each weight. Exterior products add weights of distinct entries. For $k=0,\ldots,6$, the largest absolute weight in order is $0,2,4,4,4,2,0$. The center-invariant minor consequently has trigonometric degree at most four. A probe clover leaf visits the selected link at most once and adds at most one to the degree; the separated sink is independent of the selected link. Thus each entire signed raw readout, including its spatial sum and centered difference, has degree at most five. The same holds for any complex linear combination using the common point probe. This uses signed Berezin polynomials, with no division by a fieldwise Pfaffian. The [earlier angular estimate for absolute polynomial weights](../../b08_ordered_current_20261129/contact/inputs/conditional_angular_density.md) concerns another probability law.

## Interpolation with the exact conditional Wilson law

Denote the single-link circle rotation by $T_e(\theta)$, with $e$ one of the eight incident bonds. Conditional on its orbit and the other links, normalized Haar on that orbit is uniform. Every one of the six affected plaquettes contains the rotating link once. The positive pure Wilson sampling density on the circle is proportional to $\exp[z\cos(\theta-\phi)]$, with $0\le z\le 6\beta$ for $\beta\ge0$. The phase $\phi$ can be arbitrary at $z=0$.

For a trigonometric polynomial $g$ of degree $d$, write $n=2d$, $m=n+1$ in this interpolation calculation only, and $L=(1+z)^{-1/2}$. Center the coordinate at $\phi$. The normalizing integral of $e^{-z(1-\cos\theta)}$ over $[-\pi,\pi]$ is at most $2\pi\sqrt2L$. For $z\le1$ use the interval length. For $z\ge1$ use $1-\cos\theta\ge2\theta^2/\pi^2$ and the full Gaussian integral. On $[-L,L]$ the integrand is at least $e^{-1/2}$. Place $m$ intervals of length $L/m$ there, separated by gaps of length $L/m$. Each has probability at least $1/(2\pi\sqrt{2e}\,m)$. In each interval select a point at which $|g|^2$ is at most its global expectation divided by that probability bound.

For points in intervals indexed $j,k=0,\ldots,n$, the circular chord is at least $2L|j-k|/(\pi m)$. Interpolating the degree-$n$ polynomial $w^d g(\theta)$, $w=e^{i\theta}$, gives the following bound on its $j$th Lagrange basis polynomial on the unit circle:
$$
 \frac{(\pi m/L)^n}{j!(n-j)!}.
$$
Summing the basis bounds and squaring yields, with $\mathbb E$ the von Mises expectation,
$$
 \sup_\theta|g(\theta)|^2\le C_d(1+z)^{2d}\,\mathbb E|g|^2,
 \qquad C_d=2\pi\sqrt{2e}\,m\left(\frac{(2\pi m)^n}{n!}\right)^2.
$$
This estimate includes the antipodal point and all complex readouts.

## The eight single-link projections

Let $f$ denote one entire readout or any such linear combination under the pure Wilson sampling law. Flipping one selected bond changes the sign of a given probe leaf on exactly two of the eight bonds. Its remaining factors keep their original signs. Summing the identity over leaves and over the full sink gives pointwise
$$
 \frac18\sum_{e\ {\rm probe\ bonds}} f(T_e(\pi)U)=\tfrac12 f(U).
$$
Let $P_e f$ denote conditional expectation over the single continuous circle with all its orbit invariants fixed, and write $g_e=f-P_e f$. Its conditional mean is zero and $P_e f$ is invariant under $T_e(\pi)$. With $K=C_5(1+6\beta)^{10}$, conditioning on the circles in the interpolation estimate gives $\|g_e\circ T_e(\pi)\|_2\le\sqrt{K}\|g_e\|_2$. Subtract the flip identity from $f$, then apply Jensen and the triangle inequality in $L^2$:
$$
 \frac{\|f\|_2^2}{4}
 =\left\|\frac18\sum_{e\ {\rm probe\ bonds}}
       (g_e-g_e\circ T_e(\pi))\right\|_2^2
 \le (1+\sqrt K)^2\frac18\sum_{e\ {\rm probe\ bonds}}\|g_e\|_2^2 .
$$
Conditional expectation is an orthogonal projection. All eight preserve the same mean. Consequently their computable average satisfies
$$
 \left\|\frac18\sum_{e\ {\rm probe\ bonds}}P_e f\right\|_2^2
 \le \left(1-\frac{1}{4(1+\sqrt K)^2}\right)\|f\|_2^2.
$$
These statements hold also conditional on all links outside the star. Taking expectations of the flip identity for the $g_e$ gives the complementary absolute saving $\tfrac18\sum_e\|g_e\|_2^2\ge |\mathbb E f|^2/(4K)$. For $\mu$ the conditional mean over all eight full $SU(2)$ links, $f-\mu$ is still degree at most five on each circle. Its eight flipped expectations average to $-\mu/2$, conditionally on the exterior. Thus $|\mu|^2\le4K\,\mathbb E(|f-\mu|^2\mid\mathrm{exterior})$. The continuous orbit projector and the discrete 128-term center average are different estimators; the degree argument here uses invariance under the whole circle.

The Fourier coefficients of $f(T_e(\theta)U)$ follow exactly from its eleven equally spaced samples. In the convention $f(\theta)=\sum_{k=-5}^{5} f_k e^{ik\theta}$, the multiplier is $e^{ik\phi}I_{|k|}(z)/I_0(z)$, with $I_j$ the modified Bessel function. The eight circles share the original configuration, for $1+8\cdot10=81$ evaluations. The expectation of twice the average of $P_e f-P_e(f\circ T_e(\pi))$ is the original mean; only $k=\pm1,\pm3,\pm5$ contribute to this separate estimator. For the two-history numerator and determinant, conditioning in one history preserves linearity in all readouts of the other. Applying the displayed relative bound in both independent histories squares its factor. The saving in the one-history factor at $\beta=4\log N$ is bounded below by a positive constant times $(1+24\log N)^{-10}$.

Each exterior power of one adjoint rotation is scalar, the rotation itself, or its cofactor. For $SO(3)$ the cofactor is the same rotation. Each matrix entry is globally quadratic in the fundamental quaternion. The two-copy argument therefore bounds the global single-link quaternion degree of each separated raw polynomial by five. At $m=0$ one can specialize the [existing separated-current estimate](../../b08_separated_current_20261129/ward/actual_unmarked_ratio_growth.md) for the original $c_2(N/3)$ with $d=5$. In the finite-size threshold, rare-event factor and decay rate use the [original degree-dependent constant](../../b08_ordered_current_20261129/contact/inputs/conditional_angular_density.md) throughout. Its exact value and improvement over the published constant are
$$
 c_5=\frac{2^{-254035}}{622608525},\qquad \frac{c_5}{c_{26}}=\frac{16547538010112}{14641}>10^9.
$$
At coincident clovers a link may occur in both source factors; the separated degree-five bound then needs to be replaced by six.

The phase and sign of the surviving odd Fourier rows are unrestricted by interpolation. The theorem gives a cutoff-explicit reduction in second moments for the full interacting signed observables. The two physical numerator signs and an admissible zero remain open. No Map 1.5.0 leaf receives credit.
