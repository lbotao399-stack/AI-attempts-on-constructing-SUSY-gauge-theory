# A positive covariant scalar filter and dilation of a charge-one bubble

For either native admissible gauge action let $T_\mu$ be the one-edge unitary adjoint shift in direction $\mu$, and $L_{s,U}$ the actual coordinate-order covariantization of the cell scalar filter with contact $1/6$. On every periodic lattice and every set of unitary bond transports,
$$
 \langle v,L_{s,U}v\rangle\ \ge\ \tfrac1{10}
       \sum_{\mu\;\mathrm{lattice\ axes}}\|(T_\mu-I)v\|_2^2 .          \tag{1}
$$
For charge one on the fixed physical torus, any sequence of the original fine fields with $N\to\infty$ and $S_g\to8\pi^2$ consequently satisfies
$$
 \max_p\|1-U(p)\|\to0,\qquad
 \|F_{\nabla'}-F_{\nabla^0}\|_2\to0,\qquad
 \tfrac12\|F_{\nabla^0}\|_2^2\to8\pi^2.                               \tag{2}
$$
The unshifted energy of the gluino connection converges along each bubbling subsequence to precisely $8\pi^2\delta_x$ at the same point as the shifted energy. Every fine box carrying a fixed positive amount of this energy has a side length tending to infinity in cell units. This includes the [original normalized cold chiral insertion](physical_chiral_curvature_deviations.md) in probability.

**The path inequality.** Let $c_z$ be the scalar Fourier coefficients on $\mathbb Z^4$, real and invariant under every coordinate reflection and permutation. They sum to zero. The Fourier calculation below gives
$$
     c_{(1,0,0,0)}<-0.254,qquad
     \sum_{z\ne0}\max(c_z,0)|z|_1^2<1.08 .                             \tag{3}
$$
Covariantize each displacement by the prescribed average of unitary coordinate-order products $T_\gamma$. The inverse words occur with equal weight. The quadratic form equals $\tfrac12\sum_z(-c_z)\operatorname{avg}_\gamma\|(I-T_\gamma)v\|^2$. The two nearest hops on each axis contribute exactly $-c_{(1,0,0,0)}\|(I-T_\mu)v\|^2$. The squared norm for any other word is at most $|z|_1\sum_\mu |z_\mu|\|(I-T_\mu)v\|^2$ by telescoping unitary prefixes and Cauchy–Schwarz; an inverse step has the same norm. Cubic symmetry therefore bounds the adverse terms by one eighth of the second quantity in (3) times the total nearest-neighbor form. The other terms are nonnegative. Since $0.254-1.08/8>1/10$, this proves (1), also on wrapped paths and without a plaquette assumption.

**Fourier certificate.** The [unit complex strip](scalar_filter_unit_strip.md) gives $|c_z|\le76e^{-|z|_1}$. Use a grid of period 64 on each momentum axis, including zero. Its exact discrete Fourier coefficients are sums over congruence classes of the $c_z$. The sum of the absolute second moments outside representatives $[-32,31]^4$ is below $2\cdot10^{-7}$. For an explicit bound take $x=e^{-1}<0.368$, define $A_j=\sum_{n\in\mathbb Z}|n|^j x^{|n|}$ and $B_j=2\sum_{n\ge32}n^j x^n$, with $0^0=1$. Sum over the four possible selected exterior coordinates to obtain
$$
 4\cdot76\,[B_2 A_0^3+6B_1 A_1 A_0^2+3B_0 A_2 A_0^2+6B_0 A_1^2 A_0] < 2\cdot10^{-7}.
$$
The displayed strict bound already holds with $x=368/1000$ by geometric summation and two logarithmic derivatives. Discrete representatives have no greater $|z|_1$ than any of their images. Thus computing the positive second moment using exact grid aliases changes its upper bound for the continuous moment by at most twice this tail. The nearest alias differs from $c_{(1,0,0,0)}$ by at most the same tail.

For a nonzero grid point $k$, evaluate the [original reciprocal-image definition](../../../../gauge_block.md) by the Laplace integral of $e^{-t|k+2\pi l|^2}$. Its four scalar sums separate at each $t$. Restrict each image coordinate to $|l_j|\le1536$. The absolute covariance loss is less than $1.9\cdot10^{-12}$, since $\sum_l\operatorname{sinc}^2((k_j+2\pi l)/2)=1$ in each of the other coordinates, $|k_j+2\pi l_j|\ge2\pi(|l_j|-1/2)$, and the squared sinc numerator costs at most $4/|k_j+2\pi l_j|^2$. The union bound and the positive integral test give
$$
  \frac{32}{3(2\pi)^4(1536-1/2)^3}<1.9\cdot10^{-12}.
$$
For $u>0$ evaluate $1/u$ by the infinite trapezoidal rule of mesh $h=1/4$ on $f(v)=e^v\exp[-u e^v]$. On each shifted line $|\operatorname{Im}v|=d=1.3$ its absolute integral is $1/(u\cos d)$. Shifting the Fourier integral in Poisson summation bounds the relative error by $2/[\cos d\,(e^{2\pi d/h}-1)]<5\cdot10^{-14}$. Restrict the sum to $-120\le j\le44$. The total omitted lower tail after summing the image weights is at most $h e^{-30}/(e^h-1)<8.3\cdot10^{-14}$. Above $j=44$ the log-domain summand is decreasing for every grid energy $u\ge(2\pi/64)^2$; the upper integral-test loss is at most $e^{-u e^{11}}/u<10^{-200}$. At zero momentum the symbol is exactly zero.

The accompanying [MPFR replay](filter_fourier_cert.cpp) computes outward intervals at 120-bit precision for each retained one-dimensional sum. A factor with $t|k+2\pi l|^2>100$ may be omitted in its lower bound; adding $2^{-140}>e^{-100}$ in the upper bound covers all such factors by the same unit-weight identity. For the positive tensor products and their sum the relative binary64 roundoff is below $10^{-13}$ (at most 165 additions and six products per summand); subnormal additive underflow is below $10^{-290}$ in this operation. The program enlarges the computed covariance interval by a relative $2\cdot10^{-12}$ and absolute $3\cdot10^{-12}$ on either side, covering all these errors including image and quadrature tails. Inversion uses positive denominators and the program widens the observed midpoint error by the factor $0.51$ instead of $0.5$ and adds $10^{-14}$ to account for final rounding. All grid values lie between zero and six before roundoff.

Evenness permits four sequential real cosine transforms with 33 inputs per axis. The exact normalized cosine rows have absolute sum at most one. Their 120-bit MPFR cosine values rounded to binary64 incur absolute coefficient error bounded by $2^{-52}$ times the grid weight $1/64$ or $2/64$. The four direct dot products incur per-output absolute error below $2\cdot10^{-13}$ on grid inputs of norm at most $6.01$: each uses at most 66 roundings, with geometric relative factor $(1-66\cdot2^{-53})^{-1}$ on the sum of absolute terms. Propagate each stage by its absolute row bound of one. The weighted moment error due to grid input uncertainty $d$ is at most $64^2\,128^2 d$ by discrete Parseval and Cauchy–Schwarz. The separate transform roundoff costs at most $2\cdot10^{-13}\,64^4\,128^2$, and summing the nonnegative moment over $33^4$ terms costs a relative error below $2\cdot10^{-10}$. With binary64 contraction disabled the [recorded replay](covariant_filter_replay.json) gives midpoint nearest alias $-0.256560260337$, positive alias second moment $0.980661007199$, $d<1.06\cdot10^{-10}$, and combined weighted numerical error below $0.063$. Applying the analytic image tail proves (3).

**From the spectral bound to the physical energy.** Put $X=S_g-8\pi^2|q|$. The true action squares give $\|L_{s,U}P\|_2\le C\sqrt X$ for the six based plaquette components $P$. For the four-corner regulator retain its based corner in the positive average. The original threshold and [plaquette coercivity](../../../../plaquette_coercivity.md) give $\|P\|_2\le C\sqrt{S_g}$. Hence the sum of squared first differences of $P$ is bounded by $C\sqrt{S_g X}$ by (1). For the real scalar $u(x)=|P(x)|$ the ordinary squared first differences obey the same bound by the unitary triangle inequality. In dimension four,
$$
 \|u\|_\infty\le N^{-2}\|u\|_2+C\Big(\sum_\mu\|(T^\mathrm{flat}_\mu-I)u\|_2^2\Big)^{1/2}.
$$
Indeed the mean has the first bound. In the Fourier sum for its complement use Cauchy–Schwarz with the nearest-neighbor Laplacian symbol $s(k)=4\sum_\mu\sin^2(k_\mu/2)$. The factor $N^{-4}\sum_{k\ne0}s(k)^{-1}$ is uniformly bounded by counting shells in four dimensions and $\sin(\pi j/N)\ge2|j|/N$ for the selected $|j|\le N/2$. The eigenangle identity relating fundamental plaquette chord and $P$ therefore gives
$$
 \max_p\|1-U(p)\|\le C\left(N^{-2}\sqrt{S_g}+(S_g X)^{1/4}\right).
$$
In [the actual shift estimate](../../../../plaquette_coercivity.md), §§3–4, set $\varepsilon$ to twice this configuration's maximal chord. Its fixed-stencil Taylor and covariant derivative bounds are uniform all the way to zero chord. They give
$$
 \|F_{\nabla'}-F_{\nabla^0}\|_2
 \le C\Big[\max_p\|1-U(p)\|\sqrt{S_g}+(S_gX)^{1/4}\Big].
$$
The dimension-four curvature $L^2$ norms are unchanged on returning to physical units. At $q=1$ and $X\to0$ this proves (2), including total-variation convergence of the two energy measures to each other by Cauchy–Schwarz on their curvature squares. The fixed-stencil original curvature in cell units is bounded pointwise by $C\max_p\|1-U(p)\|$. Any box of $R$ fine cells per axis therefore has unshifted energy at most $CR^4(\max_p\|1-U(p)\|)^2$. A nonvanishing fraction of the instanton energy requires $R\to\infty$. The same conclusion holds for the shifted energy by its total-variation comparison. Combining with the fixed-charge action-excess tail transfers these conclusions to the positive normalized physical cold quartet ensembles. The argument allows any bounded action with $X\to0$ for its two norm conclusions; it does not assume the individual fine fields solve the Yang–Mills equation.
