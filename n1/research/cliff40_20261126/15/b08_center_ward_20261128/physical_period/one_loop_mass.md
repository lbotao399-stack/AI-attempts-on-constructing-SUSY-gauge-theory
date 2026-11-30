# The negative October test mass and the Wilson additive counterterm

Issue 149, Wilson–Majorana B08.3, input `3e2782b34a57388ca348703a7824204cfdc04d9d`. Li Botao, human operator. OpenAI Codex, derivation and exact quadrature. Write $g$ for the bare gauge coupling and $\beta=4/g^2$ for the Wilson stiffness. The test mass $-12/(25\beta)=-3g^2/25$ is inside the established signed forest window. The earlier October recovery computed the scalar part of the order-$g^2$ amputated inverse gluino propagator and identified the same coefficient in a slowly growing local signed double amputation on its original mass window. Here the integral is enclosed by integer arithmetic and compared with the current running test and the thermal external momentum. [Earlier derivation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/mass_root/taniguchi_mass.md) · [Earlier signed observable and mass range](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/mass_root/signed_amputated_mass.md)

 The normalized October kernels with the terminal fermion integrated preserve this **fine** insertion at every compatible depth, by their pointwise unit integral. [Wilson action and stencil, (1)–(2)](../../../../stage30_20261124/wilson/ward/current_and_ward.md) · [Free symbols, (4)–(5)](../../../../stage30_20261124/wilson/ward/compact_one_loop.md) · [Terminal restoration](terminal_restoration.md)

## Scalar inverse propagator in the source conventions

The anti-Hermitian generators $T_i=-\mathrm i\sigma_i/2$ use the three Pauli matrices and $\operatorname{tr}_{\mathbf2}(T_iT_j)=-\delta_{ij}/2$. On adjoint colour their commutators act as the three cross-product matrices, so $-\sum_{i\,\mathrm{colour\ generators}}\operatorname{ad}(T_i)^2=2I$. At momentum $k$ in the four-dimensional Brillouin zone $[-\pi,\pi]^4$, the link-midpoint symbol uses $\widehat k_\mu=2\sin(k_\mu/2)$, $\widehat k^2=\sum_{\mu\,\mathrm{axes}}\widehat k_\mu^2$ and $W(k)=\widehat k^2/2$. The massless Wilson symbol and its inverse at $k\ne0$ are
$$
 D_W(k)=W(k)+\mathrm i\sum_{\mu\,\mathrm{axes}}\gamma_\mu\sin k_\mu,
 \qquad
 D_W(k)^{-1}=\frac{W(k)-\mathrm i\sum_{\mu\,\mathrm{axes}}\gamma_\mu\sin k_\mu}
 {W(k)^2+\sum_{\mu\,\mathrm{axes}}\sin^2 k_\mu}.
$$
Here $\gamma_\mu$ are the Euclidean Clifford matrices of the Wilson stencil. Evaluate the amputated scalar at zero external momentum as the infinite-volume infrared limit. A positive auxiliary bare mass may be sent to zero after the momentum integral: $D_W(k)+m$ then has singular value at least that of $D_W(k)$, and the exchange graph is bounded near the origin by a constant times $|k|^{-3}$.

Expanding a fundamental link as $\exp(g A^i T_i)$ in the forward and backward hops yields, with its adjoint generator stripped, the linear vertex
$$
 V_\mu=\gamma_\mu\cos(k_\mu/2)-\mathrm i\sin(k_\mu/2).
$$
Both ends of the exchange graph have the same midpoint argument $k_\mu/2$. Expanding the inverse of the averaged propagator subtracts the ordered two-linear-vertex contraction from the quadratic vertex. In Feynman gauge the gluon covariance is $\delta_{\mu\nu}/\widehat k^2$. The two minus signs from this inverse expansion and the two anti-Hermitian colour generators cancel in the exchange term. The scalar projection is one quarter of the spin trace. After stripping $2g^2$, the quadratic vertex gives $2/\widehat k^2$. The scalar in the two-vertex term is
$$
 \frac{\sum_{\mu\,\mathrm{axes}}[W(k)\cos k_\mu-\sin^2 k_\mu]}
 {\widehat k^2\big(W(k)^2+\sum_{\mu\,\mathrm{axes}}\sin^2 k_\mu\big)}
 =\frac{2}{W(k)^2+\sum_{\mu\,\mathrm{axes}}\sin^2 k_\mu}-\frac1{\widehat k^2}.
$$
Indeed $\sum_{\mu\,\mathrm{axes}}\cos k_\mu=4-W(k)$ and $4W(k)=2\widehat k^2$. For covariant gauge parameter $\xi$, the longitudinal change in the covariance is $-(1-\xi)\widehat k_\mu\widehat k_\nu/(\widehat k^2)^2$. Since $\sum_{\mu\,\mathrm{axes}}\widehat k_\mu V_\mu=-\mathrm iD_W(k)$, the exchange change is $(1-\xi)/(2\widehat k^2)$ and the quadratic vertex change is its negative. The colour one-point function vanishes by global adjoint invariance. The Pfaffian's linear variation vanishes by the trace of a single adjoint generator. Its order-two vacuum term cancels in the normalized two-point function. There is no closed Majorana-loop factor in this open propagator coefficient.

The order-$g^2$ additive inverse-mass shift divided by $g^2$ is therefore exactly
$$
 2\int_{[-\pi,\pi]^4}\frac{d^4k}{(2\pi)^4}
 \left[\frac1{\widehat k^2}
 +\frac{2}{W(k)^2+\sum_{\mu\,\mathrm{axes}}\sin^2 k_\mu}\right].          \tag{1}
$$
The averages of the two denominators are $8$ and $20$, respectively: the mean of $W^2$ is $16+4/2=18$ and that of the sine-square sum is $2$. Strict Jensen convexity in (1) already gives $2(1/8+2/20)=9/20$ as a strict lower bound. At the running test mass the coefficient of $g^2$ in the resulting scalar is therefore greater than $9/20-3/25=33/100$. This compares the locations of the test and the pole counterterm at one loop. Taniguchi found the same additive correction in the axial and SUSY Ward–Takahashi insertions to the numerical precision of that calculation. The bare cancellation mass has negative sign in the convention $D_W(m)=D_W(0)+m$. [Taniguchi, (IV.17), (V.13), (V.35) and Table II](https://arxiv.org/abs/hep-lat/9906026)

## Exact cubature bounds

Under Brillouin-zone averaging the four variables $v_\mu=1-\cos k_\mu$ are independent, represented by $1-\cos(\pi t)$ with $t$ uniform on $[0,1]$. The two denominators are $2\sum_\mu v_\mu$ and $2\sum_\mu v_\mu+2\sum_{\mu<\nu}v_\mu v_\nu$, where the sums run over axes and unordered pairs of axes. Each denominator is positive and affine in any one variable away from the joint origin. For $a,b>0$, integrating the fourth variable gives $\int_0^1 [a+b(1-\cos\pi t)]^{-1}dt=[a(a+2b)]^{-1/2}$ by the tangent half-angle substitution. For the two terms $a$ is the three-axis version of its denominator and $b$ equals $2$ or $2(1+v_1+v_2+v_3)$.

Partition each of the remaining $t$ intervals into $n$ equal cells, $n$ a power of two. In each variable the integrand is decreasing and separately convex as an average of reciprocals of positive affine functions. Iterated Jensen gives a lower rule at the three conditional means. Iterated linear interpolation between endpoint values of $v$ gives an upper rule, with weights determined by the same means. On a cell $[j/n,(j+1)/n]$ the conditional mean of $v$ is
$$
 1-\frac{n}{\pi}\left[\sin\frac{(j+1)\pi}{n}-\sin\frac{j\pi}{n}\right].
$$
Only the corner cell touches the singular vertex. Since $v\ge2t^2$, both integrated reciprocals are bounded by $1/(4\max(t_1,t_2,t_3))$. With the factors in (1) the whole corner costs at most $9/(4n^2)$, by integrating the minimum enclosing cube's volume element $3t^2dt$. Keep finite endpoint contributions and add this bound in the upper sum. The program generates all cosine nodes by certified dyadic half angles, encloses $\pi$ by the alternating Machin formula, and uses integer square roots and outward rounding on every remaining operation. The default $n=128$ run encloses (1) strictly between $6513635/10^7$ and $6516440/10^7$. The 32-core cluster replay at $n=512,1024,2048$ returned nested bounds. At $n=2048$ it gives
$$
 6514278/10^7<c_W<6514296/10^7,\qquad
 26057112/10^7<b_{\rm pole}<26057184/10^7,
$$
where $c_W$ is the coefficient (1) and $b_{\rm pole}=4c_W$ uses stiffness units. The job exited zero with worker SHA-256 `d3c59e66068d16b4556aa4d2163386f7b4520210414012955635239112f27b66`. The earlier projected Ward calculation also identifies $c_W$ in its exchange and tadpole subgraph at physical separation. [Separated subgraph and omitted terms](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/mass_root/separated_ward_self_energy.md) [Integer replay](check_one_loop_mass.py)

For the first antiperiodic external momentum the separate finite-volume calculation gives convergence of the one-loop coefficient at every running test mass with the stated rate. In the actual signed thermal ensemble on compatible even mesobox tilings its locally double-amputated scalar converges in $g_N^2$ units to $c_W$ at every fixed strict $b<b_{\rm pole}$ over $-b/\beta\le m\le0$. Its bare-plus-measured value has lower limit at least $(b_{\rm pole}-b)/4$ in these units. A diagonal choice approaches $b_{\rm pole}$ and gives local mass residual $o(g_N^2)$. The physical $N/3$ Ward separation and its units are distinct. [Thermal momentum estimate](../reviews/one_loop_thermal_scalar.md)

If the coefficient of the original finite-torus Ward mass at the prescribed large-distance separation agreed with (1), with a remainder $o(g_N^2)$ uniformly in the searched masses, no bare mass in $[-3g_N^2/25,0]$ would cancel that term at all sufficiently large $N$. The required matching and uniform remainder are open. The fixed cap $|m|\le1/2592$ eventually contains every constant multiple of $g_N^2$ as $N\to\infty$; the present obstruction is to locating the perturbative pole in the narrower forest-controlled window. No additive mass is subtracted from the original Ward definition in this calculation.
