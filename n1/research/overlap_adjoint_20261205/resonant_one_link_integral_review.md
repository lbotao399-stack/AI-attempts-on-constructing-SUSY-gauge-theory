# Independent review of the one-link integral at thermal resonance

Issue #305, C14. Reviewed the one-link and terminal normalization clauses of [the resonant sparse-link integral](resonant_sparse_links.md), Git blob `5eda3af42198b71da9a6d4f00d37ec2ee0fbc02e`, SHA-256 `d4d047f2b49d15a63c4a624a1cab24dd4349371ad1d3dc0d8deba06aba14fc1c`.

**Terminal density at the resonant input.** Let $D_0$ be the flat overlap at exact cancellation of the thermal seam in the two charged colors, and let $\Pi$ be its eight-dimensional null projection. The neutral color has the thermal gap, while the nonzero charged momenta are at least $2\pi/N$ from zero. Thus the normal matrix $D_\#=D_0+\Pi/N$ has least singular value at least $c/N$. Set $B=|D_\#|^{-1/2}$ and $p_\#=|\det D_\#|^{1/2}$. Each null vector is covariantly constant on every block cell. The true row operator $Q_*$ is isometric there, and its orthogonal projection $P_*=Q_*^*Q_*$ acts as identity on the null space. By selfadjointness the projection reduces this space. [Resonant Fourier modes and block averages](terminal_thermal_holonomy.md)

For $t=1/(bc_b)$, the normalized star matrix $B(D_0+tP_*)B$ is $Nt$ times identity on the null space. On its complement it is the polar unitary $U$ of $D_0$ plus $A=tB(1-\Pi)P_*(1-\Pi)B\ge0$. Accretivity of the polar unitary and its inverse follows from the free overlap circle. Here $\operatorname{rank}A\le r$ and $\|A\|\le C tN\le C'$ at fixed terminal resolution. The determinant lemma gives $|\det(U+A)|=|\det(1+A^{1/2}U^{-1}A^{1/2})|$, which is between one and $\exp(\|A\|_1)$ by accretivity and the trace bound. Woodbury's identity also shows $\|(U+A)^{-1}\|\le 1+\|A\|$ because the last resolvent has norm at most one. The full star matrix therefore has uniformly bounded inverse. In particular $T_*/p_\#=c_b^{r/2}(Nt)^4|\det(U+A)|^{1/2}$ stays between strictly positive constants, since $Nt=32/c_b$.

**Changing the single link.** For any unit site, spin and color coordinate vector $e$, the Fourier shell count gives $\|Be\|\le C$ uniformly. In the squared norm the zero slot contributes at most $8N/N^4$. Below a fixed free momentum radius the nonzero inverse singular symbol is bounded by $C/|q|$, with the Fourier amplitude of a site vector equal to $N^{-2}$. The four-dimensional dyadic sum of $N^{-4}/|q|$ is bounded; the complementary symbol is bounded. This estimate also applies to the kernel-pinned charged colors with their site phases.

Changing the marked fundamental link to $g=\exp(i\theta\mathbf n\cdot\boldsymbol\sigma)$ changes the Hermitian Wilson stencil only on its two endpoint fibers, with norm bounded by $C\theta$ near zero and by $C$ elsewhere. Both endpoint fields have a uniform Wilson contour gap wherever the gauge weight is supported. The resulting overlap change is an integral of two Wilson resolvents sandwiching the changed stencil. Each resolvent has exponential site columns about either endpoint, by conjugating its finite-range Wilson stencil with $\exp(\mu d_N)$ for small fixed $\mu$. Expanding in site matrix units and using the bounded $B$ columns therefore gives $\|B(D_g-D_0)B\|_1\le C\theta$ near zero and a uniform bound on the supported link cap. For the actual row operator $Q_g$ each of the directed hierarchical transport paths can traverse this marked bond at most once. The transported matrix change is at most $C\theta$ near zero. The normalized cell weights and disjoint cells give $\|Q_g-Q_*\|\le C\theta$ and hence $\|P_g-P_*\|\le C\theta$. Since the projection difference has rank at most $2r$ and $t\|B\|^2\le C$, its contribution to the normalized trace norm is at most $C_r\theta$. On the full supported set use the uniform coisometry bound for the rows. [Hierarchical row paths](uv20_exact_blocking.md)

The normalized terminal matrix thus differs from the star by trace norm at most $C_r\theta$ near zero and by $C_r$ everywhere on support. Multiplying by the bounded star inverse and applying the power series of the matrix log when $\theta$ is small gives $T_b(g)/T_*=1+O_r(\theta)$, uniformly in $N$ and the axis direction. The determinant upper bound by the exponential trace norm gives $T_b(g)\le C_rT_*$ on the full supported set. An outgoing singular lift is included in this last bound.

**Haar integral and neighboring exteriors.** Exactly six faces contain the marked bond; each face product is conjugate to $g$ or $g^{-1}$ since all other spatial links are identity and the initial temporal holonomy is constant. The gauge weight conditional on the remaining links is consequently proportional to
$$
 \sin^2\theta\,w(\theta)^6 e^{-6\beta(1-\cos\theta)}
 \,d\theta\,\frac{d\Omega}{4\pi},\qquad 0\le\theta\le\pi ,
$$
where $w$ is the smooth central positive collar near identity, and $d\Omega$ is area measure on the unit sphere of axes. The constant Haar radial factor cancels in the expectation. Scaling $v=\sqrt\beta\,\theta$ and using $1-\cos\theta\ge 2\theta^2/\pi^2$ provides an integrable Gaussian bound for the normalization and fourth radial moment. Positivity of $w(0)$ ensures a nonzero limit of the scaled normalization. Thus
$$
 \lim_{\beta\to\infty}\beta^2\langle\theta^4\rangle
 =\frac{\int_0^\infty v^6 e^{-3v^2}\,dv}
        {\int_0^\infty v^2 e^{-3v^2}\,dv}
 =\frac5{12},\qquad
 \int n_3^4\frac{d\Omega}{4\pi}=\frac15 .
$$
The requested angularly resolved constant is $1/12$. The measure outside any fixed neighborhood of $\theta=0$ is exponentially small after normalization, including any admitted component near $-1$. The uniform small-angle vacuum expansion $p(g)/p_\#=N^{-12}\theta^4(n_3^4+o(1))$ from the [one-link spectral calculation](resonant_one_link_spectral_review.md) and the uniform supplementary bound $p(g)\le C N^{-12}p_\#$ on the supported set then give $\langle p(g)\rangle=N^{-12}p_\#\beta^{-2}(1/12+o(1))$. The uniform terminal upper bound and local variation give $\langle T_b(g)\rangle=T_*(1+o(1))$. This calculation uses the supplied vacuum expansion as its spectral input.

At each fixed sufficiently large $N$ the two unnormalized conditional integrals are continuous in the exterior links. The cutoffs carry zero weight off their admitted support; on their closed support the Wilson sign retains its uniform gap and all densities are continuous and bounded. Compact Haar integration gives the claimed continuity. The exterior vacuum marginal density at the resonant point is strictly positive by the denominator estimate. Therefore the large ratio persists, with any fixed smaller factor, on a full open set of exterior links with positive exterior vacuum marginal probability at that cutoff. Its conditional-ratio essential supremum is at least $c N^{12}\beta^2$. This lower bound for the essential supremum does not require a cutoff-independent probability for that neighborhood.

**The two conditional probability laws.** At the exact exterior put $y=\sqrt\beta\,\theta\mathbf n$ in $\mathbb R^3$. With respect to $d^3y$, the normalized gauge-only density is proportional to
$$
 \mathbf1_{|y|\le\pi\sqrt\beta}
 \left[\frac{\sin(|y|/\sqrt\beta)}{|y|/\sqrt\beta}\right]^2
 w(|y|/\sqrt\beta)^6
 \exp[-6\beta(1-\cos(|y|/\sqrt\beta))].
$$
After normalization it converges pointwise and in $L^1$ to $f(y)=(3/\pi)^{3/2}e^{-3|y|^2}$ by the preceding Gaussian majorant. Multiplying by $T_b(g)/T_*$ preserves this $L^1$ limit by boundedness and pointwise convergence. Multiplication instead by $\beta^2N^{12}p(g)/p_\#$ changes the pointwise limit to $y_3^4 f(y)$. Fix a sufficiently small positive angle $\delta$. On $\theta\le\delta$ the resulting density is bounded by $C |y|^4 e^{-c|y|^2}$. On $\theta>\delta$ its integral is bounded by $C\beta^2\int_{|y|>\delta\sqrt\beta}e^{-c|y|^2}\,d^3y$, which tends to zero. This proves $L^1$ convergence also for the rescaled vacuum density. Its limiting integral is $1/12$. Dividing by the respective normalizing integrals yields total-variation convergence to $f$ for the full terminal top and to $12 y_3^4 f$ for the vacuum.

I accept the star normalization, the single-spatial-link coefficient $12$ in the physical integral ratio, both total-variation limits, and the essential-supremum conclusion with the stated exterior marginal.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
