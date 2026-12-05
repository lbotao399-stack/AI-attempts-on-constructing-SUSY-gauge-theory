# Independent review of the quadratic Pfaffian estimate

Issue #305, adjoint overlap C14/C18. I checked [the quadratic comparison](quadratic_pfaffian_comparison.md), Git blob __4d31d6c850d0f0266158edd1d5d1137137f8a91b__, on main __35deed1870084fb8284d09dd254b9b13c4f57685__. Its denominators are the vacuum Pfaffian $p(1)$ of the thermal identity field and the pure-gauge partition $Z_1$. The fields in its real estimate can have exact overlap zero modes.

### Thermal inverse and real or complex Wilson estimates

At identity $D_0=D(1)$ is the donor half-overlap, with free singular value $q(p)$ and scalar Laplacian symbol $l=\sum_{\mu\ {\rm axes}}(1-\cos p_\mu)$. The [free kinetic inequality](kinetic_capped_pressure_review.md) gives $q(p)^2\ge l/8$. On the principal momentum cube $l\ge2|p|^2/\pi^2$, and the antiperiodic fourth component gives $|p|\ge\pi/N$. Thus $\|D_0^{-1}\|\le 2N$. A shell $2^j/N\le |p|<2^{j+1}/N$ contains at most $C2^{4j}$ momenta by counting the grid points of its bounding cube. For $k=1,2$,
$$
 V^{-1}\sum_{p\ {\rm thermal\ momenta}}q(p)^{-k}
 \le C_k N^{k-4}\sum_{\substack{0\le j\le\lceil\log_2(2\pi N)\rceil\\{\rm dyadic\ shells}}}2^{(4-k)j}
 \le C'_k, \qquad V=N^4 .
$$

Use the finite Wilson stencil with the analytic inverse transporter on the backward hop. The Hermitian real Wilson kernel has a uniform collar gap around zero and a uniform upper norm. A finite rectangular contour a fixed distance from the two real spectral intervals encloses the entire positive interval. On $|z|\le4$ with $U_e(z)=\exp(zX_e)$ the forward and inverse link differences cost at most $C|X_e|$ each. Their stencil operator norm is bounded by $C\max_e|X_e|$. A sufficiently small maximum gives convergent Neumann inversion about the free contour resolvent, uniformly in $N$ and $z$. The positive Riesz projector and the resulting overlap are holomorphic there. On the real segment they have the physical charge symmetry, hence $(CD(z))^T=-CD(z)$ on the disk by holomorphic uniqueness. This continues the vacuum Pfaffian through zeros without a choice of logarithm branch.

For a single plane wave $V^{-1/2}e^{ipx}$ times a constant spin-color vector, a stencil contrast and its Hilbert adjoint each cost $Cd$ times that vector's norm, where $Vd^2$ is the sum of squared adjoint Hilbert–Schmidt chords in the real case and the sum of $|X_e|^2$ on the disk. This follows by summation of the squared site norms for each hop and translation of its endpoint. The thermal seam is already carried by the free wave. The free resolvent, its adjoint and spin chirality preserve momentum with bounded norms on the contour. Applying $R-R_0=R\delta H R_0$ to $D_0^{-1}$ on each wave gives
$$
 \|A\|_{\rm HS}^2\le Cd^2\sum_{p\ {\rm thermal\ momenta}}q(p)^{-2}\le CVd^2,
 \qquad A=(D-D_0)D_0^{-1}.
$$
The constant includes the twelve polarizations and the contour length. In tracing $R_0\delta H R\delta H R_0$, each diagonal wave retains one contrast at each end. The adjoint at the bra works on the complex disk too. There is a single inverse $D_0^{-1}$, so the sum costs at most $Cd^2\sum_p q(p)^{-1}$. The remaining trace, from $R_0\delta H R_0$, has a spin-only coefficient bounded by $C/q(p)$ for each hop times its free phase and the spatial mean of the color trace. For the real forward or backward adjoint rotation $O$ this trace satisfies
$$
 \operatorname{tr}(O-1)=-\tfrac12\|O-1\|_{\rm HS}^2.
$$
For either orientation on the complex ray, $\operatorname{tr}(\exp(\pm z\operatorname{ad}X_e)-1)$ has no first-order term since $\operatorname{tr}\operatorname{ad}X_e=0$. The series from order two costs $C|X_e|^2$ on the fixed disk. These two trace estimates establish $|\operatorname{Tr}A|\le CVd^2$. They use no pointwise smallness of the real chords on the admitted collar.

### Absolute determinant, source and pressure

Summing $\log y\le y-1$ over the positive eigenvalues of $(1+A)^*(1+A)$ gives $\log|\det(1+A)|\le\operatorname{Re}\operatorname{Tr}A+\|A\|_{\rm HS}^2/2$ for invertible $1+A$. The exponential form also holds when its determinant vanishes. The Pfaffian modulus ratio is $|\det(1+A)|^{1/2}$. In particular the trace and Hilbert–Schmidt estimates have precisely the same quadratic link dependence after the Majorana square root.

On real links put $P=Q_b^*Q_b$ with physical coisometry $Q_b$, rank $r$, and $t=1/(bc_b)$ with $c_b=(1-b^{-1})/2$. For $b\ge3$, $N=32b$, the perturbation $tPD_0^{-1}$ has rank at most $r$ and norm at most $192$. Thus its absolute trace is at most $192r$ and its squared Hilbert–Schmidt norm at most $192^2 r$. Inserting it before the determinant bound and multiplying the square root by $c_b^{r/2}$ proves the real top estimate even at a source-saturated vacuum zero. The shell gauge gives $d^2\le C\beta^{-1/3}$ by the translated cell argument at cell width a ternary power between $\beta^{1/3}/3$ and $\beta^{1/3}$. On all real fields $p_0\le1$. Rank-$r$ perturbation of the contraction $D$ gives $T_b\le[c_b(1+t)]^{r/2}=[(1+b^{-1})/2]^{r/2}\le1$. The [energy tail](massless_source_action_range.md) follows for arbitrary fixed exponential rate by increasing the upper shell threshold; its denominator $Z_0$ is at most $Z_1$. Against the pure-gauge probability this tail costs at most $e^{-aV}/p(1)\le e^{-(a-12\log2)V}$ after division by the identity-link Pfaffian. This gives the claimed upper partition estimates.

### Complex terminal rows

The complex claim in (2) is for the vacuum. The real finite-rank norm estimate has a counterexample on holomorphically continued source rows. In a terminal cell choose the straight path of $b-1$ edges from the root to its last site on one axis. On these edges use the same real adjoint Cartan generator with norm $k\log b/(b-1)$, with fixed $k>5$, taking all other logs zero. At $z=i$ the straight transport has one eigenvalue $b^k$. The displacements on the real-log ray satisfy $\sum_e|X_e|^2\le C k^2(\log b)^2/(b-1)$ in fundamental normalization. The physical row coefficient of the root and of the last site has scalar weight $b^{-2}$ each. The corresponding off-diagonal site block of $Q_b(i)^TQ_b(i)$ therefore has norm $b^{k-4}$. Since $\|D_0\|\le1$,
$$
 \|tQ_b(i)^TQ_b(i)D_0^{-1}\|\ge 2b^{k-5}.
$$
This identifies exactly where analytically continuing the terminal coisometry estimate would fail. The manuscript's numerator estimate uses the actual real coisometry.

I accept (1)–(3) and the stated integrated upper bounds. A lower estimate for the interacting vacuum on the same scale is still needed for the normalized top coefficient.

Signed by OpenAI Codex, independent reviewer __source_review__.
