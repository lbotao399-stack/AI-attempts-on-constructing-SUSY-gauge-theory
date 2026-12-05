# Identical local Wilson limits with opposite massless-source behavior

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. There are two sequences of admitted thermal gauge fields on the original $N=32\cdot3^j$ family with the following properties.

* At a uniform fine site, every fixed finite tuple of based Wilson loops has the same rescaled Gaussian law in the limit as under the [original massless vacuum](running_local_wilson_law.md), tested against bounded continuous functions invariant under common conjugation. Both sequences also have $\beta E_{\rm el}/V,\beta E_{\rm mag}/V\to9/4$, where $V=N^4$.
* On the first sequence the [compensated mass ratio](compensated_massless_endpoint.md) $G_3(1/N)/p_0$ and the complete terminal ratio $T_B/p_0$ are bounded uniformly. On the second, $p_0=0$ and $T_B>0$ at every sufficiently large cutoff. Here $B=N/32$ is the original physical blocking width.

These are deterministic sequences. The random site samples the empirical distribution of a given field.

### Constructing the neutral sequence

Take $L=4\cdot3^{\lfloor\log_3(\beta)/8\rfloor}$ at sufficiently large $N$, with the original $\beta=4\log N/K_0$. This divides $N$, grows without bound and satisfies $L\sqrt{\log L/\beta}\to0$. In a periodic $L^4$ cell use independent real Gaussian edge potentials for each direction and each of the three colours. In each such coordinate their stationary spatial covariance is
$$
 K_L(z)=\frac1{L^4}\sum_{\substack{k\ne0\\{\rm periodic\ cell\ momenta}}}
 \frac{e^{ik\cdot z}}{\sum_{\mu\ {\rm axes}}4\sin^2(k_\mu/2)} .
$$
The three coordinates multiply the fundamental anti-Hermitian Pauli matrices with the operator-norm convention of the local Wilson law. Denote the resulting link log by $X_\mu(x)$. Enforce inversion using
$$
 Y_\mu(x)=\frac{X_\mu(x)-X_\mu(-x-\hat\mu)}{\sqrt2},
 \qquad U_\mu(x)=\exp[Y_\mu(x)/\sqrt\beta].
 \tag{1}
$$
Spatial repetitions give the fine torus field. In (1) the site $x$ lies in the four-dimensional periodic cell; all four axes, including time, are repeated. The spin seam remains the original separate antiperiodic seam. The diagonal covariance $K_L(0)$ is uniformly bounded, by summing $1/|k|^2$ on four-dimensional momentum shells. A Gaussian union bound over the $12L^4$ real coordinates therefore gives $\max_{x,\mu}|Y_\mu(x)|\le C\sqrt{\log L}$ with probability tending to one for a sufficiently large fixed $C$. On this event the [inversion-periodic gap theorem](inversion_periodic_thermal_gap.md) applies, with $L\delta\to0$. It supplies both massless ratio bounds.

Here are details of the empirical convergence in this construction. For each fixed displacement $z$, $K_L(z)$ converges to the inverse discrete Laplacian Fourier integral in the [local Wilson law](running_local_wilson_law.md): the omitted region of momentum radius $\eta$ costs at most $C\eta^2$ in the limiting integral and $C(\eta+1/L)^2$ on the grid. Parseval on the finite cell also gives
$$
 \frac1{L^4}\sum_{z\ {\rm cell\ sites}} |K_L(z)|^2
 =\frac1{L^8}\sum_{\substack{k\ne0\\{\rm periodic\ cell\ momenta}}}
   \left(\sum_{\mu\ {\rm axes}}4\sin^2(k_\mu/2)\right)^{-2}
 \le C\frac{1+\log L}{L^4}.
$$
The original array $X_\mu(x)$ and the reflected array $-X_\mu(-x-\hat\mu)$ separately have the same translation-invariant covariance. For any finite list of edges near a uniform site $x$, their cross covariances are $K_L(2x+z)$ up to signs or are zero, with finitely many fixed offsets $z$. The map $x\mapsto2x$ has fibers of size at most sixteen. Parseval therefore makes these cross covariances tend to zero in site probability. By (1) the resulting finite Gaussian covariance tends to the original unrestricted covariance. For two independently sampled sites $x,x'$ the between-list covariances are also negligible in site-pair probability, since $x-x'$ and $x+x'$ are each uniform. The single-site and the two-site Gaussian expectations of a bounded continuous test thus converge to its limiting expectation and the square of that expectation for the product test. This proves convergence in mean square of the empirical test average over sites. The same argument applies to degree-two face energies using Gaussian moments up to order four and the uniform covariance bounds.

Linearizing a fixed loop product at the identity gives the signed sum of its $Y$ edges, with the shift of base for an inverse edge. In $\sqrt\beta(U_\gamma-1)$ the uniform remainder on the high-probability maximum event is at most $C_\gamma\log L/\sqrt\beta$. Pairing the edge covariance with these signed currents gives precisely equation (1) of the local Wilson law, including independent colours. For the energy use $1-\operatorname{Tr}U_f/2=\|1-U_f\|^2/2$. Replacing $\beta$ times the deficit by one half the squared linear curl has error at most $C(\log L)^{3/2}/\sqrt\beta$ on the same event. Each colour curl of one elementary plaquette has variance $1/2$; thus each orientation contributes $3/4$ per site in rescaled units. There are three electric and three magnetic orientations. A countable convergence-determining class on each finite-dimensional tuple space, the countable set of finite paths, and both energy averages now give deterministic realizations for all cutoffs by diagonal selection: enforce the first finitely many tests to tolerances tending to zero slowly enough that their joint event still has positive probability, together with the maximum bound. This fixes the first sequence.

### A detected nonzero-index sequence with the same limits

Choose the following member of the smooth diagonal two-flux family of the [fixed-resolution saturation proof](fixed_resolution_saturation.md). In a periodic Landau gauge for each of the $12$ and $34$ planes, nonwrapping links have phases bounded by $2\pi/N$ and only $O(N^3)$ boundary links can have a larger angle. Explicitly in a plane $(i,j)$ take the $j$-link angle $2\pi x_i/N^2$ and the $i$-link angle $-2\pi x_j/N$ only at $x_i=N-1$, zero elsewhere, embedded diagonally with opposite fundamental phases. All fundamental plaquette angles in the two planes are $2\pi/N^2$ modulo $2\pi$. These links sample the constant-curvature Landau connection with the indicated transition in each plane. Its absolute adjoint index is eight at sufficiently fine cutoffs by the smooth index comparison. The curvature-only kernel detection estimate in the linked proof applies to this representative, giving $T_B>0$.

At each positive link left-multiply this flux field by $\exp[tY_\mu(x)/\sqrt\beta]$ from the first sequence. Along $0\le t\le1$ each plaquette chord changes by at most $4\max|Y_\mu|/\sqrt\beta$, by telescoping unitary transports. All collars stay strictly positive for sufficiently large $N$, and the Wilson gap preserves the index throughout. The fine Pfaffian therefore vanishes. The terminal lifted determinant is real analytic in $t$ on a neighborhood of this interval by the Wilson gap and the actual finite products in the blocking rows. Its value at zero is nonzero. Hence some $1-1/N<t_N\le1$ gives a nonzero determinant; the orientation gives $T_B>0$ there.

For a fixed tuple of loops, only $O_\gamma(N^3)$ starting sites see any of the large transition links. Elsewhere the difference between its loop matrices and those on the first sequence has norm at most $C_\gamma[N^{-1}+(1-t_N)\max|Y_\mu|/\sqrt\beta]$ by telescoping. After multiplication by $\sqrt\beta$ this tends to zero. Bounded tests at the exceptional sites have vanishing empirical weight, and bounded Lipschitz tests determine the distribution. For the energy, the rescaled chord at every exceptional site is at most $C(\sqrt\beta/N^2+\sqrt{\log L})$ by the plaquette bound along the path. Its squared contribution per site average is at most $C(1+\log L)/N$. Away from those sites the uniform rescaled chord change times the sum of the chord norms is at most $C(\sqrt\beta/N+\sqrt{\log L}/N)\sqrt{\log L}$, which tends to zero. Both energy limits follow. Thus all the specified local Wilson limits and both energies allow either a uniformly positive massless vacuum fraction or a fully saturated index sector. Their relative integrated weights remain the C14 question.
