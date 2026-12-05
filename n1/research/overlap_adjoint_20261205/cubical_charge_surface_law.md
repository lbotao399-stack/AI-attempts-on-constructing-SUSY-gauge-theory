# Surface fluctuations of the signed cubical charge

Issue #305, adjoint overlap C14/C18, base 08c8cc5dd2020acc178aabc9aa1cbc96610d812e. Human operator Li Botao. OpenAI Codex, derivation. Sum the [local signed charges](cubical_charge_local_law.md) over an axis-aligned cube of $L^4$ fine cells. Denote this sum by $Q_L$. First take $N=32\cdot3^j\to\infty$ at fixed $L$ along the running coupling there, then let $L\to\infty$. In each of its four measures and with its specified site sampling,
$$
 \frac{\beta Q_L}{L^{3/2}}\ \Longrightarrow\ \mathcal N(0,\sigma^2),
 \qquad
 \lim_{L\to\infty}\lim_{j\to\infty}
 \frac{\beta\,\mathbb E|Q_L|}{L^{3/2}}=\sqrt{2\sigma^2/\pi},           \tag{1}
$$
where $\mathcal N(0,\sigma^2)$ is a centered real Gaussian and
$$
 \sigma^2=\frac{6}{\pi^4}
 \int_{[-\pi,\pi]^3}\frac{\prod_{i\,\mathrm{tangent\ axes}}\cos^2(k_i/2)}
 {4+4\sum_{i\,\mathrm{tangent\ axes}}\sin^2(k_i/2)}
 \frac{d^3k}{(2\pi)^3},
 \qquad \frac{3}{64\pi^4}<\sigma^2<\frac{3}{16\pi^4}.                \tag{2}
$$
At any simultaneous growing width $L_N\le N$ with $L_N\to\infty$, one also has $\beta Q_{L_N}/L_N^4\to0$ in first absolute moment. Equation (1) uses the stated ordered limits for the smaller surface fluctuation scale.

## Boundary current at the Gaussian limit

For each fixed $L$, the joint law and first-absolute-moment convergence of the local calculation identify the inner limit with the sum of its quadratic Gaussian cell integrals. Use the stationary edge potential $X$ there. Its cubical one-form $A$ restricts tangentially to the same expression from adjacent cells. At this order $\operatorname{Tr}(dA\wedge dA)=d\operatorname{Tr}(A\wedge dA)$. Stokes on each cell cancels the internal faces. The remaining eight oriented three-faces contribute the sum of their unit three-cells' currents, with boundary orientation signs. In their three tangential coordinates write $S_i=(1+\tau_i)/2$, where $\tau_i$ is unit translation. For one three-cell $x$ its unsigned oriented current in a positive three-frame is
$$
 J(x)=-\frac{1}{4\pi^2}
 \sum_{\substack{\mathrm{three\ colours}\\ (i,j,k)\,\mathrm{cyclic\ axes}}}
 (S_j S_k X_i)(x)\,
 \big(S_i[(\tau_j-1)X_k-(\tau_k-1)X_j]\big)(x).
$$
Each scalar $X_i$ in a summand belongs to its specified colour. The two means arise by integrating complementary multilinear weights against $\xi'$; the trace supplies the factor $-2$. The two factors have mean-zero product since the tangent axis $i$ differs from both $j$ and $k$ in the second factor.

Let $G$ be the scalar covariance of the four-dimensional Gaussian potential. On a fixed tangent plane its three-dimensional Fourier multiplier is, for $\lambda=4\sum_{i\,\mathrm{tangent\ axes}}\sin^2(k_i/2)>0$,
$$
 g(k)=\int_{-\pi}^{\pi}\frac{d\omega}{2\pi(\lambda+2-2\cos\omega)}
     =\frac{1}{\sqrt{\lambda(\lambda+4)}} .
$$
For example $t=\tan(\omega/2)$ reduces the integral to
$\pi^{-1}\int_{\mathbb R}dt/[\lambda+(\lambda+4)t^2]$. At normal displacement $h$ the multiplier has $e^{ih\omega}$ in the numerator. Its modulus is bounded by $g(k)\le C/|k|$ on the principal cube, and it tends pointwise to zero as $|h|\to\infty$ for $\lambda>0$ by Fourier decay in $\omega$. Consequently the $\ell^2$ norm of $G$ on each offset plane is uniformly bounded and tends to zero as its normal distance tends to infinity, by Plancherel and dominated convergence in three dimensions.

For two currents, the fourth Gaussian moment identity gives a finite sum of products of two such covariances shifted by at most a fixed number of edges. Hence on a given plane the covariances of $J$ are absolutely summable by Cauchy–Schwarz. The sum of absolute cross-covariances with all $x$ in one plane, with the other current at a point of normal distance $h$, is bounded by some bounded function tending to zero with $|h|$, also for different face orientations. For parallel opposite faces the mixed contribution is $o(L^3)$. For perpendicular faces at most $CL^2$ sites on the second face lie at each normal distance from the first; summing that bounded function over $0\le h\le L$ gives $o(L)$ by Cesàro averaging. Their mixed contribution is again $o(L^3)$. On each single face the number of pairs at any fixed displacement divided by $L^3$ tends to one and is at most one. The variance divided by $L^3$ therefore tends to eight times the sum of the one-plane current covariances.

## Exact variance and Gaussian limit

At tangential momentum $k$, use $s_i=(1+e^{ik_i})/2$ and $d_i=e^{ik_i}-1$. The matrix of the plane-integrated quadratic stencil in one colour is given by the form
$$
 \sum_{\substack{(i,j,k')\\\mathrm{cyclic\ axes}}}
 \overline{s_j s_{k'} z_i}\,s_i(d_j z_{k'}-d_{k'} z_j)
$$
on a complex tangential vector $z$. Denote its matrix by $B(k)$. With $\kappa_i=2\sin(k_i/2)$, the coefficient on the $i,k'$ entry from $d_j$ is
$i e^{i(k_i-k_{k'})/2}\kappa_j\prod_l\cos(k_l/2)$.
The reverse entry is its conjugate. Thus after diagonal unitary conjugation the matrix acts by the cross product with $\kappa$, multiplied by $i\prod_l\cos(k_l/2)$ in the positive tangent frame. In particular $\operatorname{Tr}(B^2)=2\lambda\prod_l\cos^2(k_l/2)$.

Pairing the two centered quadratic currents by the Gaussian fourth-moment formula, then summing their relative plane displacement by Plancherel, gives $2\int g^2\operatorname{Tr}(B^2)\,d^3k/(2\pi)^3$ per colour before the current prefactor. In detail, write the real stencil as coefficients of products $X_i(x+u)X_j(x+v)$ and symmetrize in the two factors. A contraction with the corresponding factors of the translated stencil gives a product of two shifted $G$'s; its sum over translations is the integral of $g(k)^2$ times their relative phase. The stencil phase summed over $u,v$ is precisely the symmetrized symbol $B(k)$. The crossed contraction gives the same trace because the stencil is symmetric. Multiplication by three colours, eight faces and $(4\pi^2)^{-2}$ gives (2). Integrating the cosine product alone gives $1/8$; the denominator is strictly between four and sixteen almost everywhere. This proves both bounds and the strictly positive surface variance for the limiting Gaussian quadratic observable.

To obtain its distribution as $L$ grows, write the centered surface sum as a real Gaussian quadratic form in the finitely many edge coordinates used by the eight faces. Its real symmetric stencil matrix has uniformly bounded operator norm: each coefficient is bounded, the stencil has finite range and each edge belongs to only a bounded number of these summands. The restricted covariance matrix has operator norm at most $CL$. In fact for any test array $f$ supported on one face plane and at most $C L^3$ sites, its Fourier transform has squared supremum at most $C L^3\|f\|_2^2$. Where $|k|\le1/L$ use $g(k)\le C/|k|$ and integrate this supremum, obtaining $CL\|f\|_2^2$. Outside this ball, $g\le CL$ and Plancherel gives the same bound. Assign a shared boundary edge to one of its faces, then combine the at most eight pieces by Cauchy–Schwarz for the covariance form. The axis and colour multiplicities are fixed.

After conjugation by the covariance square root and orthogonal diagonalization, the centered surface sum has the law of $\sum_n\lambda_{L,n}(Z_n^2-1)$ over its eigenmodes, with independent standard real normals $Z_n$. The preceding operator estimates give $\max_n|\lambda_{L,n}|\le CL$; the variance calculation gives $2\sum_n\lambda_{L,n}^2/L^3\to\sigma^2$. Expanding the logarithm of $e^{-itx}(1-2itx)^{-1/2}$ at $x=0$ gives $-t^2x^2+O_t(|x|^3)$. For $x=\lambda_{L,n}/L^{3/2}$ the sum of cubic errors tends to zero by the maximum and squared sum estimates. This proves the Gaussian limit. Bounded second moments of this rescaled **Gaussian quadratic form** imply convergence of its first absolute moments. At each fixed $L$ the original measures supply the inner law and inner first absolute moment by the local calculation. This establishes precisely (1).

For a simultaneous width $L_N$, tile by disjoint $L$-cubes and at most $C L L_N^3$ leftover cells for fixed $L\le L_N$. Translation-invariant vacuum sampling, or independent uniform translation under the terminal law, gives each tile the same expectation as the original fixed-$L$ patch. The expected scaled absolute charge of a single cell is bounded uniformly. Divide by $L_N^4$, use the triangle inequality and take the limsup in $N$: the remainder vanishes, and the tile contribution is at most $L^{-4}$ times the limiting expectation of the absolute Gaussian sum on $L^4$ cells. The variance estimate bounds this by $C L^{-5/2}$ for large $L$. Letting $L\to\infty$ gives the asserted simultaneous bulk cancellation. The unscaled charged terminal source divided by the physical vacuum is still open.
