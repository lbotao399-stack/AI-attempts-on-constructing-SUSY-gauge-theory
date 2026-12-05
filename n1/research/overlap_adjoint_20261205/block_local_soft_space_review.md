# Independent review of the local retained space and complementary gap

Issue #305, C14. Reviewed [the local retained-space theorem](block_local_soft_space.md), Git blob `666c46527434f41378e3ad3146ad34081ec70308`, SHA-256 `b3061dbc2e47791a81fbf11771cffd811af53a06b361d6aeb679348e94690845`. The fine thermal torus has $V=N^4$ sites and twelve spin-color coordinates per site. Partition it into aligned ternary cubes of side $\ell$ dividing $N$. On each cube keep only internal nearest-neighbor edges in the half-normalized covariant Laplacian. Put $a=\ell^{-2}$. The local curvature multiplier $W(x)$ is the one in [the plaquette form bound](plaquette_low_mode_count.md), including its prescribed neighborhood of the site.

**Uniform Neumann heat kernel.** Denote the internal-edge Laplacian on a cube by $L_B$. Its quadratic form is one half of the sum of squared covariant differences on the undirected internal edges, counted once. Write $L_B=4-M_U$. In $M_U$ each internal hop has positive coefficient $1/2$ multiplying its unitary spin-color transport and each stay at $x$ has the scalar coefficient $4-\deg_B(x)/2\ge0$. In the expansion of $e^{-vL_B}=e^{-4v}\exp(vM_U)$ each path has norm at most its scalar weight, including those touching reflecting boundary sites. Consequently the diagonal spin-color heat trace is bounded by twelve times the diagonal kernel for the scalar Neumann cube.

In the one-dimensional path of length $\ell$ the normalized constant is an eigenvector, and the other eigenvectors have entries $\sqrt{2/\ell}\cos[\pi j(x+1/2)/\ell]$ with eigenvalues $1-\cos(\pi j/\ell)$, $j=1,\ldots,\ell-1$ and $x=0,\ldots,\ell-1$. The reflective endpoint equations follow by matching each endpoint value to its exterior ghost value. Thus for $v>0$ its diagonal is at most
$$
 \ell^{-1}+\frac{2}{\ell}\sum_{j=1}^{\ell-1}e^{-2vj^2/\ell^2}
 \le \ell^{-1}+\sqrt{\frac{\pi}{2v}} .
$$
The final bound compares the decreasing positive Gaussian sum with its integral on the positive half-line. The cube scalar kernel is the product of these four kernels. For $A=L_B+\ell^{-2}$ we obtain
$$
 \operatorname{tr}_{\rm spin,color}e^{-vA}(x,x)
 \le 12v^{-2}(z+\sqrt{\pi/2})^4 e^{-z^2}
 \le C_H v^{-2},\qquad z=\sqrt v/\ell .
$$
For example $C_H=96(4/e^2+\pi^2/4)<300$ works by $(x+y)^4\le8(x^4+y^4)$ and $\sup_{z\ge0}z^4e^{-z^2}=4/e^2$. This controls long times including the scalar Neumann zero mode without a volume-dependent constant.

**Threshold count.** On the cube let $B_0$ denote multiplication by $W+a+\ell^{-2}$. The number of eigenvalues of $L_B-W$ at most $a$ equals the number of eigenvalues at least one of $B_0^{1/2}A^{-1}B_0^{1/2}$ by congruence and equality of nonzero squared singular spectra. This latter matrix is $K^*K$ for $(Kf)(v)=e^{-vA/2}B_0^{1/2}f$ in $L^2((0,\infty),dv)$ with lattice values. Split this operator by the input-site indicators of $v B_0(x)\le1/4$ and its complement. Positive heat contraction and integration in $v$ bound the first operator norm by $1/2$. The second has squared Hilbert–Schmidt norm bounded by
$$
 C_H\sum_{x\in B} B_0(x)\int_{1/(4B_0(x))}^{\infty} v^{-2}\,dv
 =4 C_H\sum_{x\in B}B_0(x)^2 .
$$
On every unit vector in the singular subspace of $K$ at threshold one or above, its second part has output norm at least $1/2$. Summing squared norms over an orthonormal basis gives at most $16 C_H\sum_{x\in B}B_0(x)^2$ modes, including eigenvalues equal to the original cutoff.

**Physical row space, symmetry and inverse.** At each cube take the span of these retained eigenvectors and the image of the adjoint of its actual block average $Q_\ell$. Each such average has twelve output coordinates, so at most twelve further dimensions are required per cube, irrespective of the overlap of the two ranges. For the orthogonal projection $P$ on the full retained span,
$$
 \operatorname{rank} P\le
 16 C_H\sum_{x\in\Lambda} (W(x)+a+\ell^{-2})^2+
       \frac{12V}{\ell^4}.
$$
The projection is supported separately in each block. Its data include the bounded plaquette neighborhood needed for $W$ at the block boundary. The internal Laplacian and averages are spin scalar with real adjoint color transports, and $W$ is real scalar. Site gauge changes conjugate each internal Laplacian; the averages transform at their input sites and their coarse roots. Spectral projections, sums of ranges and their orthogonal complements consequently transform covariantly and preserve chirality, charge matrix and spin reality. Even at a threshold crossing they are Borel functions of the links. Smoothness of these sharp spectral projections need not be assumed.

A vector $v$ in the range of $F=1-P$ is orthogonal to all retained eigenvectors on every cube. Thus the quadratic form of the direct sum of $L_B-W$ is at least $a\|v\|^2$. Reinstating discarded interblock edges adds the nonnegative form of the squared covariant differences. The full Laplacian $L$ satisfies $L-W\le14D^*D$ by the original overlap estimate. Finally for a vector in the range of $F$,
$$
 \operatorname{Re}\langle v,FDFv\rangle
 =\langle v,D^*D v\rangle\ge (a/14)\|v\|^2 .
$$
The identity uses the real part of the *full* $D$. No invariance under $D$ or normality of its compression is needed. The compressed matrix on that range has smallest singular value at least $a/14$ and is invertible there in finite dimension with inverse norm at most $14/a$.

If $\ell$ is the greatest ternary power at most $\beta^{1/4}$, then $\beta^{1/4}/3<\ell\le\beta^{1/4}$ for large $N$ on the running sequence and $\ell\mid N$. On the energy shell $E\le C V/\beta$, the original bounded face multiplicities and the adjoint chord inequality give $\sum_x W(x)^2\le C'E$. Hence $\sum_x(W(x)+2\ell^{-2})^2\le 2C'E+8V/\ell^4$ and the displayed rank is bounded by a cutoff-independent constant times $V/\beta$. The complementary inverse estimate applies to every admitted field; only this final rank estimate invokes the shell.

### Enlarged-cell retention for all vectors

Take aligned core cubes $B_j$ of ternary side $L$, the greatest power of three at most $\beta$ as in the reviewed theorem, and concentric enlarged cubes of side $3L$. For sufficiently fine cutoffs these wrap at most by the periodic identification and have overlap bounded by an absolute constant. A scalar cutoff $\phi_j$ equal to one on $B_j$, supported in the enlarged cube and valued in $[0,1]$, can be formed by decreasing linearly with distance to $B_j$ to zero within $L$ steps. Each is $1/L$-Lipschitz for graph distance.

Take the original Wilson sign series through an order $n$ whose uniform norm error in the resulting half overlap is at most $\varepsilon\le L^{-2}$. The admitted geometric series guarantees $n\le C(1+\log L)$ with this tolerance. Denote that polynomial half overlap by $D^{[n]}$. The selfadjoint full operator $\operatorname{Re}D^{[n]}+\varepsilon$ lies between $D^*D$ and $D^*D+2\varepsilon$ in the form order. Compress this full operator to each enlarged cube by zero extension and restriction. It is a positive principal compression; its entries depend only on the links within the polynomial's $2n+1$-step range of the enlarged cube. No Wilson-sign gap on a severed open box is needed.

Write $E_j$ for its spectral projection through $h=\beta^{-1/2}$, and $R_j$ for restriction from the enlarged cube to its core. On each core retain the span of $\operatorname{ran}(R_j E_j)$ and the true local $Q_L^*$ rows. This space is also the support projection of the sum $R_jE_jR_j^*+Q_{L,j}^*Q_{L,j}$. Thus measurability and covariance hold even when a restriction has nonconstant rank. Its dimension is at most $\operatorname{rank}E_j+12$. For any enlarged low vector $v$, with zero extension $\tilde v$, the full form bound and the discarded nonnegative crossing-edge form give
$$
 \langle v,(L_{\rm Neu,enlarged}-W)v\rangle
 \le14\langle\tilde v,D^*D\tilde v\rangle
 \le14h\|v\|^2 .
$$
Min–max and the explicit Neumann heat proof above therefore bound $\operatorname{rank}E_j$ by $16C_H$ times the sum of $(W(x)+14h+(3L)^{-2})^2$ on this enlarged cube. Summing by bounded overlap and adding $12V/L^4$ proves the claimed full rank bound. On the stated energy shell it is at most $C V/\beta$ because $h^2=\beta^{-1}$ and $L^{-4}\le81\beta^{-4}$.

Let $F_j$ project onto the complement on the core and $F$ be their direct sum. Since $F_jR_jE_j=0$ and $R_j(\phi_j u)$ is the original core restriction, every vector satisfies
$$
 h\|F_j u|_{B_j}\|^2
 \le h\|(1-E_j)\phi_j u\|^2
 \le \|D(\phi_j u)\|^2+2\varepsilon\|\phi_j u\|^2 .
$$
This estimate never inverts the restriction of an enlarged vector. For the commutators, regard $([D,\phi_j]u)_j$ as one vector-valued operator. At a site pair $x,y$ its kernel has norm at most
$$
 C e^{-\mu d_N(x,y)}
 \left(\sum_j |\phi_j(y)-\phi_j(x)|^2\right)^{1/2}
 \le C' e^{-\mu d_N(x,y)}\min\{1,d_N(x,y)/L\}.
$$
Indeed only cutoffs nonzero at $x$ or at $y$ enter, a uniformly bounded number. The exponential bound for $D(x,y)$ follows on every admitted background by the fixed Wilson contour or the uniform finite-range sign approximation. Both scalar row and column sums of the last bound are at most $C/L$ by four-dimensional shell counting. The Schur test thus gives $\sum_j\|[D,\phi_j]u\|^2\le C L^{-2}\|u\|^2$. In addition $\sum_j\|\phi_j D u\|^2\le C\|Du\|^2$ and $\sum_j\|\phi_j u\|^2\le C\|u\|^2$ by bounded overlap. Adding the core inequalities yields
$$
 \|Fu\|^2\le C h^{-1}[\|Du\|^2+L^{-2}\|u\|^2]
$$
on *every* admitted field. On the discarded range this implies $\operatorname{Re}(FDF)\ge c h$ for sufficiently large $N$ since $L^{-2}/h\to0$. On a low singular subspace of the full operator the same all-vector estimate directly bounds the lost component.

The sign polynomial retains chiral Hermiticity and the original antiunitary spin reality by its real coefficients and the Wilson symmetry. Its Hermitian part consequently commutes with chirality and spin reality, as do the scalar cutoffs, restrictions, and actual covariant average. The Hermitian retained projections preserve these structures and satisfy $P^T C=CP$ for the original charge form. This is the charge condition used for skew bilinear restriction. The core support is literal; the data needed to compute it lie in the enlarged cube plus the bounded finite-polynomial halo.

For the actual width in the reviewed theorem, $\beta/3<L\le\beta$, so $L\mid b$ for sufficiently large $N$ and $L^{-2}/h\le9\beta^{-3/2}$. Taking $t=M/N$ at fixed $M$ in (1) yields squared leakage at most $C_M\beta^{-3/2}$. Every core includes the range of the adjoint of its *literal* width-$L$ average, so $Q_L F=0$. All larger ternary averages are compositions of this same $Q_L$ with averages along the unchanged corresponding coarse transports, hence $Q_b F=0$ including every matrix entry. [Exact hierarchical averages](uv20_exact_blocking.md)

The comparison of ordered singular values in (2) also follows by projection of both leading singular frames of $(D+\varepsilon)^{-1}$, then taking $\varepsilon\downarrow0$. Normality puts both frames inside the retained-angle estimate. Their projected Grams are at least $1-\eta$; the orthogonal residual has norm at most $\eta$ times the last selected inverse singular value after projection on both sides. This leaves the factor $1-2\eta$. Invert the singular lists using the Schur inverse on the retained range. The complementary gap proved above permits passage to the zero regulator, including exact kernels. The quoted sharp-order lower example indeed lies in the stated shell for $A>2$; a subspace of greater dimension than the retained rank intersects its orthogonal complement and contradicts the complementary gap at those exponentially small singular values. [Singular-frame calculation](block_local_compensated_review.md) · [Low-mode multiplicity](physical_low_mode_multiplicity.md)

I accept (1)–(3), including the endpoint of the enlarged-cell spectral cutoff, exact retention of the physical row space, worst-case rank order, and the all-field complementary gap. The smaller Neumann construction in the first part of this review is a separate direct variant.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
