# A polynomial separation range for the positive signed axial zero

OpenAI Codex, independent Wilson-route researcher. On the [three-axis ray](axial_orientation_displacement.md) of the original singlet point-split Ward estimator, let $R\to\infty$ with $R^{48}/\beta\to0$, $\beta=4\log N/K$. At every sufficiently large cutoff the true real Ward condition has a positive bare zero between $R^{-4}$ and $4R^{-4}$. Every zero in this bracket satisfies
$$
 R^4m\longrightarrow8/3.
$$
The bound allows $R=\lfloor\beta^\eta\rfloor$ for every $0<\eta<1/48$.

**Positive full gauge law and four-dimensional frames.** For $R^{-4}\le m\le4R^{-4}$ the physical Pfaffian is positive on every configuration by accretivity. In this entire interval the true full-history law has mean of every elementary plaquette defect at most $C/\beta$, with $C$ independent of $m$. Indeed the uniform bound on the largest Wilson singular value gives $P_m\le e^{CV}$ with $V=N^4$. For the lower partition use the [thermal mass comparison and positive vacuum pressure](physical_pfaffian_mass_pressure.md), which give $Z_m\ge Z_0\ge e^{-CV} Z_{\rm g}$ at the unmodified coupling. Thus Jensen's half-stiffness comparison at positive $m$ gives the claimed total defect bound, and translation invariance gives each individual orientation. The [translated box frames](quantitative_signed_slice_hierarchy.md) may consequently be used over all four directions for the *actual* measure. With box side of order $\beta^{1/4}$, every given framed adjoint edge satisfies
$$
 \mathbb E\|\operatorname{Ad}U'_e-I\|\le C\beta^{-1/4}.
$$
The expectation includes the independent uniform translation of the tiling. Each of the two composite insertions is a separate color singlet in these frames. The operator formula uses the actual transport on the split edge and all thermal signs.

**Resolvent difference.** Write $D_U=m+W_U+K_U$ for the Wilson matrix, with positive covariant Laplacian $W_U$ and anti-Hermitian centered hopping $K_U$. Put $G_U=D_U^{-1}$ in the framed field. For $M=m+W_U$, the factorization
$$
 G_U=M^{-1/2}(I+M^{-1/2}K_U M^{-1/2})^{-1}M^{-1/2}
$$
has its middle factor of norm at most one. The scalar periodic Laplacian diagonal resolvent dominates each site block of $M^{-1}$ in norm: expand $e^{-s W_U}$ in nearest-neighbor paths, use unitarity of each path product including seam signs, and integrate with $e^{-ms}ds$. The resulting scalar diagonal is bounded by $C[1+N^{-4}/m]$. One sees this by isolating the periodic zero Fourier mode and summing $C/|p|^2$ over the remaining small nonzero four-dimensional momenta. Throughout the present mass bracket $N^{-4}/m\le1$ eventually. The factorization gives both $\|G_U(x,y)\|\le C$ at every pair and $\operatorname{Re}G_U(x,x)\le CI$. The identity
$$
 G_U^* M G_U=(G_U+G_U^*)/2
$$
now implies $\|G_U e_{x,i}\|_2\le C m^{-1/2}$ on each unit spin-color site vector $e_{x,i}$. For $G_I$ in the flat field, both $\|G_I e_{x,i}\|_2$ and $\|G_I^*e_{x,i}\|_2$ are uniformly bounded all the way down to $m=0$. Indeed the exact squared free singular value is $(m+W(p))^2+\sum_{\mu\;\mathrm{axes}}\sin^2p_\mu$, bounded below by $c|p|^2$ near zero and by a positive constant away from zero uniformly for $0\le m\le1$. The temporal grid is antiperiodic, so the average of its reciprocal over the finite grid is uniformly bounded by four-dimensional shells.

Apply the difference identity $G_U-G_I=G_U(D_I-D_U)G_I$. Each directed hopping difference has a single-site block of fixed rank and norm bounded by the corresponding edge chord. The column and row bounds on the two sides therefore give, in trace norm on all spin-color and lattice sites,
$$
 V^{-1}\mathbb E\|G_U-G_I\|_1\le C m^{-1/2}\beta^{-1/4}.
$$
For each fixed displacement $z$, the sum over $x$ of the trace norms of the blocks $(G_U-G_I)(x,x+z)$ is bounded by the full trace norm. To see this, pair the latter matrix with the norm-one shifted block-diagonal operator whose blocks are the respective polar contractions. Translation averaging gives the same bound $C m^{-1/2}\beta^{-1/4}$ for the mean norm at any one pair, uniformly in $z$. Moving the temporal seam under a translation conjugates both matrices by the same spin sign and preserves these block norms.

At fixed field the four-row numerators and denominators are Wick sums in the inverse blocks and one optional transport. This includes disconnected contractions, both split endpoints and the temporal backward divergence term. Every inverse block has uniformly bounded norm. Telescoping products, using the estimate for each block and the one-edge mean chord, gives absolute error $C m^{-1/2}\beta^{-1/4}$ for comparison to the flat thermal torus. Replacing the flat torus by the infinite flat lattice in each propagator costs at most $C[m^{-2}+(1+R)m^{-1}]/N$ by the momentum Riemann sum. This uses the norm bounds $m^{-1}$ for the inverse and $Cm^{-2}$ for its first momentum derivatives; it is uniform in the bracket. Multiplication of these correlator errors by $R^{10}$ sends them to zero since $R^{12}\beta^{-1/4}\to0$ and $N$ grows exponentially in $\beta$.

The flat denominator has modulus at least $cR^{-6}$ uniformly here. The flat Wilson ratio at $m=\tau/R^4$ multiplied by $R^4$ tends to $\tau-8/3$, uniformly for $1\le\tau\le4$, by the [directional computation](axial_orientation_displacement.md). The same limit follows for the original ratio from the absolute correlator errors. Continuity on the positive interval and opposite endpoint signs give the asserted root. The [odd-gluino suppression](positive_axial_zero_decoupling.md) holds along this polynomial range as well.
