# First-block spin-structure dependence on the full gauge domain

Issue #305, adjoint overlap, C14/C15. Input `9c31e6a2c85e06c1147e337a1ae940f5971ff019`. Li Botao, operator. OpenAI Codex, derivation. The [November transfer audit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31fdc193de054b8c5c6d41b60dea7360c547af52/n1/research/overlap_adjoint_20261205/claude_donor_transfer/centre_anchored_block.md) identifies different fermion boundary signs on the donor and physical tori. Use the [original ordered-tree physical block](uv20_exact_blocking.md) throughout. At fixed real $0\le m\le1$, changing any subset of the four signs changes the logarithm of its first scalar density by at most
$$
 C N^4 e^{-2^{-22}N}.
 \tag{1}
$$
This is uniform in **every** admitted gauge field on the torus of side $N=32\cdot3^j$, $j\ge1$, and thus under every positive coarse-gauge fiber integral. A corresponding estimate holds for the original retained Gaussian on locally identified source rows, including after the original gauge integration in this scalar normalization. The fine vacuum at zero mass can vanish on the same field.

## Periodic cover and weighted inverse

Lift the gauge field periodically to the $(2N)^4$ lattice and use periodic spinors there. Translations by $N$ in the four directions commute with the width-three block construction because $3$ divides $N$. For a choice of four signs write $\chi$ for the character of the sixteen translations by $N$ times a binary four-vector. The sector isometry takes a base spinor to its translated copies multiplied by $\chi/4$. This identifies the Hermitian Wilson kernel $H$, half-normalized overlap $D$, original averaging map $Q$ and its adjoint on the sector with the physical matrices of those boundary signs; it holds for oriented hops crossing a cut and for each transported averaging tree. The orthogonal sector projector is $16^{-1}\sum_{g\ {\rm deck\ translations}}\chi(g)T_g$, with $T_g$ the corresponding site translation.

Use $D_s=s+(1-s)D$ and $L_s=D_s+Q^*Q$, where $s$ may be a complex mass near $[0,1]$. The [all-collar first-lift proof](overlap334-gap-review.md) uses unitary shifts with flat spin signs, plaquette chords, and an internal axis-ordered width-three tree. Its local estimate applies directly to the doubled periodic lattice. It gives
$$
 \operatorname{Re} L_m\ge (1-m)/156+m,qquad \|1-D\|\le1 .
$$
For the first inequality use $L_m=(1-m)L_0+m(1+Q^*Q)$. The second follows from the normal overlap circle. The elementary Wilson norm bound $\|H\|\le7$ and $H^2\ge1/2$ place the circle $|z-4|=7/2$ at distance greater than $1/5$ from both bands.

Let $W$ multiply each site by $\exp(\alpha f)$ for a real function $f$ of graph Lipschitz constant one on the cover, with $\alpha=2^{-22}$. Each of the eight shifts changes by operator norm at most $e^\alpha-1$ under this conjugation; the diagonal is fixed. The conjugated Wilson resolvent has norm at most ten on the contour by the geometric series about the original resolvent of norm at most five. As the positive-band projection enters $D$ with coefficient chirality, its contour difference gives
$$
 \|WDW^{-1}-D\|\le 1400(e^\alpha-1).
$$
Each block of $Q^*Q$ has entries of block norm $1/81$ in the transported site frames and diameter at most eight. The row and column sum test bounds its conjugation error by $e^{8\alpha}-1$. For $|s-m|\le1/624$ these two estimates give
$$
 \|W L_s W^{-1}-L_m\|
 \le 1/624+(1+1/624)1400(e^\alpha-1)+(e^{8\alpha}-1)
 <1/312 .
$$
Indeed $e^x-1\le2x$ for $0\le x\le1/2$. Both $W L_s^{-1} W^{-1}$ and the ordinary inverse exist, with norm at most 312. In particular $W L_s^{-1}(1-D)W^{-1}$ has norm at most 624. For any two site sets, choosing $f$ to be distance to the second set shows that the operator between their orthogonal projections has norm at most the respective constant times $e^{-\alpha\,\mathrm{dist}}$.

## Scalar body and its mass response

Let $P_\chi(m)=\operatorname{Pf}(C L_{m,\chi})$ on one sector, in the original positive orientation. This Pfaffian is positive: it is real by the Majorana reality structure with real spin signs, strictly nonzero by the lift estimate, and positive at $m=1$ by the path $1+uQ^*Q$, $0\le u\le1$, with the original mass-one orientation. All sectors have the same $P_\chi(1)$ since $Q^*Q$ is a projection of rank $12(N/3)^4$. The original scalar density is $3^{-6(N/3)^4}P_\chi(m)$. Its logarithmic derivative in the mass is the sector trace
$$
 \partial_s\log P_\chi(s)
 =\tfrac1{32}\sum_{g\ {\rm deck\ translations}}
 \chi(g)\operatorname{Tr}\![T_g L_s^{-1}(1-D)] .
 \tag{2}
$$
The identity is the Pfaffian derivative and the sector projector on the doubled lattice. For any $g\ne1$ every site and its translate have distance at least $N$. Each of their twelve-dimensional entries has norm at most $624e^{-\alpha N}$. Summing site traces, the difference of (2) for two characters is at most
$$
 \frac{30}{32}\,12(2N)^4\,624e^{-\alpha N}.
$$
The identity image cancels exactly. Integrating from $s=1$ along the real interval proves (1), with its normalization intact. Cauchy's estimate on the disc about $m$ also bounds the difference of the $k$th log derivatives by $(k-1)!624^{k-1}$ times this same bound for every $k\ge1$.

For any shared nonnegative gauge weight, including the conditional Haar weight over the original coarse gauge map, pointwise bounds $e^{-\varepsilon}\le P_\chi/P_{\chi'}\le e^\varepsilon$ with $\varepsilon$ the displayed derivative bound imply the same bounds on the ratio of their integrals when positive. After normalizing each by its own integral the density ratio lies in $[e^{-2\varepsilon},e^{2\varepsilon}]$. An absent common weight gives two zero integrals. All of this uses the first scalar body prior to coarse fermion integration.

## Retained source coefficients in a common local frame

In the original block the quadratic coarse matrix is $3 C D'_m$ with $D'_m=1-QL_m^{-1}Q^*$. Its sector kernel in a chosen lift of the base sites is the sum of the sixteen image kernels weighted by $\chi(g)$, with unit coefficient per image. Indeed the two isometry factors contribute $1/16$ and translation invariance supplies sixteen identical terms for each image. Choose coarse roots in a common lift of fine-grid diameter $d<N/2$. The fine cells supporting the mean and its adjoint lie within distance eight of these roots. For each nonidentity image the two sets of such cells have distance at least $N-d-16$. Coisometry and the weighted inverse bound therefore give
$$
 \|(D'_{m,\chi}-D'_{m,\chi'})_{\rm local}\|
 \le 30\cdot312\,e^{-\alpha(N-d-16)} .
 \tag{3}
$$
The subscript denotes compression to those coarse roots after identifying their spin frames in the chosen lift. This formulation applies across a coordinate seam using the corresponding signs in that identification.

Every local coefficient of degree $2k$ in the scalar-normalized first Gaussian is a restricted Pfaffian of $3CD'_m$. For orthonormal rows the norm of its restricted bilinear matrix is at most $3/2$ in either sector by the [first Schur bound](overlap334-gap-review.md). The signed expansion into $(2k-1)!!$ products and telescoping each product show that the absolute coefficient difference before gauge averaging is at most
$$
 (2k-1)!!\, k(3/2)^{k-1}\,3\cdot30\cdot312\,e^{-\alpha(N-d-16)}
 \qquad(k\ge1).
$$
For each bounded fine-gauge spectator of modulus at most one the two scalar-normalized coarse-fiber means consequently differ by this bound plus $(3/2)^k(e^{2\varepsilon}-1)$, using the determinant square bound for each individual Pfaffian. Odd coefficients vanish. The same estimates hold after arbitrary common positive gauge integration. For general independent rows multiply both bounds by the square root of their Hermitian Gram determinant, using orthonormalization in their common span.

This proves exponential control of the spin-sign dependence in the lifted scalar and locally identified first output. Exact covariance of the full donor predicate, the full physically normalized massless vacuum, and the later coupled blocking steps remain open.
