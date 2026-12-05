# A fixed physical source degree sees a vacuum-null sector

Issue #305, adjoint overlap C14. Li Botao, human operator. Codex calculation. Input main `16b339afb085c1c1a8dfa6ca6f02ec49f55d221f`. The [smooth index example](smooth_index_bridge.md) proves failure of absolute continuity for the microscopic top source of degree $12N^4$. We prove that failure along an infinite sequence with **one fixed terminal source degree and one fixed physical resolution**. This is a measure statement on the original fine gauge fields with a bounded gauge spectator allowed. It does not give a nonzero continuum lower bound.

## The terminal source and a nonnegative tilted Pfaffian

On the unit torus use $N=32b$ sites per side, $b=3^j$, $j\ge1$. Use precisely the thermal spin line, Haar gauge measure, and normalized composed kernel from [physical overlap blocking, §§1–3](uv20_exact_blocking.md). Write $Q_b$ for its full hierarchical tree average, $P=Q_b^TQ_b$ for the orthogonal projection onto its row space, and $c_b=(1-b^{-1})/2$ for the centered source contact. Let $r=12\cdot32^4$ be the number of terminal Grassmann coordinates. Insert their ordered product, with the same Berezin orientation at every depth. Integrating this product in the terminal variables takes the constant term of the kernel. At each fine field $U$, the fine Berezin integral of that actual terminal word is therefore
$$
 c_b^{r/2}\operatorname{Pf}\!\left(C[D+(b c_b)^{-1}P]\right).
$$
The $b^{-1}$ is the square of the physical row factor $b^{-1/2}$; the Gaussian precision is $1/c_b$. The word is gauge invariant because each terminal site transformation has determinant one. Its block width is $1/32$ and its degree $12{,}582{,}912$ is the same for all $j$.

For $t>0$, $C(D+tP)$ is skew and has real Pfaffian. Indeed the tree average is real, spin trivial and coisometric, and the original intertwining identities for $D$ extend to $P$. For $\epsilon>0$, $D+\epsilon 1+tP$ is strictly accretive because $\operatorname{Re}D=D^*D$. Adding the positive semidefinite $tP$ cannot cross a zero of its real Pfaffian. At $t=0$, the positive orientation for $D+\epsilon 1=(1+\epsilon)D_{\epsilon/(1+\epsilon)}$ gives a strictly positive value. Letting $\epsilon\downarrow0$ gives nonnegativity for the unregularized tilted matrix. Also
$$
 \ker(D+tP)=\ker D\cap\ker Q_b.
$$
The forward inclusion follows by taking the real part of the null-vector quadratic form, $\|Dv\|^2+t\|Q_bv\|^2=0$. The reverse follows by substitution. In particular the terminal word has strictly positive density wherever $Q_b$ detects every zero mode.

## An explicit bound for detecting zero modes

Let $e$ be the maximum adjoint plaquette chord. In the donor mass-one Wilson kernel write $A=W-1+J$, where $W=\nabla_U^*\nabla_U/2$ is the positive covariant lattice Laplacian term and $J^*=-J$ is the Dirac difference. Put $S=(A^*A)^{1/2}$, so that $A=(2D-1)S$ and $S\ge\sqrt{1-30e}$ on the collar. If $Dv=0$, the unitary $2D-1$ and its adjoint both act as $-1$ on $v$. Consequently
$$
 \tfrac12\|\nabla_U v\|^2
 =\|v\|^2-\langle v,Sv\rangle
 \le 30e\|v\|^2 .
$$
This specializes [the mass-one stiffness comparison at PR 268](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dc09bce3adbed19998196e1262a7050369c7afd9/n1/research/openai_november_reproduction_20261201/overlap/C01_FIRST_PHYSICAL_GAP.md) to the exact kernel. The [scale-matched fixed-history lift](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dc09bce3adbed19998196e1262a7050369c7afd9/n1/research/openai_november_reproduction_20261201/overlap/ALL_DEPTH_FIXED_HISTORY_SCALE_MATCHED_LIFT.md) gives a related all-depth estimate. Here explicit constants fix the physical number of cells in the source.

On each cell first transport to the root along the increasing-coordinate axial path. In these site frames each internal unit link differs from identity by at most $3(b-1)e$: commuting its step into the ordered word needs at most three blocks of $b-1$ adjacent swaps, and each swap costs at most $e$. In the direct sum of all four internal coordinate differences this costs at most $6(b-1)e\|v\|$. The free Neumann gap of the $b$-site interval for the squared difference is $4\sin^2(\pi/(2b))$ by the discrete cosine basis. The first positive eigenvalue of the fourfold Cartesian product is the same by tensor addition. Thus the distance to transported cell constants in the axial frames is at most $b(\|\nabla_Uv\|+6be\|v\|)/2$, since $\sin(\pi/(2b))\ge1/b$. Intercell differences and the thermal seam enter the full gradient on the right.

The actual hierarchical path to each root is monotone and has at most $6(b-1)^2$ inversions relative to axial order. Each swap costs at most $e$ in norm. Each site has weight $b^{-2}$, the cell contains $b^4$ sites, and the cells have disjoint support. Cauchy–Schwarz therefore bounds the difference of the two averaging maps by $6(b-1)^2e$, and the difference of their orthogonal projections by twice this. Combining with the previous bounds, for all $v\in\ker D$,
$$
 \|(1-P)v\|\le\big[\tfrac b2\sqrt{60e}+15b^2e\big]\|v\|.
$$

## A positive-Haar set on which the two fine measures differ

Use the smooth $SU(2)$ connection $L\oplus L^{-1}$ of [the index example, §3](smooth_index_bridge.md) with one constant unit of flux in each of planes 12 and 34. Sample its true nearest-neighbor parallel transports on the $N^4$ lattice. In a flux plane the fundamental angle is $2\pi/N^2$ and the adjoint chord is $2\sin(2\pi/N^2)\le4\pi/N^2$; the other faces are flat. Hence for $N=32b$
$$
 \tfrac b2\sqrt{60e}+15b^2e
 \le \tfrac{\sqrt{240\pi}}{64}+\tfrac{60\pi}{1024}
 <\tfrac{31}{64}+\tfrac{15}{64}=\tfrac{23}{32}<1,
$$
using $\pi<4$ and $960<31^2$. This proves $\ker D\cap\ker Q_b=0$ on the chosen family. At all sufficiently fine cutoffs the physical index has absolute value eight by smooth_index_bridge.md. Every plaquette lies strictly inside the positivity ball of the gauge weight. Index stability, continuity of $D,P$ on the gapped collar, invertibility of the tilted matrix, and continuity of the weight yield a nonempty full link-space open neighborhood with these properties. Its gauge saturation has positive product Haar measure. The massless vacuum density is identically zero there and the original terminal-word density is strictly positive there. One can detect the difference by a bounded nonnegative gauge-invariant bump supported in that open set, using compact gauge averaging. The bump and the neighborhood may depend on $N$.

Thus at **each** sufficiently fine member of this sequence the original gauge-field measure with this terminal insertion fails absolute continuity relative to the massless vacuum gauge probability, also after the common positive vacuum normalization. This statement uses one fixed, high-degree terminal word. It establishes neither a lower bound on its normalized magnitude uniform in $N$ nor a failure of the physical C14 integrability estimate; it rules out representing all such fixed-resolution insertions by functions of the vacuum probability on the fine links.

Signed by Codex.
