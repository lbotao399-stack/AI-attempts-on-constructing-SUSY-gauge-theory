# Connected rough plaquettes in a growing number of October steps

Issues 85 and 149, original Wilson–Majorana vacuum. Li Botao and OpenAI Codex, input `b788551152ec8cf83ed6ff660dcc308b465129cb`. Take $m=-12/(25\beta)$, $g^2=4/\beta=K_0/\log N$ with fixed $K_0>0$, and admissible initial steps with bounded roll orders, odd ratios $3\le L_j\le L_*$ and stiffnesses $z_j\ge\kappa\beta$, $\kappa>0$. Use the absolute fine vacuum probability and the genuine joint October kernels at all intermediate scales. Fix a Wilson plaquette price threshold $0<\delta\le2$, an exponent $0<\theta<1$ and $q>0$.

For the nonnegative face mask in step $j$, $D_j$ bounds amplification of its largest coefficient and $R_j$ of its sum, as in the [simultaneous mask estimate](joint_depth_clover_budgets.md). Choose the cutoff-independent constant
$$
 A=\max\bigl(2,\ 2\sup_j D_j,\ 54/\kappa,\ \sup_j R_j+36/\kappa\bigr).
$$
Keep the admitted levels $0\le j\le\theta\log\beta/\log A$. A face is rough if its price $Y_P$ is at least $\delta$. Associate a vertex to each of the six planes at each site on every retained level. On a level, join distinct vertices whenever their base sites coincide or differ by one periodic step. Between adjacent levels join a face to the six faces based at the parent cell of its base site. Use the original coarse cells, with the same alignment on the periodic torus throughout. A connected component below refers only to these rough vertices. For all sufficiently large admissible $N$, the probability of **any** rough component of size at least
$$
 k=\left\lceil\frac{8(q+5)\log N}{\delta\beta^{1-\theta}}\right\rceil
 \le 1+\frac{2(q+5)K_0}{\delta}\,\beta^\theta
 \tag{1}
$$
is at most $24N^{-q-1}$. In particular the estimate allows components crossing many scales, with no independence assumption on their plaquettes.

**Simultaneous face cost.** The coefficient budget $b_0=\beta$ and the three terms of [recursion (1)](joint_depth_clover_budgets.md) give $b_j\ge\beta A^{-j}$. Indeed $v_j=\max(1,z_j)\ge\kappa\beta$. If $b_{j-1}\ge\beta/A^{j-1}$, then $R_j/b_{j-1}+36/v_j\le A^{j-1}(R_j+36/\kappa)/\beta$, and the other two bounds follow directly from the definition of $A$. Hence $b_j\ge\beta^{1-\theta}$ on the entire prefix. Given $k$ distinct vertices, put coefficient $b_j/4$ on each selected face at its own level and zero elsewhere. Their simultaneous exponential moment is at most $(1+Ce^{-c\beta^2})\exp[3k(\log2)/4]$ by the [mask cancellation](joint_depth_clover_budgets.md). When all are rough the same insertion is at least $\exp[k\delta\beta^{1-\theta}/4]$. This yields a cylinder probability bound uniform over all choices of vertices, including repeated spatial locations at different scales.

**Counting components.** There are at most $12N^4$ vertices: the number of plaquettes decreases by at least a factor $3^4$ at each coarsening. One vertex has at most $6(1+8)-1$ neighbors on its own level, six parents with plane labels and $6L_*^4$ children. A connected set of size $k$ containing a specified root has a spanning tree. Choose it deterministically and traverse its edges twice from the root in a fixed order. The visited set recovers the initial set, so their number is at most $(59+6L_*^4)^{2k-2}$. Larger components contain a connected subset of exactly $k$ vertices. The factor $1+Ce^{-c\beta^2}$ is eventually at most 2. For $N$ large enough that
$$
 2\log(59+6L_*^4)+3(\log2)/4\le\delta\beta^{1-\theta}/8,
$$
the union bound for these rooted subsets is at most $24N^4\exp[-k\delta\beta^{1-\theta}/8]$. Substitution of (1) proves the claim.

For an undivided fine two-row cofactor at sheet separation $t'$, one may instead integrate the indicator against the gauge-invariant Hilbert–Schmidt norm of that cofactor in the original signed-vacuum units. Replace the prefactor 2 in the preceding count by $C\beta(1+c'/\beta)^{-t'}$ for any fixed $0<c'<29/100$, using the [tilted cofactor comparison](inhomogeneous_two_star.md). This is an absolute upper bound in vacuum units. It gives no lower bound on the signed Ward combination after the event is removed. The cluster size in (1), the growing number of levels and the norm of the source insertions are distinct quantities. [Independent AI review](growing_depth_face_clusters_review.md)
