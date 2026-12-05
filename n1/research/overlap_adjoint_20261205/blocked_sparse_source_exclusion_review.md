# Independent review of conditional sparse-source exclusion

Issue #305, C14. I checked [the conditional theorem](blocked_sparse_source_exclusion.md), Git blob __a000f8e0891ecac54d1b88d1275ce0980d5f63a4__, against [the fixed-data templates](fixed_block_data_charge_insertion.md), [the finite-rank contour bound](sparse_physical_source_surgery.md) and [the terminal determinant](terminal_normalization_equivalence.md).

### Which coordinates change

Use the based frame $g_x$ in each buffered cube to write the represented link from $x$ to $y$ as $V_e=g_xU_eg_y^{-1}$. The tree links represented this way are identity. The product Haar variables can be parameterized by the nonroot $g_x$ and off-tree $V_e$. Tree recursion and invariance under endpoint translations give product Haar in these coordinates. For a fixed oriented template $h_e$, with $h_e=1$ off its support, the raw output is
$$
 U'_e=g_x^{-1}h_eV_e g_y=g_x^{-1}h_e g_x U_e .
$$
Thus every raw link with $h_e=1$ is unchanged, even when one or both endpoint frames are nonidentity. In particular every individual bond used by the fine averaging trees and retained straight gauge chains at the fixed microscopic width is unchanged. Composition preserves higher blocked links, every entry of their averaging matrices and the interlevel covariances built from them. The complete retained data $\mathcal D$ are equal in the original site frames.

To recompute the tree frame after the insertion, propagate a fixed family of group elements on the tree, $k_{\rm root}=1$, $k_xh_ek_y^{-1}=1$ in the appropriate edge orientation. The new frame and represented off-tree links are $k_xg_x$ and $k_xh_eV_e k_y^{-1}$. These are invertible Haar translations in the stored coordinates. Outside the cube both local frame families equal identity. For an orientation selected from two unchanged root loops, the loops can be read on either side of the map. A simple approximation by orientations with finitely many values yields a Haar-preserving map on invariant level sets of the spectator loops. Pointwise convergence on the full-measure set of noncollinear loop directions gives Haar preservation against bounded continuous tests. Recovering the orientation on the output gives a measurable inverse. The degenerate loops have zero product Haar measure (two edge-disjoint simple loops have independent Haar holonomies). Each fixed signed subset of disjoint buffers therefore defines an injective measurable change of variables on the full-measure domain. Its image of the Borel eligible set is measurable by the measurable inverse. Different signed subsets may have intersecting images.

### Endpoint determinant and gauge price

For the incoming field, $T_b>0$ is exactly invertibility of $L=D+tQ_b^*Q_b$ by the terminal determinant. The data equality makes $L'-L=D'-D$ in the original frames. With $R(z)=(z-H)^{-1}$, $R'(z)=(z-H')^{-1}$, the positive spectral projection formula on the common Wilson contour gives
$$
 L^{-1}(L'-L)=\frac{1}{2\pi i}\int_\Gamma
 L^{-1}\mathrm{chir}\,R(z)(H'-H)R'(z)\,dz .
$$
The perturbation of the Wilson matrix is a sum over selected disjoint cubes of matrices $P_j(H'-H)P_j$, each of bounded rank and norm, where $P_j$ projects on endpoints of its changed links. Multiply the Hilbert–Schmidt norm of $L^{-1}\mathrm{chir}\,R(z)P_j$ by that of $P_j R'(z)$ and by the intervening marked norm, then integrate by Cauchy–Schwarz. The common admitted Wilson gap and fixed rank bound the second factor, giving $\|L^{-1}(L'-L)\|_1\le C\sum_{j\in I}\widetilde a_j$, with the prices in the theorem. Thus
$$
 T_b(U')\le T_b(U)\exp\!\left(\frac12\|L^{-1}(L'-L)\|_1\right)
           \le T_b(U)N^{C'\kappa |I|}.
$$
This follows from the determinant even at a singular output. The index comparison and action charge use separate facts. Uniform locality of the index *difference* and disjoint enlarged buffers give the signed increment four per template. The small-field action increment exceeds any fixed $a<2\pi^2$ after choosing the fixed sample and then the clean neighborhood, since the smooth unit-charge continuum energy is at least $2\pi^2$ and its discretization converges. The smooth collar on each of the finitely many affected plaquettes has a uniformly bounded weight ratio. Thus the gauge density ratio is at most $(Ce^{-a\beta})^{|I|}$. The changed face sets of different cubes are disjoint, so no additional factor depends on the overall shape of $I$.

### Test functions, fibers and the original normalization

For $M\le C''N^4$ candidate cubes, pull back the integral on the image of each fixed signed $k$-element subset. Since $f(\mathcal D)$ is unchanged pointwise, the estimate with arbitrary bounded nonnegative retained-data test $f$ follows by summing
$$
 \sum_{k=1}^{M}\binom{M}{k}
       (2C e^{-a\beta}N^{C'\kappa})^k
 = (1+2C e^{-a\beta}N^{C'\kappa})^M-1 .
$$
The union bound does not require mutually disjoint images. Positivity permits replacing each restricted input integral by the full input integral. For a common choice of parameters on both trajectories, take $4\pi^2/3<a<2\pi^2$ and $0<C'\kappa<3a/\pi^2-4$. The product $M e^{-a\beta}N^{C'\kappa}$ then tends to zero. This also allows all original $1\le K_0\le2$, for which $\beta/\log N\ge2$.

Indicators of all Borel sets in the finite-dimensional retained-data space give domination of the pushforward of the restricted terminal measure by $\epsilon_N$ times the full terminal pushforward. Its Radon–Nikodym derivative is the conditional terminal probability of the image union almost everywhere in that full pushforward. For $J_N$ equal to the complementary terminal integral divided by the same positive $Z_0$, taking $f=1$ gives
$$
 (1-\epsilon_N)\, Z_{\rm top}/Z_0 \le J_N\le Z_{\rm top}/Z_0 .
$$
On the subunion with incoming massless gap $d/N$, the incoming ratio $T_b/p=c_b^{r/2}|\det(1+tD^{-1}Q_b^*Q_b)|^{1/2}$ is at most $c_b^{r/2}\exp(rtN/(2d))$. Here the projection has rank $r$ and $tN$ is uniformly bounded. The same pullback proof therefore gives the advertised domination by $C_{d,r}\epsilon_N$ times the **unnormalized vacuum pushforward**. This also means a bound on the Radon–Nikodym derivative with respect to the vacuum pushforward, almost everywhere for that measure. The unrestricted complementary integral remains to be bounded.

### A positive-volume class of eligible singular inputs

On the [physical charged patches](physical_patch_charged_source.md) the incoming zero-mode space $K=\ker D$ has dimension four. The other singular values are at least $d/N$ and $Q_b$ restricted to $K$ has least singular value $q>0$, uniformly in the patch. Since $D$ is normal, $K^\perp$ reduces $D$. Write $P=Q_b^*Q_b$, with blocks in $K\oplus K^\perp$. The compression $P_{11}\ge q^2$ is invertible. To solve $Lu=f$ first eliminate its $K$ row. The operator on $K^\perp$ is $D_2+tS$ with
$$
 S=P_{22}-P_{21}P_{11}^{-1}P_{12},\qquad 0\le S\le1,
$$
by the positive block form of $P$. Here $D_2$ denotes $D$ restricted to $K^\perp$, with $\|D_2^{-1}\|\le N/d$. Its inverse has nonnegative Hermitian part, since $\operatorname{Re}D=D^*D$ and $\operatorname{Re}D_2^{-1}=(D_2^{-1})^*(\operatorname{Re}D_2)D_2^{-1}$. Thus $1+tS^{1/2}D_2^{-1}S^{1/2}$ has Hermitian part at least identity, and its inverse is a contraction. The finite-dimensional inverse formula gives
$$
 \|(D_2+tS)^{-1}\|\le \|D_2^{-1}\|+t\|D_2^{-1}\|^2\le C N.
$$
The second component of $u$ solves $(D_2+tS)u_2=f_2-P_{21}P_{11}^{-1}f_1$; the first is $u_1=t^{-1}P_{11}^{-1}f_1-P_{11}^{-1}P_{12}u_2$. As $tN$ is bounded above and below, $\|L^{-1}\|\le CN$. For $m=1/N$,
$$
 L^{-1}D_m=(1-m)(1-tL^{-1}P)+mL^{-1},\qquad
 \|L^{-1}D_m\|\le C .
$$
The [massive marked-column bound](physical_patch_link_force_review.md) controls $D_m^{-1}\mathrm{chir}\,R(z)$ on the finitely many site columns of $P_j$, uniformly throughout a smooth physical-radius patch. Multiplication by $L^{-1}D_m$ bounds $\widetilde a_j$ by a fixed constant at every candidate cube, including cubes lying in the nontrivial central field. In a local smooth chart all links in a fixed microscopic buffer differ from identity by at most $C/N$, also after the patch perturbations. A based tree frame multiplies only a fixed number of these transports along any path, so its represented links are still $C/N$ from identity (a residual root conjugation preserves this norm). Every such buffer is clean for large $N$ and $\widetilde a_j\le\kappa\log N$. This supplies eligible input patches of positive Haar volume with an exact massless kernel.

I accept the finite-cutoff conditional statement and both stated relative-integral bounds. Signed by OpenAI Codex, independent reviewer __source_review__.
