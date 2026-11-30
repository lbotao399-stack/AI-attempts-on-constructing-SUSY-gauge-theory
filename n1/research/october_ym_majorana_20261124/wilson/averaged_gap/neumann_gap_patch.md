# A single Neumann cell for the conditional second October gap

Issues [112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112) and [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149). Human operator Li Botao. Calculation by OpenAI Codex at `5fa9c151c661ca413c816a2f6d820f2992510ed6`, with the [projective flat-cell theorem](projective_flat.md) and [physical sampling hypotheses](projective_gap_probability_review.md). Use the two centered ratio-three Wilson–Majorana blocks with test mass $-1/2592\le m\le0$, and the actual conditional mean at first outgoing stiffness $z\ge91/25$.

## The 243-dimensional test

In a single final $9^4$ fine cell $C$, let $W_C$ be the **Neumann** Wilson half-Laplacian, retaining the covariant differences on its internal fine edges. Its quadratic form is half their squared norm sum. The first spin-independent block $Q_1$ averages from the fine sites to the $3^4$ intermediate sites of $C$. The second cell Gram $G_U=\mathbb E(Q_2^*Q_2\mid U)|_C$ integrates the original site and bond tags and class noises, with the fine links $U$ fixed. It depends on a larger **fixed** fine patch because the predictions at the two endpoints use surrounding links. It acts within the cell on intermediate spinors. The [exact noise integration](cell_innovations.md) retains shared site tags.

In the real adjoint color basis, one spin copy has $3\cdot9^4=19683$ fine and $3\cdot3^4=243$ intermediate rows. Define on that copy
$$
 H_C=W_C+mI+Q_1^*Q_1,\qquad
 S_C=3I+G_U-3Q_1H_C^{-1}Q_1^*.                                      \tag{1}
$$
The [internal path-variance inequality](anchor_complement.md) summed over the first cells gives $\|x\|^2\le(49/2)\langle x,W_C x\rangle+\|Q_1x\|^2$. Thus $H_C\ge(2/49-1/2592)I$. Completing the square gives, for any fine and intermediate spinors $x,y$,
$$
 \langle x,(W_C+mI)x\rangle+\|Q_1x-\sqrt3\,y\|^2+\langle y,G_Uy\rangle
 =\|H_C^{1/2}(x-\sqrt3 H_C^{-1}Q_1^*y)\|^2+\langle y,S_Cy\rangle .       \tag{2}
$$
Return all four spin copies. In the global joint form drop the nonnegative Wilson edge terms between final cells. The two block-square terms already split. Substitute the *original* global first Schur vector $x=\sqrt3 L_1^{-1}Q_1^*y$ after this inequality. The [physical first Schur identity](rough_fixed_input_review.md) gives the fixed-input operator bound
$$
 \mathbb E[\operatorname{Re}L_2\mid U]\ \succeq\ \bigoplus_C S_C .       \tag{3}
$$
In particular the number of eigenvalues of the left side at most any real threshold is bounded by the sum of the corresponding counts of the actual cell matrices, with spin multiplicities. The minimization in (2) uses only the Hermitian fine operator on one cell. It leaves the actual Dirac inverse in the global Schur identity intact. Since $H_C$ increases in $m$, (1) increases in $m$ at fixed $U$. It suffices to test the single mass $m=-1/2592$ for an entire-cap lower bound.

## Exact flat Neumann floor and its neighborhood

At flat adjoint input in a common patch frame, reflect both spinors evenly in each coordinate across the half-integer outer faces of the nine-cell. In one direction on the doubled 18-site circle the folding map is $i\mapsto\min(i,17-i)$ for $0\le i<18$. Each interior unoriented edge has two preimages; the two crossing edges project to loops and contribute zero kinetic energy. The fold maps each entire fine three-cell into one fine three-cell. The flat first row is its uniform sum divided by nine. In the second row the reflection permutes the site positions and their shortest paths bijectively. Independent centered adjoint noises have the same law after relabeling an edge and inverting its orientation. Equivalently each coefficient of the flat cell Gram depends on the degree of the symmetric difference of the two outward edge sets, invariant under the signed coordinate reflection. [Flat Gram formula](conditional_coarse_gap_review.md)

Therefore on the doubled four-torus the flat joint form and $\|y\|^2$ are both exactly $16$ times their single-cell values. The auxiliary reflected vectors are periodic in every direction and use its periodic torus sectors in the [continuous Bloch bound](flat_threshold.md); the physical seam in (3) remains the original one. Its pre-elimination lower bound $33/2048$ holds for all fine spinors. Dividing by $16$ proves $S_C\succeq(33/2048)I$ with Neumann fine edges. For central plaquettes on the patch a local adjoint gauge and a local spin frame reduce the cell to exactly this flat law. No samples on different deck copies of a physical gauge history are being averaged.

There is a larger explicit folded tolerance for this single cell. In the notation of the [tree-frame and predictor proof](projective_flat.md), take patch side $D=9+4R+40$, $R=3(J+3)$ for the fixed order $J$, $n=(2R+1)^4$ and $M=3^{4J}$. This cube contains the nine-cell and its needed predictors. If all folded chords in it are at most $\epsilon$, put $\delta=3D\epsilon$ and $E=[2(8n+4)R+3]\delta$. Require
$$
 16R\delta<2-\mathrm{frame\_cut},\qquad ME<1,\qquad
 40\delta+32ME\le1/12288 .                                             \tag{4}
$$
The tree-frame comparison uses only the internal kinetic bonds, first blocks and conditional outgoing cell Gram. Thus (2)'s left side differs from the flat joint form by at most $(\|x\|^2+\|y\|^2)/12288$ in the same local gauge.

For a possible low direction divide by $\|y\|^2$ and set $\|y\|=1$. If (2)'s form is at most $t$, its nonnegative $G_U$ term may be dropped. With $c=49/2$ and $r=\|Q_1x\|$, the path variance and the reverse triangle inequality give
$$
 (1+cm)\|x\|^2\le ct-c(r-\sqrt3)^2+r^2
 \le ct+\frac{3c}{c-1}.
$$
At $t=1/64+1/12288$ this implies $\|x\|^2<4$ throughout the mass cap. Therefore the flat bound and (4) force the tested form strictly above $33/2048-5/12288=t$, a contradiction. The conclusion $S_C\succ(1/64+1/12288)I$ holds on each such cell. On an arbitrary fine field, (3) bounds the fraction of eigenvalues at most $1/64$ by the fraction of cells whose surrounding $D$-cube fails (4), with coefficient one. [Exact Bloch and reflection replay](check_neumann_gap_patch.py)

## Local Wilson action at the prescribed stiffness

Take $\beta=4\log N/K$ with fixed $K>0$ and the original absolute-Pfaffian vacuum in a [verified sampling window](projective_gap_probability_review.md). In particular on every compatible cubic period the two original running sampling masses $m=\pm12/(25\beta)$ are allowed. For any one fixed finite patch of elementary faces and coordinate axis $\mu$, let $E_\mu$ be the sum of the Wilson prices $1-q_P$, $q_P=\operatorname{tr}_{\mathbf2}(U_P)/2$, on its faces containing that axis. Write $j$ for the number of these faces. The [simultaneous temporal coupling estimate (3)–(4)](../signed_window/temporal_plaquette_transfer.md) gives $\beta^{3j/2}$ for the signed expectation of $e^{(\beta-1)E_\mu}$ when $\mu$ is the thermal axis. The rotated normalized spin-seam comparison costs at most $C_j e^{2j\beta-c(\log N)^2}$ in absolute vacuum units, also for a patch crossing the physical seam. The patch size $j$ is fixed before the $N$ limit. For any $a>0$, translating the patch over the whole torus and applying the four axis bounds gives
$$
 \Pr_{\rm abs}\!\left(\max_{\rm translates,\ axes}E_\mu>K+a\right)
 \le C_j N^4 (1+\beta)^{3j_{\max}/2}e^{-(\beta-1)(K+a)}
 \le C_{j,K,a}(1+\beta)^{3j_{\max}/2}N^{-4a/K},                     \tag{5}
$$
where $j_{\max}$ is the largest incident-face count among the four axes. This applies in particular to every translate of the fixed cube containing all predictors of (1). Their total Wilson price is at most $2(K+a)$ off (5)'s exceptional event, because each face occurs on two axes.

There is also a field-independent consequence for an individual elementary face $P$ in axes $1,2$. Use the fixed patch consisting of its four elementary cubes in the two signed perpendicular directions of each of axes $3,4$. In each cube the holonomy of $P$ is a product of the five other faces up to transport and inversion. Thus its chord $\|I-U_P\|$ is at most the sum of those five fundamental chords. In $E_1+E_2$ the parallel far face has weight two and the four side faces have weight one. Weighted Cauchy–Schwarz costs $1/2+4=9/2$. Chord squared equals twice price, so each cube's other faces contribute at least $2(1-q_P)/9$ to $E_1+E_2$. The four sets of five are disjoint and the center face counts twice. Hence at every translate off (5)'s event
$$
 \frac{26}{9}(1-q_P)\le E_1+E_2\le2(K+a),\qquad
 1-q_P\le\frac9{13}(K+a).                                               \tag{6}
$$
The finite six plane choices add only a constant to (5). Thus at $K=1$, for every $a>0$ all faces simultaneously have $q_P\ge(4-9a)/13$ with probability tending to one. The same exceptional integrals with fixed original source rows, including each of the two Ward histories, obey the comass estimates in the linked sampling review. For a target rate $N^{-p}$ choose $a>pK/4$ with the original row-norm factors included.

For a full gap on typical fine fields at $K=1$, it now suffices to bound (1) above the target from below on one finite patch with $E_\mu\le1+a$ on each axis for some fixed $a>0$. Only links read by the actual cell and its October predictors enter this test. The compatible original seam is removed by a local spin frame on the patch for all sufficiently large $N$. A local gauge can fix a spanning tree, leaving a compact constrained product of $SU(2)$ link variables; the exact branch tests and their tag weights enter $G_U$ as in (1). Equations (4) and (6) give distinct subsets and bounds. The matrix inequality on the entire action-constrained domain, the physical signed endpoint signs and the fitted mass remain open.
