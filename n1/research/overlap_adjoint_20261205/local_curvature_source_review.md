# Independent review of the curvature cells and their Majorana source

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap C14/C15, main input `5e0e6f2e3e51f0a328380e0d702810aa45a249cb`. Li Botao, operator. OpenAI Codex `thermal_scope`, independent internal review. Reviewed [local_curvature_source.md](local_curvature_source.md), Git blob `1d8e7bbf3164273d50fe6360394a9f623728f4fe`, SHA-256 `4d2b73e75d2421a7bc166e6c6164b6e36c03a208df25811962f205eace4d3b28`.

**Cell data and all-field count.** The [Wilson form inequality](plaquette_low_mode_count.md) inspects elementary faces with a vertex at graph distance at most four from the site. Every endpoint of every edge of such a face is at distance at most six. The internal Neumann bonds are in the cell. This gives a six-step input collar for each matrix $G_B$, including boundary cells on the periodic gauge torus. The global inverse in $Q_b A^{-1}G$ has a separate input dependence. Each face is counted at most $4\cdot9^4$ times on summing the site potentials. With $a=\ell^{-2}$ and $\widetilde W$ as in the manuscript, this gives $\sum_x\widetilde W(x)^2\le C(E+Va^2)$ on every field. The strictly positive seed $a^2$ inside the square root and the smooth cutoff at both spectral thresholds give smooth cell matrices even through eigenvalue multiplicities.

On each cube let $X_B=L_B-2\widetilde W$. The shifted Neumann heat estimate in [the cell count](block_local_soft_space_review.md) gives
$$
 \#\{L_B+a-Y\le0\}\le16 C_H\sum_{\substack{x\in B\\\mathrm{sites}}}Y(x)^2
$$
for any nonnegative scalar site potential $Y$. For a vanishing site value its heat-integral contribution is zero. Apply this to $Y=2\widetilde W+3a$ for the count of $X_B\le2a$. Since $g_\ell$ vanishes at and above $2a$ this bounds the rank of $G$ by $C(E+Va^2)$ on the full field space. Also $X_B+G_B^2\ge a$ by scalar functional calculus. Reintroducing crossing bonds costs a positive form, hence $14\operatorname{Re}D+G^2\ge (L+a)/2$. This implies $\operatorname{Re}(D+G^2)\ge(L+a)/28$ with the manuscript's coefficient.

**Trace integration.** For every $t\ge0$, the number of eigenvalues of $X_B$ strictly below $-t$ is at most the count for $L_B+a-(2\widetilde W+a-t)_+\le0$ by quadratic-form ordering. The same shifted estimate bounds it by $16C_H\sum_x(2\widetilde W(x)+a-t)_+^2$. Layer integration at each individual site gives
$$
 \int_0^\infty(2\widetilde W(x)+a-t)_+^2\,dt
   =\tfrac13(2\widetilde W(x)+a)^3 .
$$
With $g_\ell(x)^2\le3a\,\mathbf1_{x<2a}+(-x)_+$ and $a(2\widetilde W+3a)^2\le9(\widetilde W+a)^3$, this proves the trace estimate with a uniform constant. It also covers the flat cell's Neumann zero modes.

**Exact Gaussian comparison.** Put $A=D+G^2$ and $S=1-GA^{-1}G$ as in the manuscript. The charge transpose $A^T=CAC^{-1}$ and $G^T=G$, $CG=GC$ give
$$
 C^{-1}(A^{-1}G)^T=G A^{-1}C^{-1}.
$$
For the positive mass deformation $D_m=m+(1-m)D$ the determinant lemma gives $\det D_m=\det A_m\det S_m$. The quaternionic reality and the accretive homotopy from the identity make each normalized Pfaffian the positive square root of its determinant. Indeed, with $K=GA_m^{-1}G$, one has $\operatorname{Re}K\ge K^*K$ and hence $\operatorname{Re}(1-K)\ge (1-K)^*(1-K)$. The Schur inverse identity for $D_m$ therefore yields exactly the two source exponents with the positive sign of the [original ordered source convention](terminal_spectral_sources.md). The transferred row is $b^{-1/2}Q_b A_m^{-1}G$, its ordinary transpose supplies the right factor, and its original contact is $c_b C^{-1}$ in the source exponential. At $m=0$ the bound $\|A_m^{-1}\|\le28\ell^2$ allows passage to the limit in the undivided polynomial. Both actions agree on the entire source algebra, also when the vacuum vanishes. The auxiliary summand $\ker G$ contributes exactly its own charge Pfaffian divided by itself on every rank stratum.

**Original gauge units.** On a unit-row word of degree $k\le r$, the reversed exponential inserts an even subset of $2j$ rows at a cost bounded by $(28\ell^2/b)^j$, since the operator norm bounds each induced Pfaffian by its $j$th power. The original pointwise envelope bounds each complementary word by $C_rT_b$. For $\ell^2/b\le1$ the finite sum over nonempty choices is at most $C'_r(\ell^2/b)T_b$. The absolute values of the top coefficients therefore differ by at most this error. For the least ternary power $\ell\ge\beta^{1/4}$ on the given sequence, $\ell^2/b<288\sqrt\beta/N$. The discarded top costs $C_re^{-2V}Z_0$ and its full integral is at least $2^{-r/2}Z_0$. These prove the two relative errors using the same unrestricted denominator as the original source argument.

**Finite algebra check.** An exact rational bordered-Pfaffian replay in SymPy 1.14.0 compared all eight even coefficients at each of four fixtures. In spin-major order the fine space was four spin coordinates times three site coordinates, with $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$, $C=\mathrm{diag}(-J,J)\otimes1_3$, and the real off-diagonal four-spin matrix $\gamma_4=\left(\begin{smallmatrix}0&1_2\\1_2&0\end{smallmatrix}\right)$. Take
$$
 D=(1+\gamma_4\otimes\mathrm{diag}(J,0))^{-1}
         [1_4\otimes\mathrm{diag}(1,1,0)],\qquad
 G=1_4\otimes(1,0,1)^T(1,0,1)/3 .
$$
The fine masses were $0,1/7$, the block width $9$, and the two coisometries had site rows $(3/5,0,4/5)$ and $(1,0,0)$. For each even subset of source indices one takes the corresponding border of $\left(\begin{smallmatrix} CD_m&R^T\\-R&c_b C_{\rm terminal}^{-1}\end{smallmatrix}\right)$ with $R=Q_b/3$. On the auxiliary side replace its upper-left block by $CS_m$, its row by $RA_m^{-1}G$, and add $R A_m^{-1}C^{-1}R^T$ to the source block. Division by the respective charge Pfaffians and multiplication of the auxiliary result by $p_{A_m}$ gave 32 exact equalities. The two massless absolute top values were $64/50625$ and $0$ in this four-coordinate fixture.

The rank, trace and ordered-source claims pass at the stated cutoff and original gauge normalization. The normalized gauge integral of the retained terminal word remains the C14 obligation.
