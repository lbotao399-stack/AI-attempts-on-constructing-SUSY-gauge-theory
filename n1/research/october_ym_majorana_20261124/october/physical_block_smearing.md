# Physical tests of the integrated October fermion blocks

Issue 149, Wilson–Majorana B08/C14. Li Botao and OpenAI Codex. Use the thermal law, fixed physical side $\ell$, signed vacuum, clover sources $J$ and negative running mass of the [fine spacetime estimate](physical_majorana_smearing.md). Integrate the terminal gauge and fermion fields. For the odd ratio $\ell_j\ge3$ at step $j$, put $L_0=1$ and $L_j=\ell_j L_{j-1}$. Write $Q_j$ for the centered adjoint transport average in that step's sampled gauge field. It is a spin-trivial contraction. The [normalized Grassmann transform (5)](../../cliff40_20261126/01/composed_kernel_and_gap.md) decomposes the outgoing field into $Q_j/\sqrt{\ell_j}$ times the incoming field and an independent Grassmann Gaussian. After stripping the unitary charge its covariance is $I/\ell_j$.

**Exact contact.** For a test $f_i$ on level $j$, its row $F_i$ is defined with the cell volume and field power at spacing $aL_j$. Thus $\|F_i\|_2=\sqrt{aL_j}\,\|f_i\|_{aL_j,2}$ in the grid norm of the fine spacetime estimate. Repeated substitution in the normalized transform gives the fine row $F_i Q_j\cdots Q_1/\sqrt{L_j}$. The row on the standardized innovation at step $s\le j$ is $\sqrt{L_{s-1}/L_j}\,F_i Q_j\cdots Q_{s+1}$. Empty products act as the identity. Before charge insertion the covariance of all innovations seen at level $j\ge1$ is therefore
$$
 c_{L_j}=\frac1{L_j}\sum_{\substack{1\le s\le j\\\mathrm{innovations}}}
 L_{s-1}(Q_j\cdots Q_{s+1})(Q_j\cdots Q_{s+1})^*,\qquad
 \frac{I}{\ell_j}\preceq c_{L_j}\preceq\frac{3I}{2\ell_j}.                 \tag{1}
$$
Here $^*$ denotes the Hermitian adjoint, and the inequalities are positive quadratic-form inequalities. The last summand gives the lower bound. Contraction of each suffix and $L_{s-1}\le3^{s-j}L_{j-1}$ give the upper bound. The covariance at level zero is zero. The true Majorana pairing restores the skew charge $C_j^{-1}$. Rows on different levels share all innovations through the smaller level.

**The contribution from the original fine field.** Write $\mathcal Z_{\rm contact}(J,\xi)$ for the source polynomial obtained by retaining only the innovations, while integrating their exact conditional Gaussian polynomials against the original signed measure on gauge histories with the same clover exponential. The constant terms of $\mathcal Z$ and $\mathcal Z_{\rm contact}$ both equal $Z(J)$. With the exterior norm and radii $r_i$ of the fine estimate and $j_i$ the level of test $i$, set
$$
 X=K\sqrt{a\beta}\sum_{i\;\mathrm{tests}}r_i\|f_i\|_{aL_{j_i},2},\qquad
 Y=\sum_{i\;\mathrm{tests}} r_i\|f_i\|_{aL_{j_i},2}
       \sqrt{a\sum_{\substack{1\le s\le j_i\\\mathrm{innovations}}}L_{s-1}} .
$$
Then
$$
 \|\mathcal Z-\mathcal Z_{\rm contact}\|_r
 \le(1+Ce^{-c_0\beta^2})e^{C_*\|J\|_*^2}(\cosh X-1)\cosh Y .             \tag{2}
$$
Indeed, assign each selected test to the fine field or the joint innovation space. The fine degrees are even. The Pfaffian of the innovation rows has modulus bounded by the product of their norms. Its determinant is a pairing of the exterior product of these rows with its charge transform, and the unitary charge and Hadamard inequality give the bound also at dependent rows. For the other rows take the supremum of the absolute undivided fine coefficient over unit vectors on the whole fine lattice. The innovation bound is deterministic. This fine supremum is gauge invariant and gives exactly the tilted, signed-normalized integral in [the all-degree proof](joint_majorana_clover_sources.md). Each fine row costs at most $K\sqrt{a\beta}\,\|f_i\|_{aL_{j_i},2}$, also with measurable unitary path transports. Summing over distinct test labels is bounded by allowing the two even subsets to be chosen independently. Positive fine degree gives $\cosh X-1$ and all innovation degrees give $\cosh Y$. This proves (2) through fine Pfaffian zeros.

For bounded $\|J\|_*$ and bounded total weighted grid norm, $a L_j\le\ell$ bounds $Y$ uniformly, hence the right side of (2) is bounded by a constant times $a\beta$. This comparison permits coarse cells of fixed physical size. On the clover vacuum ball and $X+Y\le1/3$, both polynomials divided by $Z(J)$ differ from one by exterior norm at most $125/672$, by the even-subset estimate for $\cosh(X+Y)-1$. Telescoping the powers in the logarithm bounds the difference of their logarithms by $672/(547|Z(J)|)$ times the right side of (2). The contact polynomial retains its gauge-history dependence under the integral.

**Exact mesh criterion.** For bounded physical test norms at one chosen level $j=j(N)\ge1$, every positive even degree tends to zero if $aL_{j-1}\to0$, uniformly for bounded $\|J\|_*$. Indeed (2) removes the fine part and (1) bounds each remaining test weight by $\sqrt{3aL_{j-1}/2}\,\|f_i\|_{aL_j,2}$. This argument also works simultaneously over test levels whose largest predecessor spacing tends to zero, with bounded total weighted norm.

Conversely, set $J=0$, take any row $F$ on that level of unit grid test norm and pair it with the row whose transpose is $C_j F^*$. With the order chosen so that the contact has positive sign, it equals $F c_{L_j}F^*$ on every history. By (1) it lies in $[aL_{j-1},3aL_{j-1}/2]$. The negative variation of the normalized signed gauge-history integral equals $(Z_{\rm abs}/Z_m-1)/2\le Ce^{-c_0\beta^2}$ by the [seam and sign comparison](inhomogeneous_angular_frame_tails.md). Subtract the lower endpoint before integrating. Restoring the fine term from the two-row bound gives
$$
 \operatorname{Re} Z_{\{1,2\}}(0)\ge
   aL_{j-1}(1-Ce^{-c_0\beta^2})-C'a\beta .                             \tag{3}
$$
Thus any subsequence with $aL_{j-1}$ bounded below has an actual nonvanishing tested coefficient. At $J=0$, vanishing for the full class of canonically smeared tests on that level is equivalent to vanishing of its predecessor spacing. Equation (3) is an overlapping charge-pair contact. It supplies no separated Ward fit.

**Separated physical blocks.** Expand each coarse support into all its fine descendants in the nested centered fermion cells. Two tests on possibly different levels with disjoint descendant sets have no cross contact. Indeed a common innovation site at an earlier level would contribute its entire fine cell to both descendant sets. The charge is site local. Paths entering $Q_j$ can depend on other gauge links while its fermion columns belong to its own cell. If the descendant sets have periodic temporal separation at least $t$ in fine steps, both remaining rows are fine means on those sets. For each fixed $0<c<29/100$, the separated fine estimate gives
$$
 |Z_{\{1,2\}}(J)|\le (1+Ce^{-c_0\beta^2})e^{C_*\|J\|_*^2}
  K^2a\beta(1+c/\beta)^{-t}\,
  \|f_1\|_{aL_{j_1},2}\|f_2\|_{aL_{j_2},2}.
$$
For bounded test and clover-source norms at fixed positive physical separation of the descendant sets, the coefficient decays faster than every inverse power of $N$, even when an individual coarse cell has nonvanishing physical size.

[Independent AI calculation](physical_block_smearing_review.md)
