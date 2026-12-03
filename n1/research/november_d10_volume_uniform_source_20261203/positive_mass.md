# Mixed blocking depths at a positive physical mass floor

For the original finite SU(2) Wilson–Majorana law, take spacing $a$, any $\beta>0$, and $m_a\ge\mu a$ with $\mu>0$. Choose finitely many row labels $i$ with possibly different block depths $j_i\ge0$, on admissible tori whose sides admit these blockings. Put $R_j=3^j a$, $\chi_0=\lambda$ and

$$
 \Phi_i=R_{j_i}^{5/2}\sum_y f_i(y;U_{\rm hist})\chi_{j_i}(y),\qquad
 p_i=\sup_{U_{\rm hist}}
       \left(R_{j_i}^4\sum_y\|f_i(y;U_{\rm hist})\|_2^2\right)^{1/2}.
$$

The sum runs over four-dimensional coarse sites and retains the full spin-colour row. Its power of $R_j$ comes from spacetime quadrature $R_j^4$ and the field factor $R_j^{-3/2}$. Paths, row coefficients and any gauge spectator $H$ may depend on temporal links, on the full original gauge configuration and on the actual normalized intermediate gauge kernels. Use the prescribed gauge contractions for physical insertions. For **every** ordered even subset $I$ one has

$$
 \boxed{\displaystyle
 \left|\left\langle H\prod_{i\in I}^{\rm ordered}\Phi_i\right\rangle\right|
 \le \|H\|_\infty\prod_{i\in I}
  \left(\frac{a}{m_a}+\frac{R_{j_i}-a}{2}\right)^{1/2}p_i.}       \tag{1}
$$

Odd coefficients vanish for gauge-only $H$. For the physical **mean** rows obtained by removing the complete joint auxiliary Gaussian contact, replace every parenthesis by $a/m_a$. This estimate is a common mixed-depth corollary of the earlier accretivity, sign, path and Pfaffian results. Hierarchical mean rows at fixed physical resolution with arbitrary bounded spectators already have stronger vanishing estimates on the particular nonnegative-mass running family. PR #268 also treats the full finite polynomial at singular backgrounds. [Earlier hierarchical row theorem, §§3–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage35_followup_20261124/sources/conditional_density_and_full_sources.md) · [Averaged kernels and exact source subtraction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage35_followup_20261124/sources/averaged_kernel_source_corollary.md) · [PR #268 Majorana source dictionary](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/chiral/MAJORANA_SOURCE_BRIDGE.md)

### Joint covariance and its exact row cost

Fix the actual full gauge history. The recursion is $\chi_j=3^{-1/2}Q_{j\leftarrow j-1}\chi_{j-1}+3^{-1/2}\xi_j$, in the sense of normalized Grassmann integrals. The independent auxiliary $\xi_j$ have covariance $C_j^{-1}$. The full block path averages have disjoint cell supports and orthogonal adjoint transports, with their prescribed AP signs. Each $Q_{j\leftarrow h}$ is the composed coisometry, including $Q_{j\leftarrow j}=1$, and has norm one. Their intertwining with charge conjugation gives the mixed auxiliary block for $j\le k$ as $(1-3^{-j})3^{-(k-j)/2}C_j^{-1}Q_{k\leftarrow j}^{T}/2$. This is the covariance in the joint source polynomial with the established left-tag sign. [Complete cross-depth identity, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage35_followup_20261124/sources/wilson_source_compatibility.md#L215-L245)

The original Wilson stencil has $\operatorname{Re}D_W\ge m_a I$ including the antiperiodic temporal shift. Consequently $\|D_W^{-1}\|\le1/m_a$. The original oriented Pfaffian is positive at every background for $m_a>0$. After factoring it out, all fine and auxiliary contractions are represented by the direct-sum skew contraction

$$
 M=\operatorname{diag}\big(m_a D_W^{-1} C_0^{-1},\,C_1^{-1},\ldots,C_J^{-1}\big),
 \qquad J=\max_i j_i .
$$

All $C_h$ are unitary. For a row $f=f_i$ at depth $j=j_i$, use the fine component $r_0=R_j^{5/2}3^{-j/2}m_a^{-1/2}f Q_{j\leftarrow0}$ and noise components $r_h=R_j^{5/2}3^{-(j-h+1)/2}fQ_{j\leftarrow h}$ for $1\le h\le j$; other components vanish. Expanding $r_iMr_\ell^T$ reproduces every actual mixed contraction. With $\|f\|_{R_j,2}^2=R_j^4\sum_y\|f(y)\|^2$, the squared fine norm is $(a/m_a)\|f\|_{R_j,2}^2$. The sum of squared noise norms is $R_j\sum_{h=1}^j3^{-(j-h+1)}\|f\|_{R_j,2}^2=(R_j-a)\|f\|_{R_j,2}^2/2$. Coisometry gives these identities even when the row itself depends on the transports. Shared noise components are essential for distinct depths. Deleting all noise components yields the stated mean-only price. [Positive mass sign and accretivity, Eqs. (3)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage35_20261124/currents/positive_mass_contact.md)

For $n=|I|$ even, let $L$ stack the selected rows $r_i$. The normalized Gaussian coefficient is $\operatorname{Pf}(LML^T)$ up to its source-order convention. Taking the exterior power of the matrix product bounds $|\det(LML^T)|$ by $\|\bigwedge^nL\|^2\|\bigwedge^n M\|\le\prod_i\|r_i\|^2$. Taking a square root retains all Wick pairings without a factorial. This argument also covers rank-deficient rows and coincident fields. Multiplication by the positive original Pfaffian, integration against the normalized intermediate gauge kernels and division by the original $Z_{m_a}$ gives (1). A gauge-sector indicator can multiply $H$ before integration. The same bound holds with the sector's own denominator if that sector has positive mass, by applying the pointwise estimate on it. All gauge histories enter for $H=1$. [Earlier CAR argument without a pairing count, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage45_curved_20261124/sources/pairing_independent_source_bound.md)

### Compact physical tests and the limit order

For any nonnegative source weights $w_i$, sum (1) over the ordered subsets. With $b_i=(a/m_a+(R_{j_i}-a)/2)^{1/2}p_i$, the full weighted exterior coefficient sum is bounded by $\|H\|_\infty\sum_{I:\,|I|\ {\rm even}}\prod_{i\in I}w_i b_i$. For $n$ labels this accounts for all $2^n$ ordered subset coefficients, including the vanishing odd ones. These are complete linear-source insertions and auxiliary contacts. An independently renormalized local composite can have row costs outside this class.

If $R_{j_i}\le R_*$ and a row is supported in a fixed physical rectangle of side lengths $\ell_\nu$, then $p_i\le\prod_{\nu=0}^3(\ell_\nu+R_*)^{1/2}\sup_{y,U_{\rm hist}}\|f_i(y;U_{\rm hist})\|_2$. Thus (1) supplies an order-zero compact-test seminorm with per-row prefactor at most $(\mu^{-1}+R_*/2)^{1/2}$ at every cutoff and every physical period containing the chart. It is uniform through cutoff removal at fixed physical period followed by growth of that period, whenever corresponding limits exist. At fixed $\mu$ the mass restriction is on the original **bare** $m_a/a$, with no identification with a renormalized Ward mass. Its price diverges as $\mu\downarrow0$; positive probability and the inverse estimate also fail as a combined argument on the negative bare Ward interval. No D10 bound on the full massless signed hierarchy follows.

### The path-average kernel and tags mixing several depths

The same **inequality** (1) also applies to the literal centered October ratio-three kernel on the original Wilson field. Its successive matrices are contractions: a convex average of orthogonal transports on each disjoint cell need not be a coisometry. Equation (1) of its composition proof gives the same independent noise at each stage; equations (4)–(7) retain the genuine matrix-valued accumulated contact. Keep the same rows \(r_h\) in the direct sum above and take upper bounds on their norms. The geometric sum still bounds the squared cost by \(a/m_a+(R_j-a)/2\). For \(j\le k\) the noise block is now \(3^{-(k-j)/2} c_{3^j} C_j^{-1}Q_{k\leftarrow j}^T\), with \(c_1=0\) at depth zero. Replacing \(c_{3^j}\) by a scalar equality would be incorrect. The noise cost comes from the actual accumulated contact. The physical mean-only bound removes this complete joint auxiliary covariance. [Literal normalized kernel and complete contact matrix](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md#L13-L91)

A single physical external tag may be a finite sum of rows at several depths. Write \(p_{ij}\) for the individual physical test norms. In the common direct sum, the **same** fine or auxiliary coordinates occur in several summands. By the triangle inequality within each component and orthogonality between independent components, a valid squared price for tag \(i\) is
\[
 \frac{a}{m_a}\Big(\sum_j p_{ij}\Big)^2+
 \sum_{h\ge1}\Big(\sum_{j\ge h}\sqrt{R_j}\,3^{-(j-h+1)/2}p_{ij}\Big)^2 .
\]
The determinant argument for the full marked coefficient is unchanged. For example this price is at most \((\mu^{-1}+R_*/2)(\sum_jp_{ij})^2\) by Minkowski and the same geometric sum. Neither an inverse of the collapsed pin nor independence of the different-depth **tags** is used. There is no identification of a fixed positive lower bound on the bare mass in physical units with the renormalized softly broken theory proposed in [PR #298](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/298).
