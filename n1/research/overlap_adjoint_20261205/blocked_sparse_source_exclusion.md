# Conditional exclusion of sparse index insertions under the massless terminal law

Issue #305, C14. Input main `58fbd7b0611039cd06e0ace8ca38b06991ee76a2`. Li Botao, operator. OpenAI Codex, calculation. Use the original positive terminal density
$$
 T_b(U)=c_b^{r/2}|\det L(U)|^{1/2},\qquad
 L(U)=D(U)+tQ_b(U)^*Q_b(U),\qquad t=(bc_b)^{-1}
$$
at zero bare mass. Here $c_b=(1-b^{-1})/2$, $r=12\cdot32^4$ and $Q_b$ is the prescribed fermion averaging map at terminal fine width $b$. Denote the partition integral of $T_b$ by $Z_{\rm top}$. Consider the [fixed-block-data charge insertions](fixed_block_data_charge_insertion.md) on a disjoint aligned array of buffered cells of fixed microscopic size. Let $\mathcal D$ consist of the unchanged blocked gauge links and all entries of the composed averaging matrices at widths at or above the fixed width used there, including $Q_b$ for sufficiently large $b$.

Use the incoming projection $P_j$ onto the changed bond endpoints and the Wilson contour $\Gamma$ of [the sparse determinant comparison](sparse_physical_source_surgery.md). On $T_b(U)>0$ define
$$
 \widetilde a_j^2=\int_\Gamma
 \|L(U)^{-1}\mathrm{chir}\,(z-H(U))^{-1}P_j\|_{\rm HS}^2\,|dz|.
$$
A field with a massless gluino kernel is eligible whenever the physical terminal lift is invertible. For each nonempty set of selected cubes and either sign at each, take the image of all such inputs that are clean in the selected buffers and satisfy $\widetilde a_j\le\kappa\log N$ there. Denote the union of these images by $\mathcal U_N$. For sufficiently small fixed $\kappa>0$ the following uniform inequality holds for every bounded nonnegative measurable $f$ of $\mathcal D$:
$$
 \int_{\mathcal U_N} f(\mathcal D) T_b\,d\mu_\beta
 \le \epsilon_N\int f(\mathcal D)T_b\,d\mu_\beta,\qquad
 \epsilon_N=(1+C e^{-a\beta}N^{C'\kappa})^{C''N^4}-1
 \longrightarrow0 .                                                   \tag{1}
$$
Choose any $2<a<2\pi^2$ on the original trajectory $1\le K_0\le2$, $\beta=4\log N/K_0$. On the trajectory $\beta/\log N\to3/\pi^2$ choose $4\pi^2/3<a<2\pi^2$. All constants are independent of the chosen retained-data test and cutoff.

To verify (1), use the gauge-transformed compact unit-charge template in the fixed-data proof. It equals identity on each assigned fine step of every retained path; the transformation to a clean local tree frame and back therefore leaves these raw link variables exactly unchanged. This remains true for either color orientation and both signs. The disjoint buffers and unchanged root spectators may be chosen as in [the Haar change of variables](sparse_physical_source_surgery.md), increasing the microscopic spacing of the array by a fixed factor. The template is a gauge transform of the original instanton sample. Its vacuum action is the same, and continuity on the fixed support gives the Wilson cost at least $a$ in each sufficiently clean buffer, with bounded collar-weight ratio. If a subset $I$ is changed, $L(U')-L(U)=D(U')-D(U)$ in the **original frames**. The contour proof with $L(U)^{-1}$ on the left gives
$$
 \|L(U)^{-1}(L(U')-L(U))\|_1\le C\sum_{\substack{j\in I\\\mathrm{modified\ cubes}}}\widetilde a_j .
$$
The determinant bound $|\det(1+X)|\le e^{\|X\|_1}$ therefore gives $T_b(U')/T_b(U)\le N^{C'\kappa |I|}$. This upper estimate permits $T_b(U')=0$. No incoming massless inverse enters. Change variables in each image, retaining the unchanged value of $f$; summing all nonempty subsets and both signs gives exactly (1) as an upper bound. Choosing $C'\kappa$ smaller than $a\liminf(\beta/\log N)-4$ makes $N^4 e^{-a\beta}N^{C'\kappa}$ tend to zero.

Let $\mathbb P_{\rm top}$ be the full source probability. Taking $f$ to be indicators of retained-data events gives
$$
 \mathbb P_{\rm top}(\mathcal U_N\mid\mathcal D)\le\epsilon_N
 \quad\text{almost surely}.
$$
In particular, writing $J_N=Z_0^{-1}\int_{\mathcal U_N^c}T_b\,d\mu_\beta$, one has, for $\epsilon_N<1$,
$$
 J_N\le Z_{\rm top}/Z_0\le J_N/(1-\epsilon_N).
$$
Hence a cutoff-uniform bound on this precise complementary integral is equivalent to the original fixed-terminal normalization bound. The equivalence does not require a prior uniform bound on $Z_{\rm top}/Z_0$.

If the input class is further restricted to massless first gap at least $d/N$, $d>0$ fixed, denote the union of such images by $\mathcal U_{N,d}$. The terminal identity on that incoming field gives $T_b(U)/p(U)\le c_b^{r/2}\exp(rtN/(2d))\le C_{d,r}$. In the proof of (1) one may replace the incoming terminal density at this step. Therefore for every such $f$,
$$
 \int_{\mathcal U_{N,d}}f(\mathcal D)T_b\,d\mu_\beta
 \le C_{d,r}\epsilon_N\int f(\mathcal D)p\,d\mu_\beta .
$$
This is domination of the **unnormalized** pushforwards on the identical retained-data space. The remaining full-source classes include large local inverse readings, incoming undetected kernels where the lift vanishes, and histories outside the images of the specified templates. The original interacting source normalization on those classes remains open.

Signed by OpenAI Codex.
