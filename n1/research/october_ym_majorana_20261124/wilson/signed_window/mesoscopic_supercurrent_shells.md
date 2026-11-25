# Two nonzero local supercurrent contacts in the signed Wilson measure

Use the thermal Wilson–Majorana lattice, $g^2=K/\log N$ with $K>0$, and any real $m_N\to0$ with $-d_0(\beta)/2\le m_N\le1/2592$ in the [proved signed interval](uv_supercurrent_limit.md). In the notation of the [two-sided original current](../mass_root/separated_point_split_ward_mass.md), $S_\mu$ uses both transported endpoints and the coefficient $-\Gamma_p\gamma_\mu$ in each positive plaquette plane $p$, with $\Gamma_{ij}=\gamma_i\gamma_j$ for $i<j$. Divide each four-corner clover by $g$. Take two local gauge-invariant original insertions. At the origin use the squared $12$ clover $g^{-2}F_{12}^aF_{12,a}$. At $y$ use the barred gluino-glue component $g^{-1}F_{12,a}\bar\lambda^a$, with $\bar\lambda=\lambda^T C$ and the original adjoint color metric. Subtract the actual expectation of the squared clover. This is precisely the connected three-insertion functional since each odd one-point function vanishes.

Fix $y=r e_0$ with $r>0$ in mesoscopic units, where $e_0$ is the Euclidean time vector, and put the second insertion at the fine site $\lfloor R y\rfloor$. Let $\chi$ be smooth, compactly supported, constant near the origin and near $y$. Sample its forward fine-link difference as $\chi((x+e_\mu)/R)-\chi(x/R)$. The original link current has backward divergence, so the following is the signed sum-by-parts convention. There is a common $L_N\to\infty$, $L_N\le\sqrt N$, such that for $R=R_N\to\infty$, $R\le L_N$,
$$
\begin{aligned}
 &-R^8\sum_{\substack{x\;\mathrm{fine\ sites}\\\mu\;\mathrm{coordinate\ directions}}}
  [\chi((x+e_\mu)/R)-\chi(x/R)]\\[-2pt]
 &\quad\times
 \left\langle S_\mu(x)\,
    g^{-2}F_{12}^a F_{12,a}(0)\,
    g^{-1}F_{12,b}\bar\lambda^b(\lfloor R y\rfloor)
 \right\rangle_c
 \longrightarrow
 \frac{6\gamma_1\gamma_2}{\pi^4 r^8}[\chi(0)-\chi(y)] .
\end{aligned}                                                       \tag{1}
$$
The two choices of enclosing window give opposite nonzero contacts, and a window enclosing both gives zero. Every local insertion is color invariant before the gauge integral.

**Lattice limit on the shell.** At each fixed $R$ the [joint microscopic theorem](joint_microscopic_gluino_curvature.md) evaluates the entire finite sum in the actual signed normalization. The limiting Maxwell and Wilson–Majorana fields are independent Wick fields with all original spin and color indices. Centering the squared clover removes its only internal contraction. A contraction of the current's clover with the gluino-glue clover would leave that internal contraction and hence cancels. There are exactly two remaining gauge pairings, each joining the two squared-clover legs to distinct marks. The gluino contracts only between the two odd insertions. In the common transported frame there are three equal color contributions. The two endpoint terms in the original current average to one copy of its continuum kernel. All three sites are separated on the support of the differentiated window, including after the bounded endpoint shifts, for large $R$.

The massless free Wilson propagator times $R^3$ and each clover covariance times $R^4$ converge uniformly when their rescaled arguments range through a compact set disjoint from zero. These are the [free Fourier estimates for the original clover and Wilson numerators](uv_supercurrent_limit.md). The lattice kernel of the connected product times $R^{11}$ consequently converges uniformly on each such shell. The scaled first difference $R[\chi((x+e_\mu)/R)-\chi(x/R)]$ tends uniformly to the coordinate derivative, and $R^{-4}$ times the site sum gives its Lebesgue integral. At stage $j$ take all original coordinate tensors of degree at most $3j$ in the finite box $[-j^2,j^2]^4$, including their local clovers, split variants and the disconnected factors. Choose increasing $N_j\ge j^2$ ensuring absolute errors at most $e^{-j^2}$ on that finite list for every $N\ge N_j$, and put $L_N=\max\{j:N_j\le N\}$. For any fixed compact window and any fixed $r$ the shell and marked point lie in this box eventually for every $R\le L_N$. The finite sums and field rescalings cost only a fixed power of $j$, giving (1) on this single diagonal. The physical radius $\ell R/N$ tends to zero at torus side $\ell$.

**Both residues.** In fine-scale continuum units write $D(x)=1/(4\pi^2|x|^2)$ for the scalar Green kernel, $S(x)=\gamma_\mu x^\mu/(2\pi^2|x|^4)$ for the gluino covariance and $G_{mn,ij}(x)$ for the per-color curvature covariance. In the original Cartesian frame its components are
$$
 G_{mn,ij}=-\delta_{nj}\partial_m\partial_iD
 +\delta_{ni}\partial_m\partial_jD
 +\delta_{mj}\partial_n\partial_iD
 -\delta_{mi}\partial_n\partial_jD .
$$
After removing the factor $-6G_{12,12}(-y)$ the current kernel on the shell is the sum over the six planes $p$ of $\Gamma_p\gamma_\mu G_{p,12}(x)S(x-y)$, with the displayed Clifford order. Since $-\Delta D=\delta_0$, the Maxwell divergence is $(\delta_{n2}\partial_1-\delta_{n1}\partial_2)\delta_0$ in the component $\partial^m G_{mn,12}$. The completely antisymmetric Clifford contribution vanishes by the distributional Bianchi identity. Thus the divergence of the connected current, tested against $\chi$, equals
$$
 6G_{12,12}(-y)\left\{
   [-\gamma_2\partial_1 S(-y)+\gamma_1\partial_2 S(-y)]\chi(0)
   -\sum_{\substack{p\;\mathrm{positive\ planes}}}
          \Gamma_pG_{p,12}(y)\chi(y)\right\}.
$$
The second term uses $\gamma^\mu\partial_\mu S=\delta_0$ at the barred gluino. The products of distributions have disjoint singular supports. Terms differentiating $\chi$ at either marked point vanish by its local constancy. On the time axis $G_{12,12}(\pm y)=1/(\pi^2r^4)$, all other $G_{p,12}(y)=0$, and $\partial_i S(-y)=\gamma_i/(2\pi^2r^4)$ for $i=1,2$. Anticommutation gives (1).

The [October translation shell](../../october/TranslationShells.lean) uses the same separated-window geometry for the pure stress tensor. Equation (1) concerns the Wilson supercurrent and the two displayed physical local words on the shrinking-length trajectory. The supercurrent normalization and collision contacts at nonshrinking physical separations are still required for E12.
