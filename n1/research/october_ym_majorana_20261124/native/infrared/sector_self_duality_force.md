# Self-duality and gauge-force bounds in the original high-charge source ensemble

Condition on one integer sector $q\ne0$ and arbitrary prescribed native terminal links $U_c$ as in the [original sector-density theorem](arbitrary_terminal_charge_density.md). Use the normalized positive source measure with the complete cell probe $F=B,t=2$. Its fine weight is exactly $e^{-S_g/g^2}\mathcal W(L)$ on this fiber, where $L$ is the regulator's covariant one-cell lift. The normalization is its own positive sector integral. Put $V=N^4$, $R=|q|/(Vg^2)$, and write
$$
 X=S_g-8\pi^2|q|\ge0,\qquad
 D=N^3+\sqrt{N^3V/b^5}+V/b^5 .
$$
In the individual-sector range of that theorem there is a constant independent of all terminal links such that, for $R$ sufficiently large and $t\ge0$,
$$
 \mathbb P_{q,U_c}\{X>C[D+Vg^2(1+\log R)]+2g^2t\}\le e^{-t}.          \tag{1}
$$
In particular $X/|q|\to0$ in every fixed positive moment in the range $R\to\infty$, $V/(b^5|q|)\to0$. At identity terminals one can use $D=N^3$ at every compatible $b$ in the stacked construction. At its exactly minimizing tiled sectors and identity links the stronger bound holds with $D=0$. All these are actual conditional measures with nonzero source weight.

**Integration.** The lower comparison ball gives sector integral at least $(cg)^{9(V-V_c)}\exp[-(8\pi^2|q|+CD)/g^2-CV]$, where $V_c=V/b^4$. To bound the exponential moment of $X/(2g^2)$, remove the constant $\exp[-8\pi^2|q|/(2g^2)]$ and upper bound the remaining sector integral with stiffness $1/(2g^2)$. Retain the fraction $1-\lambda$ of that exponent for the topological bound and use the uniform conditional soft integral at $s^2=2g^2/\lambda$ for the rest. Take $\lambda=L_0/R$ with $L_0$ a sufficiently large fixed constant: then $s^2=2|q|/(L_0 V)$ is within the soft integral's uniform range for every allowed charge density. The positive source weight $\mathcal W(L)$ has supremum $e^{CV}$. The leftover topological factor after division by the lower bound costs $\exp[4\pi^2\lambda|q|/g^2]=\exp[4\pi^2L_0 V]$. The ratio of Haar powers costs at most $g^{-12}(C\sqrt R)^{9(V-V_c)}$, and $|\log g|\le CV$ on logarithmic running. Therefore
$$
 \log\mathbb E_{q,U_c}e^{X/(2g^2)}
       \le C[D/g^2+V(1+\log R)] .
$$
Markov's inequality gives (1). Integration of the tail proves the claimed moment control. For fixed $x>0$ a sharper leading bound follows by using $uX/g^2$ for any fixed $0<u<1$ in the identical computation (now $s^2=g^2/[(1-u)\lambda]$). First pass to the lattice limit, then take $u\uparrow1$:
$$
 \limsup_{N\to\infty}\frac{g^2}{|q|}\log\mathbb P_{q,U_c}\{X\ge x|q|\}\le -x .
$$

**Curvature and force.** In the original action let $F_{\nabla'}$ be the curvature of its shifted connection and use the original Hodge decomposition in the Euclidean metric. Write $F_{\nabla'}^{\mathrm{opp}}$ for the anti-self-dual part at positive self-dual charge and the self-dual part at its negative. The Chern identity on the unaltered bundle gives the pointwise equality
$$
 X=\|F_{\nabla'}^{\mathrm{opp}}\|^2+\tfrac12\|L_{s,U}P\|^2 .
$$
Here the second term is the original positive filtered plaquette term; for the four-corner action use its exact corner average. Both squared contributions therefore satisfy (1) and vanish relative to $|q|$ in all fixed moments. The comparison concerns the action's shifted curvature. The native fermion couples to the original unshifted reconstruction. [Action and filter](../../../../gauge_block.md) · [Four-corner action](../../../../plaquette_rotations.md)

There is also a pointwise gauge-gradient bound inside the true hard domain. At fine link $e$ let $0\le \chi_e\le1$ be the minimum of one and the remaining geodesic admissibility margins in all incident fine faces. On the full original admissible chart each single-link gauge gradient is bounded and the gauge Hessian has uniformly summable rows. These bounds follow from the fixed strictly elliptic polar reconstruction chart and the exponentially summable path kernels. From a given $U$ run the product geodesic with fixed initial left velocities $-\chi_e^2\nabla_e S_g$. Every face distance can increase by at most the sum of the four link displacements, bounded by $Ct$ times its original margin. Thus the geodesic stays admissible, in the same charge sector, up to a fixed time $t_0>0$. The negative initial derivative is $-\sum_e\chi_e^2|\nabla_e S_g|^2$ and the absolute geodesic second derivative is at most $C\sum_e\chi_e^4|\nabla_e S_g|^2$. The topological lower bound holds along the entire path, even though the terminal values along the path may change. Taylor's theorem at small fixed $t_0$ therefore gives
$$
 \sum_{e\ {\rm fine\ links}}\chi_e^2 |\nabla_e S_g|^2\le C X .
$$
The weighted full force inherits (1) with the corresponding constant. For variation tangent to a prescribed fiber the same argument restricts the variables to its free group links in the rooted forest gauge. This quantifies a gauge contribution in these high-charge source sectors. Removing the margins, passing to vacuum correlation functions, and matching the differentiated fermion weight require additional estimates.
