# First averaged Wilson–Majorana block and its 68 local coefficients

Human operator Li Botao. Derivation by OpenAI Codex, 24 November 2026. The fine lattice has side-three cells, the original thermal spin structure and the complete adjoint Majorana field. Take the bare Wilson input, $|m|\le1/2592$, $0<g\le g_0$, and every real coarse connection $V$ whose plaquette curvature is at most $\delta_0$. The constants $g_0,\delta_0>0$ are independent of each other and of the volume. They can be taken as the common restrictions in [center.md](center.md), [stability.md](stability.md) and [budget.md](budget.md). The fine integral extends over the entire compact fiber at each such $V$.

## Absolute density

Write $V_c$ for the number of coarse cells, $U_*=E(V)\exp(i v_k(V)\cdot\sigma/2)$ for the finite gauge center in [center.md](center.md), and $U=U_*\Phi^p(W)$ in forest frames. The relative Pauli vector of an input nonforest link is $g\phi_e$, so $W_e=\exp(i g\phi_e\cdot\sigma/2)$. For one averaged edge, $M$ is the original mean of 81 path matrices, $t=\sqrt{\det M}$ and $q=\operatorname{tr}(V_e^{-1}M)/2$ on the compact real fiber. With probability Haar $dH$ on $SU(2)$ the absolute normalized kernel is

$$
\begin{aligned}
 Z(y)&=\int \exp[y\,\operatorname{tr}(Y)/2]\,dH(Y),&
 K_0&=e^{4/g^2}/Z(4/g^2),\\
 V_g&=4(1-q)+g^2\{\log Z(4t/g^2)-\log Z(4/g^2)\},&
 K_0 e^{-V_g/g^2}&=e^{4q/g^2}/Z(4t/g^2).
\end{aligned}
$$

The action $\mathcal S$ contains $2\|1-U_p\|^2$ for each positive fine plaquette $p$ and $V_g$ for each positive coarse edge. There are $6\cdot81=486$ such plaquettes and four normalized gauge kernels per cell. The forest change has 80 independent nonroot Haar rotations of mass one per cell. There are $4\cdot81-80=244$ independent nonforest links per cell. For one such link

$$
 dH(W_e)=\frac{g^3}{16\pi^2}
 \left[\frac{\sin(g|\phi_e|/2)}{g|\phi_e|/2}\right]^2
 {\bf1}_{g|\phi_e|\le2\pi}\,d^3\phi_e .
$$

For the $732=3\cdot244$ real coordinates in a cell let $\gamma_x$ be standard Gaussian probability and $p_r=\gamma_x(|\phi_x|\le r)$. Thus

$$
 p_r=1-e^{-r^2/2}
 \sum_{\substack{0\le j\le365\\\text{radial integral}}}\frac{(r^2/2)^j}{j!},\qquad
 d^{732}\phi_x=(2\pi)^{366}e^{|\phi_x|^2/2}\,d\gamma_x .
$$

For the original fine Wilson operator $D_W$, forest average $Q$, and charge matrix $C$, the lifted operator $L=D_W+Q^\dagger Q$ is accretive. At any compact fine field write $G=L^{-1}$ and $D_{\rm out}=3\mathbf1-3QGQ^\dagger$. The fine Berezin integral supplies $3^{-6V_c}\mathcal W_f$, where $\mathcal W_f=\operatorname{Pf}(CL)/\operatorname{Pf}C=\exp(\operatorname{Tr}\operatorname{Log}L/2)$. The measure for the remaining spinors is the source's $d_C\chi$. At fixed orbits the exponent contains $-\chi^TC D_{\rm out}\chi/2+\sqrt3\,\eta^TGQ^\dagger\chi-\eta^TGC^{-1}\eta/2$, with every original source $\eta$ expressed in its original rotated forest frame. [Exact source identity and kernel bounds](../../stage40_followup_20261124/compact/global_compact_sources_and_surgery.md) · [Oriented Pfaffian branch](../../stage40_followup_20261124/compact/global_compact_inverse_logarithm.md)

Let $\Xi$ be the decorated hard-component sum with good probabilities $p_r^{-1}{\bf1}_{|\phi_x|\le r}d\gamma_x$, as in (2) of the [one-copy logarithm](../../stage40_followup_20261124/extraction/one_copy_connected_logarithm.md), with the group-map Jacobian and Haar factors of [stability.md](stability.md). More explicitly, expand all weak factors as $1+w_X$, group intersecting labels and integrated bad collars into connected components with union $P$, and denote their integrated sum by $z(P)$. Then $\Xi$ is the sum over unordered disjoint collections of such $P$ of the products of $z(P)$, including the empty collection. Every scalar and orbit-independent retained subtraction uses its value at $U_*(V)$ for the same varying $V$. The full mixed and contact source exponent, including its value at the center, lies in this sum. The derivative of the whitening map at identity is $(I+A_N)^p$ in the product link frame. Multiplication by $U_*$ preserves Haar measure. Thus the scalar per coarse site and the entire coarse density relative to product coarse Haar and $d_C\chi$ are

$$
\begin{aligned}
 c_{\rm site}&=\log\!\left[
 K_0^4\,3^{-6}
 \left(\frac{g^3}{16\pi^2}\right)^{244}(2\pi)^{366}p_r\right],\\
 \rho_{\rm out}(V,\chi,\eta)
 &=e^{V_c c_{\rm site}-\mathcal S(U_*)/g^2}
 \mathcal W_f(U_*)\,\det(I+A_N)^p\,
 \exp[-\chi^TC D_{\rm out}(U_*)\chi/2]\,\Xi .
 \tag{1}
\end{aligned}
$$

Indeed each normalized Gaussian cell extracts $(2\pi)^{366}$, and undoing the conditioning extracts $p_r$ on both good and bad cells by the definition of the block measures. The scalar logarithm of the central group Jacobian is $p\operatorname{Tr}\log(I+A_N)$. The Haar factors of the independent input links remain inside $\Xi$. On the declared rectangle (1) equals the restriction of the physical blocked density. The source-free partition integrates the original blocked density at $\eta=0$ over *all* coarse links and retained spinors. Outside the rectangle that density is defined by its original unexpanded integral. [Absolute gauge action and scalar normalization](../../stage40_followup_20261124/integration/curved_relative_stability.md) · [Exact bad-component measures](../../stage40_followup_20261124/quartic/one_copy_bad_block_bound.md)

## Intrinsic connected logarithm after gauge integration

Use the geometry $R,v,D,n,\Delta$, exponents $b$, coarse Pauli radius $\rho$ and original-source radii $\zeta\rho_l$ of [budget.md](budget.md). The integer $R$ includes the entire center-dependence ball of each translated plaquette and kernel. On the good ray a fixed fine radius suffices. All 81 paths agree at the unperturbed staircase, and on the fixed small tube their mean obeys $|\sqrt{\det M}-1|<1/4$. The exact normalized $SU(2)$ kernel bound gives uniform holomorphic bounds for $g^2[\log Z(4\sqrt{\det M}/g^2)-\log Z(4/g^2)]$ there. At unrestricted rough inputs use the probability-kernel ratio about the actual real $M$. Reduce $\rho(g)>0$ so that $(4/g^2)[(1+d(\rho))^{19}-1]<\log2$, with $d(\rho)$ the complete change of a fine group factor in [stability.md](stability.md). This gives a holomorphic logarithm throughout the coarse tube at the specified $g$. The resulting $\rho$ has no role in the fine good-ray cubic bound. The compact global substitution puts every hard integration boundary on $W$ alone.

For the six families enumerated in the joint budget, $e^{3b|X|}$ times the rooted log-potential cost is at most $b/128$ per family. Exponentiation costs at most a factor two. Integrated bad collars contribute at most $b/16$. The elementary, connected-polymer and connected-logarithm sums therefore obey

$$
 6(2b/128)+b/16=5b/32,\qquad
 \sup_x\sum_{\substack{P\ni x\\\text{polymers}}}
       e^{2b|P|}\|z(P)\|\le 5b/32,\qquad
 \sup_x\sum_{\substack{Y\ni x\\\text{connected supports}}}
       e^{b|Y|}\|(\log\Xi)_Y\|\le 5b/32 .
 \tag{2}
$$

Here $\|\cdot\|$ is the full absolute coefficient norm at $(2,\rho,\zeta\rho_l)$, including the scalar coefficient. The convergent expression for $(\log\Xi)_Y$ is the sum over ordered tuples $P_1,\ldots,P_j$ of union $Y$, of $\prod_i z(P_i)/j!$ multiplied by the sum of $(-1)^{|E|}$ over all connected spanning subgraphs of their intersection graph, with $E$ the edge set. A singleton has graph coefficient one. Each $z(P)$ is an integral on a fixed real domain of functions of the actual coarse links of $P$. On overlapping charts the group words, iterated center and holomorphic inverse are the same functions. Each logarithm is the continued branch of its real value: the normalized Haar denominator is positive on the real fiber, $L$ has the accretive principal logarithm, and the compact-map trace series is absolutely convergent. Uniqueness of continuation and the uniform majorants in (2) give common analytic germs on overlaps.

Residual root rotations conjugate all path matrices and act by orthogonal adjoint rotations on the relative Pauli coordinates. The finite center, Hessian powers and map intertwine this action. Each scalar trace, complete spinor-color matrix contraction with its external fields, and Jacobian cycle is covariant on its geometric support. The cell balls, Haar measure and standard Gaussian are invariant under these rotations. Grouping complete contractions by support preserves this covariance after integration. Coarse translations permute these support occurrences and carry the actual temporal seam sign with the fermion transport. Original forest-permutation identities keep their insertions. This establishes the symmetry assumptions of the [extraction theorem](../../stage40_locality_20261124/extraction/covariant_complete_extraction.md) on the declared rectangle.

On the real compact domain $0\le2\|1-U_p\|^2\le8$ and $0\le V_g\le4(1-q)\le8$. After fixing $g$, each of the $486+4$ local terms at the translated center has a bounded holomorphic extension on its actual ball and a common positive coarse radius independent of volume. Decrease $\rho$ further to make its nonconstant absolute coefficient norm at most one. For example, at outer radius $s$ with supremum $B$ and at most $d$ coordinates, the nonconstant sum at $\rho<s$ is at most $B[(1-\rho/s)^{-d}-1]$. The term at each site is supported on at most $v$ cells and has at most $v$ translations through a chosen root for each original word type. Thus the absolute classical logarithm costs at most $4410v e^{bv}/g^2$. The lifted Pfaffian and full central retained quadratic cost at most $162v(J+J_\chi)$ by the support substitution in the joint budget. This includes the bare $3\mathbf1$ in $D_{\rm out}$, through the $3e^a$ term in (3) of the exact source bound. Summing every length in the central Jacobian costs at most $732pv(2\theta)/(1-2\theta)$ with $\theta<1/8$ from [map.md](map.md).

Write $V_Y$ for the activities of $\log\rho_{\rm out}$ in (1), with the scalar $c_{\rm site}$ assigned to each singleton, each classical term to its ball, the Pfaffian, quadratic and central Jacobian to their original substituted supports, and the connected integral to the supports in (2). The resulting full estimate is

$$
\begin{aligned}
 \sup_x\sum_{\substack{Y\ni x\\\text{connected supports}}}
 e^{b|Y|}\|V_Y\|_{2,\rho,\zeta\rho_l}
 &\le \epsilon(g),\\
 \epsilon(g)&=e^b|c_{\rm site}|+
 4410v e^{bv}/g^2+162v(J+J_\chi)
 +732pv\,\frac{2\theta}{1-2\theta}+\frac{5b}{32}.
 \tag{3}
\end{aligned}
$$

For the probability normalization of the thermal source functional let $Z_m$ be the unrestricted source-free physical partition of the original cutoff theory. At $\beta=4/g^2$ there are $81V_c$ fine sites. The untwisted thermal transfer lower bound (8) and the empty-minor upper bound (9) in the [mass-endpoint proof](../../stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md), using unit product Haar and Wilson weight at most one, give

$$
 e^{-12\beta\,81V_c}(1-1/2592)^{6\cdot81V_c}
 \le Z_m\le 9^{6\cdot81V_c},\qquad
 \frac{|\log Z_m|}{V_c}\le
 81\max\{12\beta-6\log(1-1/2592),\,6\log 9\}.
$$

Thus the logarithm of $\rho_{\rm out}/Z_m$ has the additional exact singleton scalar $-(\log Z_m)/V_c$ at each site. Its rooted cost is $e^b|\log Z_m|/V_c$. Equations (1)–(3) and the coefficients below use the unnormalized coarse density. For the normalized density the same estimates hold after adding this cost to $\epsilon$. This volume-independent scalar bound uses the ordinary antiperiodic thermal trace.

## Local coefficients and exact remainder

The sign convention throughout is the logarithm in (1). Set aside each support containing a noncontractible cycle. For every remaining $Y$, lift it to the covering lattice. For a scalar coefficient at anchor $x\in Y$, insert the test link at $z$ given by $\exp[-i(z-x)^\nu F_{\mu\nu}/2]$ in direction $\mu$, with antisymmetric Hermitian test matrices $F_{\mu\nu}=F_{\mu\nu}^{\,j}\sigma_j/2$. Here $j$ labels the Pauli basis and $\operatorname{tr}(\sigma_j\sigma_k/4)=\delta_{jk}/2$. In the following bracket $[\,\cdot\,]$ means the coefficient of the indicated monomial in the actual scalar activity at this test connection and $\chi=\eta=0$. For $p,q$ unordered labels among $01,02,03,12,13,23$, with repetition allowed, the anchored vacuum and 21 curvature coefficients are

$$
\begin{aligned}
 v_0(x)&=\sum_{\substack{Y\ni x\\\text{nonwinding supports}}}
                  \frac{[1]V_Y}{|Y|},\\
 v_{pq}(x)&=\frac23
 \sum_{\substack{Y\ni x\\\text{nonwinding supports}}}\frac1{|Y|}
 \sum_{\substack{1\le j\le3\\\text{Pauli basis}}}
        [F_p^{\,j}F_q^{\,j}]V_Y .
\end{aligned}
$$

Each is the coefficient of $1$ or $\operatorname{tr}(F_p(x)F_q(x))$, respectively, where the actual lattice representative is $F_{\mu\nu}(x)=(V_{\mu\nu}(x)-V_{\mu\nu}(x)^{-1})/(2i)$ with $V_{\mu\nu}(x)$ the oriented plaquette. Indeed the quadratic coordinate coefficient in each of the three equal-color directions of $\operatorname{tr}(F_pF_q)$ is $1/2$, including $p=q$. This tests the full integrated scalar local activity, including its Pfaffian and Jacobian terms.

At flat links write the full source-free quadratic sector of the nonwinding activities as the kernel of $\chi^TC M\chi/2$. For each ordered endpoint pair use all shortest paths **in its support**, weighted by their reciprocal multiplicity, with displacement $r=y-x+nL$ in coarse units. Here $L$ lists the periods and $n$ the winding integers of its lift in the fixed periodic frames. For that path assign its share of the ordered kernel multiplied by $(-1)^{n_0}e^{ip\cdot r}$, where $p$ is momentum; their sum per first site is $M(p)$. The sign restores the exact thermal symbol at allowed momenta. An ordered Clifford product $\Gamma$ has distinct directions in increasing order. The six mass coefficients and forty first derivative coefficients are the ordinary complete spinor-adjoint-color traces

$$
 v_\Gamma=\frac{1}{12}\operatorname{Tr}[(\Gamma^\dagger\otimes I_3)M(0)]
 \quad (|\Gamma|=0,3,4),\qquad
 v_{\Gamma,\mu}=\frac{1}{12i}
 \operatorname{Tr}[(\Gamma^\dagger\otimes I_3)\partial_{p_\mu}M(0)]
 \quad (|\Gamma|=1,2;\ 0\le\mu\le3).
$$

Here $|\Gamma|$ counts matrices in the product. These coefficients multiply $\chi^TC\Gamma\chi/2$ and $\chi^TC\Gamma\nabla_\mu\chi/2$. The centered difference is one half of the forward adjoint link transport minus the backward adjoint inverse-link transport, with the original temporal sign on every crossed seam. Its flat symbol is $i\sin p_\mu$. The full kernel entering the traces includes $-D_{\rm out}(U_*)$ from (1) and every source-free quadratic contribution of $\log\Xi$. The support and path prescriptions above and (1)–(2) are convergent expressions for the coefficients at the specified input parameters. The counts are $1+(1+4+1)+4(4+6)+6\cdot7/2=68$.

Let $V_{\rm local}$ be the sum over coarse sites of these 68 representatives. Absolute summation in (3), the curvature test at radius $2\rho/|Y|$, and the first displacement moment give per anchor

$$
 |v_0|\le\epsilon,\qquad
 \sum_{\substack{\Gamma\\\text{mass channels}}}|v_\Gamma|\le3\epsilon,\qquad
 \sum_{\substack{\Gamma,\mu\\\text{derivative channels}}}|v_{\Gamma,\mu}|
 \le20\epsilon/b,\qquad
 \sum_{\substack{p\le q\\\text{curvature channels}}}|v_{pq}|
 \le\epsilon/(3b^2\rho^2).
$$

The vacuum and mass coefficients in physical units acquire factors $a_{\rm out}^{-4}$ and $a_{\rm out}^{-1}$ at $a_{\rm out}=3a_{\rm fine}$, respectively; derivative and curvature coefficients acquire factor one. The one-, three- and seven-site representatives in (14)–(18) of the [covariant extraction proof](../../stage40_locality_20261124/extraction/covariant_complete_extraction.md) give

$$
\begin{aligned}
 \log\rho_{\rm out}&=V_{\rm local}+(\log\rho_{\rm out}-V_{\rm local}),\\
 \|\log\rho_{\rm out}-V_{\rm local}\|_{b/2,2,\rho/2,\zeta\rho_l}
 &\le\left[1+865e^{b/2}+\frac{17280}{b}e^{3b/2+3\rho/2}
       +\frac{14}{3b^2\rho^2}e^{7b/2+6\rho}\right]\epsilon .
\end{aligned}
$$

All unmarked retained terms of degree at least four have norm at most $(h_\chi/2)^4\epsilon$ for $0<h_\chi\le2$. Every marked coefficient, including coincident-source contacts, remains in the exact remainder. The winding part at exponent $b/2$ costs at most $e^{-bL_{\min}/2}\epsilon$, where $L_{\min}$ is the shortest coarse period. These are bounds on the first bare physical block, uniform over volume and the stated coarse real domain for each $g$. Its norm parameters $b,\rho,\zeta$ can decrease with $g$. Repeated blocking, a uniform critical trajectory, and convergence to a continuum theory require further results.
