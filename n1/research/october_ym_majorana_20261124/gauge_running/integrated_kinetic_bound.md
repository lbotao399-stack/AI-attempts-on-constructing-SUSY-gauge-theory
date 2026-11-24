# The integrated gauge kinetic form and the next conditional Hessian

Use the actual first-block Wilson–Majorana density $\rho_{\rm out}$ relative to coarse Haar and the normalized Majorana measure, at zero original and retained sources, with thermal spin structure and $|m|\le1/2592$. Both successive normalized 81-path kernels have coupling $g$. The bounds below hold on a fixed sufficiently weak interval and are uniform over its masses and the number of cells.

## All momenta in the covering first-block form

At the identity field the degree-two term of the stationary tree action before fine minimization in [the integrated response, (5)–(6)](../stationary_response/one_loop_response.md) is
$$
 \tfrac12\big(\|dA_0\|_2^2+\|A_1-BA_0\|_2^2\big).
$$
Here $d$ is oriented plaquette coboundary, $A_0,A_1$ are fine and coarse Pauli link tangents, and $B$ is the actual 81-path mean. The quadratic terms of $4(a_e-q_e)$ cancel the path variance by [the two quaternion expansions](normalized_history_hessian.md). Differentiate the inner stationary equation in forest coordinates. Its fine Hessian is invertible, and substitution of the differentiated solution gives the Schur complement $H_1$ of this quadratic action. Gauge-frame changes induce the same form on complete coarse fields. With $d^T$ adjoint in the lattice counting and Pauli metrics and $\alpha=(2/\pi)^{12}$, the [physical free covariance calculation, (2)–(4)](../../stage35_followup_20261124/gauge/averaged_free_locality.md) gives
$$
 19^{-1}d^Td\le H_1\le\alpha^{-1}d^Td .
 \tag{1}
$$

The remaining three one-loop terms of the integrated response are $(3/2)\sum_e\log a_e$, $-(1/2)\operatorname{Tr}\log H_{\rm cl}$ and $(1/2)\operatorname{Tr}\operatorname{Log}L_{\rm cl}$. Here $a_e$ is the quaternion norm of the mean, $H_{\rm cl}$ the inner tree Hessian and $L_{\rm cl}$ the lifted fine Wilson matrix at the tree center. Their complete absolute rooted derivative norms through order two have a fixed positive support exponent, uniformly in $g,m$. For the first term this follows by substituting the fixed-radius linked center into the analytic local logarithm. For the second, at the staircase group $(I-H_0/32)^M$ into a fixed power with rooted bound $CM^8q^M<1/2$ for a fixed $q<1$. In the log series one can first use the identity $\log(I-X)=-\int_0^1X(I-sX)^{-1}ds$ with $X=I-H_0/32$, and expand the inverse in these grouped powers uniformly in $0\le s\le1$. The shifted Hessian logarithm differs by the integral of $\operatorname{Tr}H_s^{-1}\partial_s H_s$ on the segment to the center. Products retain their joined support, and inserting a trace restricts the endpoints to coincide. The lifted Wilson log has the original uniform compact-field log expansion at the staircase and the same inverse homotopy at the shifted field. These are the fixed-radius matrix and shift estimates in the integrated response. Independent gauge averaging of the local scalar activities preserves the sum and the order-two norm, up to fixed Pauli rotation factors.

Write $T=1+\log(1/g)$. The actual integrated error has order-two rooted derivative norm at most $CgT^d$ at spatial exponent $b$ with $b^{-1}\le CT^8$ by [the marked compact estimate, (4)](../stationary_response/one_loop_response.md). Apply the [cover and tree filling](../october/integrated_gauge_response.md) separately to the one-loop and error terms. For a support of $n$ cells the two tree loops cost at most $(2n+1)^4$ plaquette-pair multiplicity, each at separation $|z|_1\le6n+6$. Thus for each nonnegative integer $s$, the negative log Hessian has the representation
$$
 -D^2\log\rho_{\rm out}=g^{-2}H_1+d^T(P_{\rm loop}+P_{\rm err})d,
 \qquad
 \sum_{\substack{z\in\mathbb Z^4\\\mathrm{plaquette\ offsets}}}
 (1+|z|_1)^s\big(\|P_{\rm loop}(z)\|+g^{-1}T^{-d_s}\|P_{\rm err}(z)\|\big)
 \le C_s .
 \tag{2}
$$
The absolute support loss for the error is bounded by $C_s b^{-s-4}$; $d_s$ is fixed at each $s$. The six plane labels and three colors have fixed multiplicity. Young's convolution inequality, (1), and (2) at $s=0$ yield, for all sufficiently small $g$,
$$
 \frac1{38g^2}\,d^Td
 \ \le\ -D^2\log\rho_{\rm out}\ \le\ \frac2{\alpha g^2}\,d^Td .
 \tag{3}
$$
This is the Hessian after the fine gauge and fermion integral, including its connected two-edge covariance. The inequality holds on the cover at every momentum. The finite-torus scalar can additionally respond to winding holonomies.

For the local cover curvature row, evaluate the stationary tree action on the affine Cartan test used in [the Haar-row extraction](normalized_history_hessian.md). In the stationary lift $BA_0=A_1$ and $dA_0=(dA_1)/9$. There are 81 fine plaquettes of each orientation per coarse site. All first variations of the individual tree-action terms at identity vanish. Their second-order density is exactly $81|dA_1/9|^2/2$ per plane and fixed color, so its log coefficient of $\operatorname{tr} F_p^2$ is $-g^{-2}$ with no mixed term. Here $F_p$ is the coarse Cartan curvature on plane $p$. In the anchored extraction convention let $v^{(1)}_{pq}(m)$ be the same coefficient of the three displayed one-loop terms for $p\le q$ (including the isolated Haar piece $-\delta_{pq}/18$). Since the error filling in (2) controls its zero-frequency entries, the actual scalar coefficients obey
$$
 |v_{pq}+g^{-2}\delta_{pq}-v^{(1)}_{pq}(m)|\le C gT^{d_0}.
 \tag{4}
$$
Here $\delta_{pq}$ is one for coincident plane labels and zero otherwise. Evaluating the tree density fixes the local affine extraction even for a term whose total variation on compactly supported link fields would be a lattice divergence.

## The actual next fluctuation gap on a curved finite torus

Fix a final field $V$ of sufficiently small plaquette curvature, with arbitrary holonomies. In the nested forest chart put $U_1=E(V)\exp(iw_1\cdot\sigma/2)$ and $U_0=E(U_1)\exp(iw_0\cdot\sigma/2)$ on the respective nonforest links. Here $E$ is the actual staircase and $w_0,w_1$ run over all fine and intermediate nonforest Pauli coordinates. Define the joint classical gauge action to consist of the fine Wilson action and both tree transition actions $4\sum_e(a_e-q_e)$, evaluated on these nested coordinates. By [(2)–(4) and the corner and shift bounds](../actual_later/two_physical_blocks.md) the actual normalized two-history Hessian at $(0,0)$ is bounded below by a fixed positive constant in these coordinates. The analytic local expansion (5) of the integrated response bounds the difference of its Hessian from the joint classical Hessian by $Cg^2$. This applies to both kernels at the nested staircase, where every set of 81 paths agrees. Fixed finite ranges and the uniform bound on third derivatives on the inner tube give, on shrinking the fixed curvature and both coordinate balls once,
$$
 c I\le D^2_{(w_0,w_1)}\mathcal S_{\rm cl,joint}\le C I .
 \tag{5}
$$
Every constant is independent of the torus periods. In particular this estimate includes configurations with nontrivial holonomies and the exact finite-volume mixed blocks.

For each $w_1$ in a smaller fixed ball the curvature of $U_1$ is bounded by the final curvature plus $C\|w_1\|_\infty$: its staircase plaquettes are identity or final plaquettes. The [first inner center](../compact_whitening/center.md) then gives a unique $w_0^*(w_1)$ in the ball of (5) with vanishing inner gradient, of norm at most $C(\delta+\|w_1\|_\infty)$ for final plaquette bound $\delta$. Define
$$
 S_{\rm tree}(w_1;V)=\mathcal S_{\rm cl,joint}(w_0^*(w_1),w_1;V),
 \qquad
 S_{\rm eff}(w_1;V)=-g^2\log\rho_{\rm out}(U_1,0,0)
                 +\sum_{\substack{e\\\mathrm{terminal\ edges}}}V_{g,2,e}(V\mid U_1).
$$
The last sum retains the exact normalized second gauge transition. Let $H_{ij}$ be the $(w_i,w_j)$ derivative block of the joint tree action at the inner stationary point. Differentiating its stationary equation gives
$$
 D^2 S_{\rm tree}=H_{11}-H_{10}H_{00}^{-1}H_{01},\qquad
 cI\le D^2 S_{\rm tree}\le CI .
 \tag{6}
$$
Indeed its quadratic form on $u$ is the minimum of the joint Hessian form over $(v,u)$, with minimizer $v=-H_{00}^{-1}H_{01}u$. The lower bound uses $\|(v,u)\|_2^2\ge\|u\|_2^2$ and the upper bound evaluates at $v=0$.

For a matrix $M$ write $\|M\|_{\gamma,1}$ for the maximum of its absolute row and column sums with spatial weight $e^{\gamma\operatorname{dist}(e,e')}$ in terminal cells, using periodic distance and the Pauli metric. A term's support contains both varied edges, so the derivative root bound controls this matrix norm at $\gamma=b/C$ for a fixed geometric $C$. Restricting level-one links to the forest slice and passing from multiplicative local derivatives to the displayed chart preserves the estimates: the first and second derivatives of the local exponential change are uniformly bounded, and its second-derivative contribution uses only the first derivative on the same link. From [the integrated estimate (4), (6)](../stationary_response/one_loop_response.md) the Hessian correction from the first density is bounded by $C g^2+C g^3 T^d$ in this norm. The true second kernel differs from its own classical kernel by $Cg^2$ in fixed finite-range derivative norm, by (5) in that source. The same argument in first order controls the force in supremum norm. Consequently,
$$
 \|\nabla S_{\rm eff}-\nabla S_{\rm tree}\|_\infty+
 \|D^2 S_{\rm eff}-D^2S_{\rm tree}\|_{b/C,1}\le C'g^2,
 \qquad
 (c/2)I\le D^2 S_{\rm eff}\le (C+1)I .
 \tag{7}
$$
This concerns the scalar body with retained Majorana coordinates set to zero. The gauge covariance, scalar determinant response and all winding contributions of the first integration remain in $S_{\rm eff}$.

The tree Hessian in (6) and its inverse have fixed positive exponential row and column bounds. In fact (5) has finite range and a strict spectral gap on the real tube. Conjugation by $e^{\gamma\operatorname{dist}(\cdot,e)}$ changes the norm of this joint Hessian by at most $C\gamma$ at small fixed $\gamma$; choosing $C\gamma<c/2$ gives exponential matrix-entry decay for its inverse. Summation over periodic four-dimensional shells gives uniform row and column bounds at half that exponent. The $11$ block of the joint inverse is exactly $(D^2 S_{\rm tree})^{-1}$. Apply the same argument to $H_{00}$ to obtain fixed exponential row and column bounds for (6) itself. Reduce $b/C$ if necessary. The resolvent identity and a Neumann series in the submultiplicative weighted row/column norm give
$$
 \|(D^2S_{\rm eff})^{-1}-(D^2S_{\rm tree})^{-1}\|_{b/C,1}\le Cg^2 .
 \tag{8}
$$

There is also a stationary point of this actual next scalar action. Applying the finite-range linked center contraction to (5) at zero with its $O(\delta)$ force gives a joint real tree stationary pair of supremum norm at most $C\delta$; its intermediate coordinate $w_{1,*}$ is stationary for $S_{\rm tree}$. The Hessian $D^2 S_{\rm tree}$ changes by at most $C\|w_1-w_{1,*}\|_\infty$ in unweighted row norm. This follows from bounded local third derivatives, (6), the inverse identity and the uniformly row-bounded inner derivative $-H_{00}^{-1}H_{01}$. Precondition the effective force by the inverse tree Hessian at $w_{1,*}$. On a small fixed ball around $w_{1,*}$ the map
$$
 w\longmapsto w-[D^2 S_{\rm tree}(w_{1,*})]^{-1}\nabla S_{\rm eff}(w)
$$
has derivative of supremum norm at most $1/2$, by (7) and the tree variation bound. Its first displacement is at most $C g^2$. On the ball of twice this displacement bound it is a self-map for all sufficiently small $g$. Hence its unique fixed point solves the actual real scalar force equation and differs from $w_{1,*}$ by at most $2Cg^2$ in supremum norm. The second gauge fluctuation has the volume-independent gap (7) there. Longer histories and the retained-spinor contribution to a subsequent Grassmann integration require further estimates.
