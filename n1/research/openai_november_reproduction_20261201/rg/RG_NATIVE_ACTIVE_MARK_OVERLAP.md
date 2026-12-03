# Original same-history multiblock comparison with matter sources inside the active corridor

Use the [native AP multiblock comparison and raw exception](RG_NATIVE_MULTIBLOCK_LOCAL_MASS_AND_KINETIC_RESPONSE.md), [Poisson covariance on a straight line](RG_NATIVE_STAPLE_MARKED_COVARIANCE.md), and [uniform one-link radial moments](RG_NATIVE_JOINT_HEAT_ACTION_AND_SCALAR_SOURCE.md). The new point is to replace separation of the fermion mark from every active pivot by a conditional variance bound on the change of density.

## Domain and source

Use the same heavy-independent near-pole domain: original Wilson–Majorana AP model with \(\beta=4\log N,\ m=-.48/\beta\), a nonwrapping straight segment, \(J=O(\beta\log\beta)\) plaquette-disjoint pivots of spacing \(K\to\infty,\ K=o(\beta)\), and one exterior-fixed good compact fiber. The whole-fiber hypotheses are \(3\le a_i\le6,\ s_i=\beta a_i\) and \(B=\theta W+c/\beta\preceq\Re D\), together with the uniform weighted site Green estimates of the input notes (the off-block bound \(C e^{-c d/\beta}\)). The original good exterior construction supplies these. Keep the original zero-source all-center compensator, original heat clocks, original action marks, and raw bad margin. An actual onsite source \(D_{\mathbf u}=D+\sum_{x\in S}u_x P_x,\ 0\le u_x\le U\), now may be on the active line or on the endpoints of active pivots. The supports are deterministic, \(|S|=o(\beta/\log\beta)\) for the global bad-set estimate; take distinct site projections. Such a bounded nonnegative diagonal source only improves the accretivity and commutes with exponential site weights. The original uniform inverse-energy lower and upper estimates \(0<c_U\le M_x=\partial_{u_x}\log p_{\mathbf u}\le C_U\) hold regardless of overlap with pivots.

On the conditional good fiber take the positive interpolation
\[
 \nu_t(dU)\propto e^{-\beta E(U)} p_0(U)^{1-t}p_{\mathbf u}(U)^t\,dU,\quad 0\le t\le1.
\]
Write \(g=\log(p_{\mathbf u}/p_0)\). In angular tangent metric
\[
 \delta_i g\le C_U m_i,\qquad
 \delta_i M_x\le C_U e^{-2c\,d(x,e_i)/\beta},\qquad
 m_i=\sum_{x\in S} e^{-2c\,d(x,e_i)/\beta}.
\]
This follows by differentiating the original AP inverse, then integrating the source derivative from 0 to \(\mathbf u\); the two Green legs from \(P_x\) end on the support of the actual pivot hop. It remains valid at distance zero by the same bounded site Green estimate. For either \(p=p_0\) or \(p_{\mathbf u}\), one angular derivative of \(\log p\) is \(O_U(1)\) and a mixed angular derivative for \(i\ne j\) is \(O_U(e^{-2c d(e_i,e_j)/\beta})\): the two pivot derivative matrices have uniformly bounded rank/norm and disjoint differentiation, so only the finite contraction of two AP legs couples the two links. Same-link Hessians are \(O_U(1)\), retaining the same-link second derivative of \(D\). These log bounds are convex-combination stable under \(t\) and remain independent of \(|S|\).

## Verified conditional variance

On link \(i\), with other pivots fixed, the density relative to its pure Wilson centered staple law changes by at most two absolute constants, since the first angular derivative of the fermionic log weight is \(O_U(1)\) and the angular diameter is fixed. Thus \(E_{\nu_t}[\theta_i^2\mid U_{\ne i}]\le C/\beta\), and conditional variance of any coordinate-Lipschitz \(f\) is at most \(C\beta^{-1}(\delta_i f)^2\), by subtracting its value at the fixed center. To get the Wasserstein influence \(C_{ij}\), differentiate the conditional mean of a Lipschitz function of pivot \(i\) under a change of \(U_j\). The Wilson part has no mixed faces. The fermionic covariance can be centered at the fixed center of \(i\) in both variables and bounded using \(\theta_i^2\) and the mixed log Hessian. Consequently \(C_{ij}\le C\beta^{-1}e^{-2c d(e_i,e_j)/\beta}\), \(C_{ii}=0\), uniformly in \(t\). The one-link conditional maps, and the resulting seminorm bounds, are those in RG_NATIVE_STAPLE_MARKED_COVARIANCE.md, with the interpolated fermionic Hessian instead of the endpoint one. The same reasoning applies with exterior or prefix fixed. By straight spacing, row and column sums are \(O(K^{-1}+\beta^{-1})<1/2\) for large cutoff, including \(J=O(\beta\log\beta)\).

For an explicit derivation of the dimension-free variance estimate, let \(P_i\) denote the conditional update, \(n\) the number of pivots, \(Q=n^{-1}\sum_iP_i\), and \(\delta f\) the coordinate seminorm vector. Then
\[
 \delta(Q f)\le [(1-1/n)I+C^{\mathsf T}/n]\delta f .
\]
Strict row/column contraction and compact diameter imply uniform convergence of the Poisson series \(h=n^{-1}\sum_{k\ge0}Q^k(f-\nu_tf)\); each \(Q^k(f-\nu_tf)\) has zero \(\nu_t\)-mean. Then \(\sum_i(I-P_i)h=f-\nu_tf\), and \(\delta h\le (I-C^{\mathsf T})^{-1}\delta f\). Conditional centering gives
\[
 \operatorname{Var}_{\nu_t} f
 =\sum_i\nu_t[(f-P_i f)(h-P_i h)]
 \le (C'/\beta)\delta f\cdot\delta h
 \le (C''/\beta)\|\delta f\|_2^2 .
\]
The last step uses \(\ell^2\) norm of \(C\) bounded by the geometric mean of row and column sums. The same proof is valid for every \(t\), for \(g\) and \(M_x\) above; no independent-link law is used.

## Transfer of marks and responses

By the exact quotient derivative \(\partial_t\nu_t(F)=\operatorname{Cov}_{\nu_t}(F,g)\) and Cauchy,
\[
 |\nu_1(F)-\nu_0(F)|\le C_U\|F\|_\infty\beta^{-1/2}\|m\|_2 .
\]
Thus add this error to the existing zero-source same-history comparison with its *same* exterior anchor \(A_F(E)\). At \(t=1\), the physical first mass derivative of expectation is \(\operatorname{Cov}_{\nu_1}(F,M_x)\); its bound is \(C_U\|F\|_\infty/\sqrt K\). The actual normalized marked expectation \(\nu_1(M_x F)/\nu_1(M_x)\) differs from \(\nu_1(F)\) by the same order, using the known uniform positive lower bound on \(M_x\). More generally the unnormalized conditional errors for the source family and its derivative are bounded by the corresponding local normalizers times these error bounds, so integrate them with the original \(p_0\) exterior weight and add the raw bad-set margins. The global quotient derivative is then controlled by the same relative estimates and the bounded physical log slope. This does **not** replace the source-tilted exterior by its untilted law.

One site contributes squared profile norm at most \(C(1+\beta/K)\); thus \(\beta^{-1/2}\|m\|_2\le C|S|/\sqrt K\). If the sites' projected longitudinal coordinates are separated by at least \(C_0\beta\), the bound improves to \(C\sqrt{|S|/K}\). Indeed the product of two longitudinal exponential profiles summed over pivots is at most \(C(1+\beta/K)e^{-c'|x_\parallel-y_\parallel|/\beta}\), by lowering the exponential rate and using the triangle inequality. Periodic distance can be represented by nearest images; the straight segment is \(o(N)\), and the admissible source separation can be taken in cyclic longitudinal distance. Summing the pair bound proves the improved estimate. In particular one true scalar mark per \(O(\log\beta)\) active blocks costs only \(O(\sqrt{\log\beta/K})\) when \(K\gg\log\beta\), without requiring remote sources. The physical source strength may vary from block to block within \([0,U]\).

A signed first-order hopping readout \(L_e=(1/2)\Re\operatorname{Tr}(K_eD_{\mathbf u}^{-1})\) is treated by the same endpoint covariance as \(M_x\) with \(\|L_e\|_\infty\le C_U\). Its coordinate derivative has the same two-leg localized envelope, plus \(\Re\operatorname{Tr}[(\partial_iK_e)D_{\mathbf u}^{-1}]/2\) when \(e=e_i\), an \(O(1)\) term at distance zero. This gives error \(O(K^{-1/2})\) for the connected hopping mark in the actual positive source partition normalization, not in its signed mean. For a nonnegative Wilson half-Laplacian source \(P_e\) on an active bond, use the same argument with its explicit local matrix derivative included at the bond. The AP seam, if present, belongs in the bond difference. Its accretive finite-range perturbation preserves the weighted Green estimate after reducing the weight constant, as in the input. The stated onsite theorem already does not need this optional bond-source extension.

## Selected coupling response on the same blocks

Optionally introduce the original exterior-normalized face tilt of 5e8d4108, \(e^{-\sum_b\lambda_b V_b}\) with \(\lambda_b\ge0,\|\lambda\|_2\le C\). For each block, \(y_i=s_i(1-\cos\theta_i)\), \(V_b=\sum_{i\in b}(y_i-3/2)/\sqrt{J_b}\), and \(J_b\asymp\beta\). This single-link tilt merely changes the staple stiffness to \(s_i(1+\lambda_{b(i)}/\sqrt{J_{b(i)}})\), so it preserves the conditional variance argument and adds no mixed influence. Uniform second moments of \(V_b\) throughout \(\nu_{t,\lambda}\) follow by applying the centered radial exponential-moment argument of the input at the rescaled \(s_i\): the log Pf interpolation has uniformly bounded first and second derivatives, so the angular odd first-order term averages out and the rescaled mean differs from \(3/2\) by \(O(\beta^{-1})\). The deterministic recentering for the original \(V_b\) is \(O(|\lambda_b|+\sqrt{J_b}/\beta)\). Accordingly the source interpolation bound applies to \(F V_b\), using Cauchy with this uniform second moment in place of \(\|F V_b\|_\infty\). The exact conditional coupling derivative at fixed \(F\) is \(-\operatorname{Cov}(F,V_b)\), so compare \(F,F V_b,V_b\) with the old reference tilt; the scalar normalizer and differentiated exterior normalization remain as in the input. Likewise the centered insertion covariance with signed hopping or onsite mass can be taken against \(F V_b\) using its second moment. This last observation controls the local mixed response where desired; it does not identify a uniform shift of the full Wilson coupling.

Scope: the result gives a true multi-block coupled history with original onsite mass derivatives within the actual active link corridor and a signed first-order local mark there. It does not identify a tuned uniform bare mass trajectory, native long-distance wave normalization, or X2/B08.3.3.
