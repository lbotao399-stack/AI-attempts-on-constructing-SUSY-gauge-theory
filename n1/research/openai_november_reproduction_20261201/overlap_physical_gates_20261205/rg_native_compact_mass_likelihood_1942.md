# Native compact mass transport and its zero-mass boundary

Use the actual AP adjoint overlap on the canonical admitted collar. Write
\(A_U=\Gamma_5 D_U=(\Gamma_5+\operatorname{sign}W_U)/2\), with the usual overlap normalization, and \(D_m=mI+(1-m)D_U\). The GW relation gives \(|D_m|^2=(1-m^2)(A_U^2+\lambda I)\), \(\lambda=m^2/(1-m^2)\). The positive Majorana weight is proportional to \(\det_{\mathbb H}(A_U^2+\lambda)^{1/2}\), up to a configuration-independent factor. Thus with \(y=\log\lambda\) the score relevant to normalized conditionals is \(L_y(U)=\tfrac12\operatorname{Tr}_{\mathbb H}f_\lambda(A_U)\), \(f_\lambda(x)=\lambda/(x^2+\lambda)\). The estimate below uses the actual conditional Wilson gauge weight and requires no interpolation through gauge configurations.

## 1. Conditional likelihood on compact link patches

Fix all but \(k\) links. For any two admitted completions denote their Wilson kernels by \(W,W'\). The finite-range Wilson difference has rank and trace norm at most \(Ck\). For uniform \(M\) above the operator norms, put \(T=I-W^2/M^2\), \(T'=I-(W')^2/M^2\). The admitted Wilson gap gives \(0\le T,T'\le qI\) for fixed \(q<1\). Truncating the binomial expansion \(\operatorname{sign}W=(W/M)\sum_{n\ge0}\binom{2n}{n}4^{-n}T^n\) at \(L\) gives
\[
 A_{U'}-A_U=R_L+E_L,\qquad
 \operatorname{rank}R_L\le Ck(L+1),\qquad
 \|E_L\|_1\le Ck(L+1)q^L .
\]
For rank, telescope the difference of powers of \(W\); the ranges lie in the span of \((W')^j\operatorname{ran}(W'-W)\), \(0\le j\le 2L\). For the trace estimate, \(\|T'-T\|_1\le Ck\) and \(\|(T')^n-T^n\|_1\le Cknq^{n-1}\); telescope the leading factor as well. These are differences of the two tails, not volume times a single-field operator-norm error.

For any scalar \(f\) of bounded variation and Lipschitz, interlacing through \(A_U+R_L\), then the ordered eigenvalue trace-norm inequality, give
\[
 |\operatorname{Tr}_{\mathbb H} f(A_{U'})-\operatorname{Tr}_{\mathbb H} f(A_U)|
 \le Ck(L+1)\big[\operatorname{Var}(f)+q^L\operatorname{Lip}(f)\big].
\]
(The complex trace version implies the quaternionic trace version by doubling.) For \(f_\lambda\) the two scalar bounds are \(2\) and \(C/\sqrt\lambda\). Choose \(L\ge0\) so \(q^L\le\min(1,\sqrt\lambda)\). On each original positive-mass conditional with positive normalizer, its centered score gives
\[
 \left|\log\frac{dq_{y'}(\cdot\mid e)}{dq_y(\cdot\mid e)}\right|
 \le Ck\int_{\min(y,y')}^{\max(y,y')}(1+|v|)\,dv .
\]
This yields a bounded step \(|y'-y|=O((k\log N)^{-1})\) for \(m\asymp N^{-1}\), independent of exterior and volume. For a fixed positive local matrix \(\chi\), the exact source \(X_y=\operatorname{Tr}[\chi\lambda(A_U^2+\lambda)^{-1}]\) satisfies \(0\le\partial_y X_y\le X_y\). The derivative of its conditional mean is \(\mathbb E[\partial_y X_y]+\operatorname{Cov}(X_y,L_y)\); the covariance is bounded by \((\operatorname{osc}L_y)\mathbb E[X_y]\). This controls transport of the same source, without replacing it by a source in a frozen operator.

## 2. Zero endpoint on a fixed-nullity, true-gap restriction

Fix a mass-independent measurable conditional subset whose overlap matrices all have the same quaternionic nullity \(r\) and all nonzero singular values at least \(g\in(0,1]\). Suppose its conditional gauge mass is positive. On that subset use the original weights with the common factor \(\lambda^{r/2}\) removed. For \(\lambda\le g^2\), the reduced score is \(\tfrac12\operatorname{Tr}_{\mathbb H}\widetilde f_{\lambda,g}(A_U)\): choose \(\widetilde f\) even, equal to \(f_\lambda\) on \(|x|\ge g\), zero for \(|x|\le g/2\), and linear in \(|x|\) between. It vanishes on the nullspace and has
\[
 \operatorname{Var}(\widetilde f)\le C\lambda/g^2,\qquad
 \operatorname{Lip}(\widetilde f)\le C\lambda/g^3 .
\]
With \(q^L\le g\) the trace comparison gives \(\operatorname{osc}L_y^{\mathrm{red}}\le Ck(1+|\log g|)\lambda/g^2\). Integrate in \(y=\log\lambda\) to the zero endpoint:
\[
 \left|\log\frac{dq_\lambda^{(r,g)}(\cdot\mid e)}
                     {dq_{0,\mathrm{red}}^{(r,g)}(\cdot\mid e)}\right|
 \le Ck(1+|\log g|)\lambda/g^2.
\]
Here \(q_{0,\mathrm{red}}^{(r,g)}\) uses the deleted-nullspace Pfaffian on this same fixed subset. At every finite cutoff the conditional normalization extends to \(\lambda=0\) by bounded convergence, with strictly positive reduced density; the centered estimate then gives the displayed volume-independent comparison. The zero endpoint is the restricted physical massless law when \(r=0\), not when \(r>0\). When \(g\asymp N^{-1}\), this estimate is small if \(k\log N\cdot m^2 N^2=o(1)\), not at an arbitrary fixed multiple of \(1/N\).

This proves a native local likelihood estimate and isolates the missing massless transfer: one still needs actual original-law bounds on the complement of the gap and nullity restriction, including possible singular concentration. No ambient relative pressure, original score gate, or assessment entry changes.
