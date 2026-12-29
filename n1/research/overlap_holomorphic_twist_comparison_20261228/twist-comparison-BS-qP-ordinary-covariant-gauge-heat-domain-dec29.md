# BS ordinary qP: exact summed-gauge proper-time UV vertex domains in type II

Follow the ordinary type-II gauge-cubic, independent scalar heat primitive and explicit P-endpoint notes, with their same selected exterior coefficient and common prefactor \(-g^2/(256\pi^2)\). Here compute the additional UV proper-time domain of ONE gauge Hessian derivative. The derivation uses the actual ordinary canonical quadratic gauge operator in a background-covariant Feynman gauge, not a fitted counterterm. It is not the full covariantly cutoff source: spin inverse and numerator, regulated current, source, ghosts, normalizers, proper forest and IR variation have not all been compared. Nor is it the original fixed physical high marked receiver.

## 1. Background gauge Hessian's extra term

The gauge quadratic kinetic normalization in raw \(a=2A\) units has action \(S=\tfrac1{16}\sum_{\mu,\nu}F_{\mu\nu,\mathrm{raw}}^2\). Supplement the quadratic fluctuation action by the background Lorenz term \(\tfrac18(D_B\cdot a)^2\) with background covariant derivative \(D_B=\partial+(g/2)\operatorname{ad}B\). Its linear background exponent vertex is exactly
\[
 -{g\over8}\,\epsilon_{IAC}(\partial_\mu a_\mu^I)\,B_\nu^A a_\nu^C.
\]
The other placements belong to the usual gauge cubic linear-background Hessian in the previous type-II note. In the local-current branch \(B\) is the earlier fixed ordinary Maxwell term. Retain the same odd current spin and use the graded source ordering, not a commuting substitution convention. For this gauge-fixing term the placement where the divergence differentiates the outer P-curvature line is identically zero by \(p_\mu p_\nu\) antisymmetry. The other placement differentiates the inner mixed \(W_\mu\), and the outer line index is the background index \(\nu\). The unchanged color and ordering factor is the same \(\epsilon(e_0,D,C)\epsilon(d,C,B)\) as the prior type-II term, including its common exponent \(-g/8\). The exact ordinary punctured f/r and fprime contributions of this extra vertex vanish allocation by allocation for the selected coefficient. Its outer-only heat differences vanish as well, including all separate Gaussian derivative powers. But its inner independent heat cutoff has a finite strip contribution.

Specifically if \(W_{pj}(\theta)\) denotes the prior angular coefficient in outer Gaussian power \(p\) and inner proper-time power \(j-1\), the additional background gauge-fixing coefficients are
\[
\begin{array}{c|l}
(p,j)& W_{pj}\\\hline
(3,2)&-\theta^2/18+\theta/6-1/9\\
(3,1)&2\theta^2/9-\theta/2+2/9\\
(2,2)&-5\theta^2/18+4\theta/9-1/9\\
(2,1)&2\theta/3-4/9\\
(2,3)&\theta^2/18-\theta/6+1/9
\end{array}
\]
The exact same angular enumeration through two Gaussian derivative lists generates these 14 monomial coefficients. The inner UV missing-strip formula in the scalar-heat note gives rational integrands
\[
 { -6z^3+27z^2-10z+1\over9(1+z)^5},\quad
 {2(4z-1)\over9(1+z)^5}
\]
on \([0,1/2]\), \([1/2,\infty)\), respectively. Their integral is \(5/486+8/243=7/162\). This is a separate change to the independently smoothed vertex ledger, not part of the domain difference below.

## 2. Actual differentiated gauge heat inverse

For a regular positive background-covariant gauge Hessian \(K(B)\), the UV regulated inverse \(R_\epsilon=\int_{\epsilon^2/4}^\infty e^{-sK}ds\) has exact derivative \(-\int_{s_1+s_2\ge\epsilon^2/4}e^{-s_1 K}K'[B]e^{-s_2K}ds_1ds_2\). The independent propagator prescription instead uses \(s_1,s_2\ge\epsilon^2/4\). Thus one must add the newly admitted domain, with its signed numerator.

For the previously enumerated type-II local-current mixed graph, denote \(\lambda_1=R/(4s_1)\), \(\lambda_2=R/(4\tau)\), \(\tau\) the summed heat times of the inner gauge and spin convolution, and \(\theta=s_2/\tau\). Set \(u=R/\epsilon^2\) and \(w=\lambda_1/\lambda_2\). The independent UV cut requires
\[
 u\ge\lambda_2 u_s,\quad u_s=\max(w,1/\theta,1/(1-\theta)).
\]
The actual differentiated gauge UV cut requires
\[
 u\ge\lambda_2 u_c,\quad u_c=\max(w/(1+\theta w),1/(1-\theta)).
\]
The spin heat cutoff is still independently applied here. This calculation does not differentiate the spin cutoff. Upper proper-time domains are not the object of this UV difference. In extracting its local finite term the external profile is constant near the UV root, with the true outer derivative source kept in the earlier ledger.

Integrate \(du/(2u)\) over the changed domain, remembering the negative sign of the inner mixed convolution relative to its stripped angular list. Set \(t=\lambda_1/(\lambda_1+\lambda_2)\), integrate \(\lambda_1+\lambda_2\) with exponential weight and Jacobian. Thus
\[
 \Delta_{\rm domain}=-\tfrac12\int_0^1d\theta\int_0^1dt\,W(t,\theta)\log(u_s/u_c),\qquad
 W=\sum_{p,j}(p+j)!\,W_{pj}(\theta)t^p(1-t)^{j-1}.
\]
Adding the previously independently enumerated ordinary type-II angular table to the extra five rows above simplifies the polynomial identically to
\[
 W=-\tfrac83 t^2(t\theta^2-2t\theta-2t+\theta+1).
\]
In this derivation the factorial is the radial integral of \((\lambda_1+\lambda_2)^{p+j}\), not an extra diagram symmetry factor.

## 3. Exact elementary integral

For \(\theta<1/2\), the two changes of maximizing constraint occur at \(t_c=1/[2(1-\theta)]\) and \(t_s=1/(1+\theta)\). The relative order flips at \(\theta=1/3\). The logs on the consecutive intervals are respectively:
* \(t\le\min(t_c,t_s)\): \(\log((1-\theta)/\theta)\).
* \(t_c<t<t_s\): \(\log((1-(1-\theta)t)/(\theta t))\).
* \(t_s<t<t_c\): \(\log((1-\theta)t/(1-t))\).
* \(t\ge\max(t_c,t_s)\): \(\log((1-(1-\theta)t)/(1-t))\).

For \(\theta\ge1/2\) the log is zero until \(t_s=1/(2-\theta)\), then \(\log((1-\theta)t/(1-t))\). Each primitive in \(t\) is elementary. For \(b\ne0\), \(v=-a/b\), a primitive of \(t^n\log(a+bt)\) is
\[
 {t^{n+1}-v^{n+1}\over n+1}\log(a+bt)
 -\sum_{j=0}^{n}{v^j t^{n+1-j}\over(n+1)(n+1-j)}.
\]
At a zero of \(a+bt\) take the finite limit; for \(a=0\) use \(t^{n+1}(\log(bt)-1/(n+1))/(n+1)\). The remaining real rational/log integrals over \([0,1/3],[1/3,1/2],[1/2,1]\) give, independently without using the previous residual,
\[
 \boxed{\Delta_{\rm domain}=-20/81-(2/9)\log(3/2).}
\]
Exact checker rederives the extra vertex angular table and its independent strip, integrates the combined domain polynomial and verifies the stated value. The prior scalar independent-heat primitive finite coefficient was \(+20/81+(2/9)\log(3/2)\). Consequently precisely this **domain correction** is its negative. This is a genuine nontrivial cancellation, but it is not the full answer. In particular the separate background gauge-fixing independent strip \(+7/162\) is not included in that cancellation. Do not drop it, or infer that other source variations must cancel it by formal Q1 P=0.

Remaining tasks include the actual differentiated spin inverse and numerator, consistent Maxwell regulated contact and longitudinal endpoints, true local high proper-source completion and the finite physical observer/Gram normalization. UV gauge summed-domain arithmetic alone, even with this exact cancellation, is not actual lattice weak2 qP, physical d2, or the full ordinary source.
