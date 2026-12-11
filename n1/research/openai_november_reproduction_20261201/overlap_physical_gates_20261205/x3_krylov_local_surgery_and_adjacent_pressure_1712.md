# Krylov improvement for physical overlap endpoint surgery

An endpoint estimate for the actual massive Pfaffian; not a gauge-law comparison or score change. Let \(H,H'\) be bounded Hermitian Wilson kernels with a common positive spectral gap \(g\), and let \(r_0=\operatorname{rank}(H'-H)\). A change of \(r\) fine links has \(r_0\le Cr\). No gapped interpolation, fixed topology, or separation of the changed links is required.

**Exponential singular decay in rank, rather than distance.** Fix \(M\) greater than both operator norms. Truncate the binomial series of \(z^{-1/2}\) about \(1\) to approximate \(\operatorname{sign}(H)= (H/M)(H^2/M^2)^{-1/2}\) by one polynomial \(p_k(H)\) of degree \(2k+1\), using the same polynomial on \(H'\). On the spectral set \(g\le |h|\le M\) the sup error is at most \(C e^{-ck}\) by geometric convergence on \(0\le 1-h^2/M^2\le1-g^2/M^2\). For every integer \(d\ge1\),
\[
 H'^d-H^d=\sum_{a=0}^{d-1}H'^a(H'-H)H^{d-1-a}.
\]
The images of **all** terms in \(p_k(H')-p_k(H)\) therefore belong to the same Krylov space \(\sum_{a=0}^{2k}H'^a\operatorname{Ran}(H'-H)\) of dimension at most \((2k+1)r_0\). After multiplication by the fixed overlap chirality matrix, the same rank bound approximates \(D'-D\) to error \(C e^{-ck}\). Min–max gives
\[
 s_j(D'-D)\le C e^{-c j/r_0}
\]
after increasing the prefactor for early indices. This improves the spatial truncation estimate \(C e^{-c(j/r_0)^{1/4}}\). The case \(r_0=0\) is equality throughout.

As before, physical \(D_m=mI+(1-m)D\) and \(D_m'\) have singular floor \(m\), and the determinant bound in both directions proves
\[
 \left|\log\frac{|\operatorname{Pf}(CD_m')|}{|\operatorname{Pf}(CD_m)|}\right|
 \le Cr_0(1+\log(1/m))^2,\qquad 0<m\le1.
\]
Indeed \(\sum_j\log(1+(C/m)e^{-c j/r_0})\lesssim r_0(1+\log(1/m))^2\) by splitting at \(j\asymp r_0(1+\log(1/m))\). This is an improvement from the fifth power of the logarithm, not a polynomial-scale gauge weight.

**Variation of the adjacent-mass multiplier.** For \(1\le\lambda\le2\), \(\lambda m\le1\), the log of the physical Pfaffian multiplier is the singular-value linear statistic with test
\[
 F_{\lambda,m}(s)=\tfrac14\log\!\left[1+(\lambda^2-1)
      \frac{m^2(1-s^2)}{m^2+(1-m^2)s^2}\right],\quad 0\le s\le1 .
\]
Extend \(F\) by zero for \(s\ge1\). It is nonnegative decreasing, total range \(O(\lambda-1)\), and Lipschitz constant \(O((\lambda-1)/m)\), by the explicit derivative of the rational profile (for \(m\) bounded away from zero the same bound is immediate). Write the exact difference \(D'-D=R+E\) with \(R\) its leading \(k r_0\) singular terms. Then \(\|E\|_1\le Cr_0e^{-ck}\). The rank perturbation changes each singular-value counting function by at most \(k r_0\), so it costs \(O((\lambda-1)k r_0)\) in the statistic. The remainder costs at most \(\operatorname{Lip}(F)\|E\|_1\) by the trace-norm singular-value perturbation inequality. Taking \(k\asymp1+\log(1/m)\) gives
\[
 \left|\log R_{\lambda,m}(U')-\log R_{\lambda,m}(U)\right|
 \le C(\lambda-1)r_0(1+\log(1/m)),\qquad
 R_{\lambda,m}=\frac{|\operatorname{Pf}(CD_{\lambda m})|}{|\operatorname{Pf}(CD_m)|}.
\]
This is a comparison of adjacent **multipliers**, not the endpoint gauge densities. It is uniform in total volume and accepts endpoints of different index. It does not bound the annealed multiplier on the original gauge law: typical endpoint geometry and the overlap hard/soft mode budget remain independent inputs.
