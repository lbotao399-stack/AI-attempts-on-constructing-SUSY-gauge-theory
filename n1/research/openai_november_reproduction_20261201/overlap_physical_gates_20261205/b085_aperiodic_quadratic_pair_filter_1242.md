# A local polynomial filter for the true quadratic chiral Schur response

Consider an actual admitted adjoint overlap field. Let \(A=\gamma_5D\), \(P=1_{[0,u^2]}(A^2)\), \(Q=I-P\), \(0<u\le1/2\). The spectrum is contained in \([-1,1]\). Hold \(P\) fixed during any admissible angular ray and retain the actual first two coefficients \(V=A'(0)\), \(W=A''(0)/2\). The zero-energy Schur coefficient is exactly
\[
K=P[W-VQ(QAQ)^{-1}QV]P,\qquad G=PVP .
\]
The formula follows because \(QAP=0\) at the base. For \(|z|\le c u\), the hard inverse and exact Schur expansion retain the cubic bound \(O_M(|z|^3/u^2)\) in the common collar mark \(M=P\chi P\), using the marked outer legs of the genuine angular derivative and Taylor remainder. No characteristic projector is treated as a local operator.

For integer \(L\ge1\), define
\[
q_L(y)=\frac{T_L((1+u^2-2y)/(1-u^2))}{T_L((1+u^2)/(1-u^2))},
\qquad f_L(s)=\frac{1-q_L(s^2)}s .
\]
Since \(q_L(0)=1\), \(f_L\) is an odd polynomial, with value zero at \(s=0\). For \(u\le |s|\le1\), the numerator Chebyshev argument lies in \([-1,1]\), whereas the denominator is \(\cosh(2L\,\mathrm{artanh}(u))\). Hence \(|f_L(s)-1/s|\le(2/u)e^{-2Lu}\). For \(0\le y\le u^2\), \(q_L(y)\) is between zero and one and \(1-q_L(y)\le C L y/u\): on the exterior real arguments \(\ge1\) its derivative is bounded by the derivative at the right endpoint, whose denominator-normalized magnitude is at most \(C L/u\) by the hyperbolic formula. Consequently \(\sup_{|s|\le1}|f_L(s)|\le C(\sqrt{L/u}+1/u)\) by minimizing \(1/|s|\) and \(C L|s|/u\) on \(|s|\le u\) and using the hard error elsewhere. Exact functional calculus yields
\[
Q(QAQ)^{-1}Q=f_L(A)-P f_L(A_P)P+E,\qquad \|E\|\le (2/u)e^{-2Lu}.
\]
Thus the truly local quadratic pair operator is \(W-Vf_L(A)V\) and the omitted low contribution is exactly \(G f_L(A_P)G\). Its norm measured with both \(M^{-1/2}\) factors costs at most \(C\|\widetilde G\|^2(\sqrt{L/u}+1/u)\); the hard-error cost is \(C u^{-1}e^{-2Lu}\) by the marked derivative outer-leg bound. In particular this approximation is useful when the genuine first-order slope is small, not because a projected second-order term is unconditionally local.

The locality length follows from the exponential overlap kernel: conjugation by a fixed small exponential spatial weight keeps \(A\) bounded uniformly. The coefficients of the polynomial have at most exponential growth in \(L\), uniformly for \(u\le1/2\), by the elementary three-term recursion. The resulting kernel is bounded by \(C e^{C L-c d(x,y)}\). Inserting the actual exponentially anchored one-link derivatives on the two ends gives the analogous separated-pair estimate, while the spectral bound above controls near pairs. The direct term \(W\) comes from differentiating the gapped Wilson-sign contour twice, with one actual second variation or two actual link insertions. There is no claim that a sum of pair currents has a sign.

To use this for a real quadratic witness with normalized chiral baseline \(T_0\), verify on the actual angular profile that the local chiral second-order coefficient \(K_{\rm loc}\) satisfies \(s_{\min}(K_{\rm loc})\ge j\) and \(T_0^*K_{\rm loc}+K_{\rm loc}^*T_0\succeq-\rho^2j^2I/4\). At angle \(\rho\), the squared singular-value lower bound before errors is \(3\rho^4 j^2/4\). The actual linear term, both explicit corrections above, and the cubic term are smaller than a fixed part of the margin if \(\|\widetilde G\|\ll\rho j\), \(\|\widetilde G\|^2(\sqrt{L/u}+1/u)+u^{-1}e^{-2Lu}\ll j\), and \(\rho\ll u^2 j\). The exact chiral Schur determinant bound then applies. Even with all these verified inequalities, an ambient result still needs a hard determinant comparison and sufficient probability under the original measure. No score credit.
