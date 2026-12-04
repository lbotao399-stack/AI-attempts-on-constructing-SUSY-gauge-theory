# Site-local Wilson low-band density with unrestricted exterior

Use the static native Wilson–Majorana transfer, periodic spatial geometry, original temporal AP convention and \(|m|\le1/2\). Let \(S_U=L_U^\dagger\operatorname{diag}(b_U,(b_U^{-1})^T)L_U\), \(B_U=S_U-I\). Assume a site gauge exists in which the adjoint links touching the ball of radius \(2\le R\le N/4\) about \(x\) obey \(\|\operatorname{Ad}U_e-I\|\le\eta\); all exterior links are arbitrary. For each unit on-site test pin \(e_x\),
\[
 \langle e_x,{\bf1}_{[-u,u]}(B_U)e_x\rangle
 \le C\left(u+\eta+N^{-1}+\frac{\log(2+R)}R\right)^3,\qquad 0\le u\le1 .\tag{1}
\]
This includes exact zero modes. The input is a native site gauge on the ball, not merely bounds on plaquette magnitudes. A contractible region of flat torons can be gauged trivial in the ball, while its global seam remains unrestricted.

## Proof

In the indicated gauge, let \(V\) agree with \(U\) on the links touching the ball and set all other links to identity. The earlier global weak-link result AP_NATIVE_WEAK_LINK_LOCAL_SPECTRAL_DENSITY supplies its actual square-resolvent column estimate
\[
 \|(B_V-ir)^{-2}e_x\|_2^2\le C/r,\qquad C_1\eta+N^{-1}\le r\le1.
\]
For \(W=U,V\), put \(Q_W=L_W^{-1}\operatorname{diag}(I,b_W^T)\) and
\[
 K_W=(B_W-ir)Q_W
 =L_W^\dagger\operatorname{diag}(b_W,I)-(1+ir)Q_W .
\]
Both \(K_W,Q_W\) are sums of covariant paths of length at most 2 with universal coefficients. Uniform spectral bounds of the native transfer hold for arbitrary links: \(\|K_W\|\le M:=32\cdot131\), \(\sigma_{\min}(K_W)\ge r/8\), since \(\|Q_W^{-1}\|\le8\), \(r\le1\), and \(B_W\) is self-adjoint. On \([a,b]=[(r/8)^2,M^2]\) use
\[
 q_k(t)=\frac{T_k((b+a-2t)/(b-a))}{T_k((b+a)/(b-a))},\quad
 p_{k-1}(t)=(1-q_k(t))/t .
\]
Here \(p_{k-1}\) is polynomial and \(\sup_{[a,b]}|q_k|\le2e^{-crk}\), by the positive exterior Chebyshev parameter \((M+r/8)/(M-r/8)\). For \(D_W=Q_Wp_{k-1}(K_W^\dagger K_W)K_W^\dagger\), the identity \(p_{k-1}(K^\dagger K)K^\dagger-K^{-1}=-q_k(K^\dagger K)K^{-1}\) gives \(\|D_W-(B_W-ir)^{-1}\|\le Cr^{-1}e^{-crk}\). No boundary truncation of \(b^{-1}\) is used. All coefficients depend only on \(r\) and uniform bounds, so \(D_U^2e_x=D_V^2e_x\) if \(8k\le R\): every term traverses fewer than or equal to \(8k\) native links starting at the pin. The square error is at most \(Cr^{-2}e^{-crk}\) by the product telescoping identity and \(\|(B_W-ir)^{-1}\|\le1/r\). Consequently
\[
 \|(B_U-ir)^{-2}e_x\|_2 \le C r^{-1/2}+Cr^{-2}e^{-crk}.
\]
Choose \(k=\lfloor R/8\rfloor\) and \(r=\max\{u,C_1\eta+N^{-1},C_2\log(2+R)/R\}\) with large enough universal \(C_2\), so \(e^{-crk}\le r^{3/2}\) for \(r\le1\). If \(r>1\) use total local spectral mass one, increasing the final constant. Apply \({\bf1}_{[-r,r]}(t)\le4r^4/(r^2+t^2)^2\) in the native spectral calculus. Site gauge transformation only rotates \(e_x\), so (1) is frame independent.

## Local Wick stability for the same chart

Write \(r_*=\eta+N^{-1}+\log(2+R)/R\). The three-cutoff sign filter of AP_NATIVE_SELECTED_WICK_LOCAL_DENSITY gives localized matrix-element error \(O((\epsilon+r_*)^3)\) under this site spectral bound, by summing the fifth-power spectral tail; use spectral Cauchy–Schwarz for two different onsite pins. For the remaining resolvent integral over \(|t|\ge\epsilon\), use uniform sparse-pencil polynomials up to a large-\(|t|\) cutoff polynomial in \(R\). With \(\epsilon=C_3\log(2+R)/R\) and sufficiently large universal \(C_3\), the exponential error \(e^{-c\epsilon k}\) times the prefactors \(O(\epsilon^{-1}\log R)\) is \(O(R^{-3})\) at range \(4k<R\). The shared finite-range filter therefore has exactly equal onsite entries for \(U,V\), and their actual onsite vacuum projector entries differ by \(O(r_*^3)\), including modifications in the treatment of a zero mode within the local kernel mass bound. This concerns static prescribed charts and selected Wick entries, not the marked AP pair, an expectation under the interacting gauge law, or a scoring gate.

The 900,480-check modular replay tests the sparse-pencil algebra and exterior equality of the central columns for noncommuting fixtures. The spectral and geometric estimates are analytic.
