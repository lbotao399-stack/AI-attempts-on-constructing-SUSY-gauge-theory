# Ward: positive-mass activity controls the double-soft local leverage at a cofactor scale

Let \(H=D^\dagger D\) on the literal overlap history, \(\Pi_\sigma=(1+\sigma\gamma_5)/2\), \(0<\eta<1\), \(E=\eta^2(H+\eta^2)^{-1}\), and \(W\) the same nonnegative exponentially localized diagonal spatial weight from the link double-soft estimate. Write \(\ell_\sigma=\operatorname{Tr}(W\Pi_\sigma E^2)\) and \(D_\eta=\eta+(1-\eta)D\). The finite-mass native reader \(B_\eta=\Re(D_\eta^{-1}-I)\) is nonnegative and exactly
\[
B_\eta=\eta(1-\eta)(I-H)[\eta^2+(1-\eta^2)H]^{-1}.
\]
For a scalar \(0\le h\le1\), let \(a=\eta^2/[\eta^2+(1-\eta^2)h]\in[\eta^2,1]\). Then \(E(h)\le a\), \(a^2\le(1+\eta^2)a-\eta^2\), and \(a=\eta^2+\eta(1+\eta)B_\eta(h)\). Therefore
\[
\ell_\sigma\le \eta^4\operatorname{Tr}(W\Pi_\sigma)+
 \eta(1+\eta)(1+\eta^2)\operatorname{Tr}(W\Pi_\sigma B_\eta).
\]
This uses the native contact \(-I\), which is why the hard endpoint bound is order \(\eta^4\).

Set \(W_\sigma=W\Pi_\sigma\) and \(p_\eta=|\operatorname{Pf}(CD_\eta)|\). For positive \(t\) near zero, use the positive oriented activity
\[
A_\sigma(t)=p_\eta \det\!\left(I+t W_\sigma^{1/2}(D_\eta^{-1}-I)W_\sigma^{1/2}\right)^{1/2},\quad A_\sigma(0)=p_\eta.
\]
Its derivative is exactly \(p_\eta\operatorname{Tr}(W_\sigma B_\eta)/2\); the branch is fixed at zero, and charge compatibility makes the derivative the real trace. No change to the original Ward mark is made. Let \(P_{r+1}(D_m)\) be the original cofactor envelope from removing the \(r+1\) smallest skew pairs. For \(|m|\le\eta\), same-history singular values obey \(s_i(D_m)\le s_i(D_\eta)\) and \(s_i(D_\eta)\ge\eta\), whence \(P_{r+1}(D_m)\le \eta^{-(r+1)}p_\eta\). One may retain the exact tail ratio instead of taking this uniform upper bound. For any one common nonnegative history weight \(b\), in particular the absolute factor from the unchanged wedge polynomial budget, put \(U_\sigma=\int b\,p_\eta\ell_\sigma\,d\nu\). Then
\[
\int b\,P_{r+1}(D_m)\sqrt{\ell_+\ell_-}\,d\nu
\le\eta^{-(r+1)}\sqrt{U_+ U_-},
\qquad
U_\sigma\le\eta^4\operatorname{Tr}W_\sigma\!\int b\,p_\eta\,d\nu
+2\eta(1+\eta)(1+\eta^2)\,\partial_t\!\int b\,A_\sigma(t)\,d\nu\big|_{0}.
\]
On a finite lattice all integrals are at unchanged coupling, paths and marks; when the given nonnegative \(b\) is bounded, differentiation is immediate. This is a rigorous sufficient pressure criterion for an upper envelope only. No actual bound relative to the signed Ward determinant is furnished, and at \(\eta\asymp N^{-1}\) the prefactor \(\eta^{-(r+1)}\) plus the true activity derivative can be large. The algebraic replay has 96,600 integer comparisons.
