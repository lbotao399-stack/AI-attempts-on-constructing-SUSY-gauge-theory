# B02: deterministic high-spectrum removal for the true rooted cut pressure

The one-cut Gram comparison routes the outgoing charged source into an actual incoming Pfaffian with compatible positive contact \(B=J^2+tP\). Keep \(J\) on the fixed patch, and use the literal \(t=\xi_b\) and unchanged selected rows for \(P\). Then \(\operatorname{Tr} B+\|B\|\le C_R\) uniformly (fixed-rank selected rows, or any other choice with this trace bound). The contact is an estimating numerator, not a change of the original law.

Almost surely under the massless vacuum, \(D\) is invertible: the positive massless Pfaffian itself vanishes at its zero fibers. The projection cutoff in the following formula is spectral separately on each original gauge history. Put \(X_\gtrless=B^{1/2}D^{-1}E_\gtrless B^{1/2}\), where \(E_{\ge}\) is the exact \(\sigma(D)\ge\eta\) projection and \(E_<\) its complement. Normal overlap and the GW circle give \(\Re D^{-1}=1\), so each \(X_\gtrless\) is accretive, with real part \(B^{1/2}E_\gtrless B^{1/2}\). In particular \(\|(1+X_\ge)^{-1}\|\le 1\), and
\[
 { \operatorname{Pf}(C[D+B]) \over \operatorname{Pf}(CD) }
 =|\det(1+X_\ge)|^{1/2}
  \big|\det(1+(1+X_\ge)^{-1}X_<)\big|^{1/2}.
\]
The high factor is bounded *deterministically*, not only in mean:
\[
 \log|\det(1+X_\ge)|^{1/2}
 \le \tfrac12\operatorname{Tr}\Re X_\ge+\tfrac14\|X_\ge\|_{\rm HS}^2
 \le \tfrac12\operatorname{Tr}B+
    {\|B\|\operatorname{Tr}B\over4\eta^2}.
\]
Alternatively \(\log|\det(1+X_\ge)|^{1/2}\le\|X_\ge\|_1/2\le \operatorname{Tr}B/(2\eta)\) by the same singular-value determinant estimate used below. The first quadratic inequality is \(\log(1+Y)\preceq Y\) for \(Y=2\Re X_\ge+X_\ge^\dagger X_\ge\ge0\) inside the determinant. The second uses \(\|D^{-1}E_\ge\|\le\eta^{-1}\) and the HS norm of \(B^{1/2}\). For the remaining factor, exterior-power singular comparisons or \(|\det(1+Y)|\le\prod_i(1+s_i(Y))\) give
\[
 \big|\det(1+(1+X_\ge)^{-1}X_<)\big|^{1/2}
 \le\det(1+|X_<|)^{1/2}.
\]
Thus for \(\eta=\beta^{-1/8}\sqrt{\log(2+\beta)}\) the deterministic hard cost is \(\exp(C_R\beta^{1/8})=N^{o(1)}\) at the original coupling. The same argument gives a true one-sided source budget on the analyzed cut image:
\[
 C_R N^{-4a_R+o(1)}
 \mathbb E_\nu\!\left[{\bf1}_{\mathcal E}\det(1+|B^{1/2}D^{-1}E_< B^{1/2}|)^{1/2}\right].
\]
This version of the expectation requires that exact-zero fibers have bare Haar measure zero on the incoming cut domain (not just zero vacuum weight). Without that extra fact, write the original normalized Haar numerator as its invertible-fiber contribution controlled by this display, **plus** its raw, nonnegative exact-zero-fiber contact pressure. The determinant split on invertible histories uses no pointwise approximation or conditional denominator. It leaves precisely a localized deep dressed pressure and the possible raw zero contribution; a mean moderate Weyl bound cannot alone bound either. No closure of B02 or score credit.
