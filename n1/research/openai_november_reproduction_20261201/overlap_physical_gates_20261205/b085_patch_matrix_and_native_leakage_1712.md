# B08.5: a patch-measurable polynomial matrix with explicit nonlocal leakage

Let \(A=(\Gamma_5+\operatorname{sgn}W)/2\) be the physical Hermitian overlap on the strict Wilson collar, \(P=1_{[0,u^2)}(A^2)\), \(Q=1-P\), and \(H=QAQ|_{\mathrm{ran}Q}\). Let \(Y_0\) be stacked actual trial source columns supported in the interior of a patch, with their chosen native weights. They must be computable from that patch. The hard columns \(Y=QY_0\) need not be patch-measurable. This distinction also excludes replacing a genuinely nonlocal sideband source by \(Y_0\) without a separate approximation estimate.

Use the Chebyshev polynomial \(q=q_{\ell,v}\) with design edge \(u\le v\le1/2\) and \(g(s)=(1-q(s^2)^2)/s\), extended polynomially at zero. The exact residual-fit return in [the coercive note](b085_coercive_signed_sideband_fit_1612.md) gives on the full operator
\[
 Y^*H^{-1}Y-Y_0^*g(A)Y_0
 =Y^*q(H^2)\,H^{-1}q(H^2)Y-Y_0^*P g(A)P Y_0 .
\]
Consequently an explicit two-sided error in Loewner order is
\[
 \pm\big[Y^*H^{-1}Y-Y_0^*g(A)Y_0\big]\preceq
 \frac{Y_0^*1_{[u,v)}(|A|)Y_0+4e^{-4\ell v}Y_0^*Y_0}{u}
 + C(\sqrt{\ell/v}+1/v)\,Y_0^*P Y_0 .
\]
The slope norm uses \(1-q^2\le2(1-q)\) on the soft region where \(0\le q\le1\), and \(g\) is \(O(1/v)\) on the hard part. The two displayed spectral Grams are genuinely nonlocal; the estimate does not make them patch-measurable. It specifies what must be made small to transfer the **local** signed test to the actual hard return, including all mixed sideband entries.

For a bona fide patch-local calculation, fix \(c\ge\|W\|\) uniformly and use the contraction
\[
 S_J(W)=(W/c)\sum_{n=0}^{J}\binom{2n}{n}4^{-n}(I-W^2/c^2)^n .
\]
Its operator norm is at most one on the entire real spectral interval \([-c,c]\), including zero, since the positive truncated binomial sum multiplied by \(|w|/c\) is bounded by its infinite sum \(1\) for \(w\ne0\). On the actual gapped Wilson torus it approximates the sign by \(Ce^{-c_0J}\). On the finite Dirichlet restriction of the same Wilson stencil use the same principal submatrix and same polynomial; it need not itself be gapped. Set \(A_J=(\Gamma_5+S_J(W))/2\). The polynomial \(g(A_J)\) has Wilson propagation range \(O(\ell J)\). Its matrix on \(Y_0\) is exactly the same from the full stencil or the Dirichlet patch if the support has that buffer from the boundary, by counting paths of the allowed stencil words. Uniform monomial bounds \(\sum|g_k|\le e^{C\ell}\) and contractions give error \(\|g(A)-g(A_J)\|\le C e^{C\ell-c_0J}\) by telescoping. In particular \(J\) proportional to \(\ell+\log(1/\varepsilon)\) controls this error at \(\varepsilon\) with no boundary sign-gap assumption. The patch retains the same AP sign convention on any included seam link.

This separates a precisely local binary test (room for a prescribed chiral phase margin in the polynomial response) from nonlocal source leakage and from actual conditional occurrence. It does not identify measurable phase-positive rough patches under the original collar or control those two spectral Grams. No ambient result, physical score, or gate completion.
