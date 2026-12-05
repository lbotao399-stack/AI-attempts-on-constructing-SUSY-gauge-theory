# Gap-free polynomial Haar enclosure of the actual finite-cutoff AP mixed Gram

Use the literal B02 one-hole saturation and the full original fundamental Wilson gauge weight, or use the physical cut-averaged Gram of the localization certificate. The costly nonpolynomial operation in either numerator is the actual sign of the Hermitian adjoint Wilson kernel. There is a constructive certified enclosure of every entry by computable Haar moments of polynomials. It requires **no gap size, no quantitative small-gap estimate, and no pointwise substitution for the gauge integral.**

## A polynomial majorant for the true matrix-sign error

Choose a fixed bound \(L\ge\sup_U\|H_W(U)\|\) by the finite Wilson stencil triangle inequality, using the original AP adjoint links. Set \(T=1-H_W^2/L^2\), \(0\le T\le1\), and
\[
 q_M(H_W)=\frac{H_W}{L}\sum_{n=0}^M c_nT^n,\qquad c_n=4^{-n}{2n\choose n}.
\]
Each coefficient is exact rational, and \(q_M\) is a bounded Hermitian polynomial of degree \(2M+1\). For \(0<|s|\le1\), \(t=1-s^2\), the binomial identity gives
\[
 |\operatorname{sgn}(s)-s\sum_{n=0}^M c_nt^n|
 = |s|\sum_{n>M}c_nt^n
 \le |s|t^{M+1}\sum_{k\ge0}c_kt^k=t^{M+1}.
\]
The inequality uses \(c_{k+M+1}\le c_k\), not a bound uniform in a presumed spectral gap. With \(\operatorname{sgn}(0)=0\) the pointwise error inequality still holds at zero. With another physically prescribed bounded sign at zero, the same bound holds there provided its magnitude is at most 1. In operator order,
\[
 -T^{M+1}\ \le\ \operatorname{sgn}(H_W)-q_M(H_W)\ \le\ T^{M+1},
 \qquad
 \|\operatorname{sgn}(H_W)-q_M(H_W)\|\le\operatorname{tr}T^{M+1}.
\]
Using the full trace is convenient but not required. For any two vectors \(a,b\),
\[
 |a^\dagger(\operatorname{sgn}(H_W)-q_M(H_W))b|
 \le (a^\dagger T^{M+1}a)^{1/2}(b^\dagger T^{M+1}b)^{1/2}.
\]
All matrices here are functions of the same \(H_W\); diagonalize it, write the error as \(T^{(M+1)/2}ET^{(M+1)/2}\) with contraction \(E\), and apply Cauchy–Schwarz. This sharper variant avoids paying the whole volume trace when testing local or rank-one hole fields. Transposes in Majorana expressions can be absorbed by conjugating the relevant row in the complex inner product. Exact local \(C,\gamma_5\) and reflection factors are kept in \(a,b\), not absorbed into sign conventions.

## Full Wilson integration with computable polynomial error

Write the Wilson weight, up to a common positive field-independent factor, as \(e^{V(U)}\), \(V=\sum_p\beta(1+\frac12\operatorname{tr}U_p)\), \(0\le V\le B=2\beta |P|\), using the exact half-trace coefficient of the convention. If fixed half-field plaquettes contribute constants, they may be factored exactly first to reduce \(B\), and restored entry by entry (they are not interchangeable between entries). Let \(P_K(V)=\sum_{k=0}^K V^k/k!\). For \(K+2>B\),
\[
 0\le e^V-P_K(V)\le R_K=\frac{B^{K+1}}{(K+1)!\,(1-B/(K+2))}.
\]
For the true scalar mixed-block weight \(g(U)\), including literal polynomial probes and any constant overlap part, let \(g_M\) use \(q_M\) only in place of the sign. Suppose \(|g|\le C_0\) and write the sign-dependent part as \(a(U)^\dagger\operatorname{sgn}(H_W(U))b(U)\) or a finite sum of such terms, with known scalar constants retained. Then the physical raw entry has the enclosure
\[
 \left|\int e^V g\,d\mu-\int P_K(V)g_M\,d\mu\right|
 \le \left(\int P_K(V)\,a^\dagger T^{M+1}a\,d\mu\right)^{1/2}
      \left(\int P_K(V)\,b^\dagger T^{M+1}b\,d\mu\right)^{1/2}
      +C_0 R_K.
\]
Use the sum of these bounds for a finite sum. The measure \(\mu\) is the actual independent SU(2) Haar link product, either over all lattice links or over both cut layers at fixed half fields. Every integral on the right and the central estimate is a true Haar moment of an explicit polynomial in unit quaternion coordinates: fundamental plaquette half-traces and adjoint link entries are polynomials, as are polynomial test holes, the local Wilson stencil, its powers and both Taylor factors. Use normalized Haar on \(S^3\). For each link, an odd component exponent kills a monomial; all even exponents have the exact moment
\[
 \int_{S^3}\prod_{\alpha=0}^3q_\alpha^{2a_\alpha}\,d\mu
       =\frac{\prod_\alpha (1/2)_{a_\alpha}}{(2)_{\sum_\alpha a_\alpha}}.
\]
Multiply these factors across the **independent Haar** links after expanding the genuine Wilson and numerator polynomials. This does not factor the interacting measure or replace a link by its mean. Arbitrary actual coefficients can be retained symbolically or put in rigorous intervals; for algebraic half-link values and a rational enclosure of \(\log N\), interval replay is finite for each fixed \(K,M\). The actual \(q_M\) still contains the AP seams and all local paths in its powers.

At every cutoff where the kernel is nonsingular at at least one gauge field of the integration family, analytic nonidentity gives Haar-null singular locus. Dominated convergence with \(\|a\|,\|b\|\) bounded gives arbitrarily small moment errors by raising \(M,K\). Thus a strict **native** raw Gram sign is eventually certifiable for fixed polynomial probes or witnessed cut pairs. For a cut pair, combine with half-orbit localization to produce a genuine ambient counterexample if a negative eigenvalue is found. This is a mathematical convergence guarantee, not a practical complexity or uniform spectral estimate. No genuine four-dimensional signed eigenvalue has been evaluated here. The exact replay checks 10,431 rational scalar tail cases plus 48 quaternion integrated moment identities (10,479 total), not a physical Gram. No sign, gate or score claim.