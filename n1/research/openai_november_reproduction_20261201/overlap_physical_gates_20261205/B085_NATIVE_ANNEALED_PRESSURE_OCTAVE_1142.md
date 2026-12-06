# One annealed positive-scale test for the native filtered pressure

Hold the gauge lattice, coupling, source, history and nonnegative prefactor \(w(U)\) fixed. For the actual contacted or uncontacted charge-skew matrix, write its Takagi singular values with one \(s_i\) per skew pair (full singular spectrum contains two copies). With \(\gamma=2k\), set
\[
 P_\mu(U)=\prod_i(s_i^\gamma+\mu^\gamma)^{1/\gamma},\quad
 Z_\mu=\int wP_\mu,\quad P_0=|\mathrm{Pf}(CA)|.
\]
These definitions agree with the determinant filter of the 11:12 packet. No division by the massless Pfaffian is needed. For every \(0<\rho<1\),
\[
 P_0\le P_{\rho\mu}\le \rho P_\mu+(1-\rho)P_0,\qquad
 \frac{Z_{\rho\mu}/Z_\mu-\rho}{1-\rho}\le\frac{Z_0}{Z_\mu}
 \le\frac{Z_{\rho\mu}}{Z_\mu}.
\]
Indeed \(f_s(\mu)=\|(s,\mu)\|_\gamma\) is nonnegative, nondecreasing and convex in \(\mu\ge0\). The product of two nonnegative nondecreasing convex functions is convex, since the product of their affine endpoint bounds is bounded by the affine interpolation of the products (the difference is the nonnegative ordered cross term). Induct to the whole product, and interpolate \(0,\mu\). Alternatively let \(x_i=s_i^\gamma/(s_i^\gamma+\mu^\gamma)\), \(c=\rho^\gamma\); the exact gap \(c+(1-c)xy-[c+(1-c)x][c+(1-c)y]=c(1-c)(1-x)(1-y)\) gives \(P_{\rho\mu}/P_\mu\le(c+(1-c)(P_0/P_\mu)^\gamma)^{1/\gamma}\), whose right hand side is convex in \(P_0/P_\mu\) and lies below its secant. For a single permanent singular pair and all other \(s_i/\mu\to\infty\), the lower-bound threshold \(\rho\) is sharp for the algebraic class; no such ensemble is asserted for the physical theory. The derivation allows even positive pressure-measure weight of exact zero sectors.

Thus to bound \(Z_\mu/Z_0\) uniformly it suffices to show just one strict positive-scale gap \(Z_{\rho\mu}/Z_\mu\ge\rho+\epsilon\) uniformly for fixed \(\rho,\epsilon>0\); conversely a uniform \(Z_0/Z_\mu\ge\delta>0\) implies such a gap for some \(\rho<\delta\). This reduces the issue to measuring two positive pressure integrals at the same cutoff, with the same original \(w\), not to proving a gap pointwise or executing an infinite shell count. It does not prove the positive-scale gap in the actual law.

## One physical mass ladder for both uncontacted and fixed-rank terminal pressure

For \(D_m=mI+(1-m)D\) with \(0<m\le1\) and positive terminal \(\tau P\) (\(P\) an orthogonal projection of rank \(R\) preserving the charge-skew action), \(\Re D_m\succeq m I\) implies \(\|D_m^{-1}\|\le m^{-1}\) and \(\Re D_m^{-1}\succeq0\), by congruence. The determinant lemma and smallest/largest singular value bounds on the compression give
\[
 1\le \frac{|\mathrm{Pf}(C(D_m+\tau P))|}{|\mathrm{Pf}(CD_m)|}
 =|\det_{\mathrm{im}P}(I+\tau PD_m^{-1}P)|^{1/2}
 \le (1+\tau/m)^{R/2}.
\]
So the positive-mass signed-binomial same-history ladder products of the 11:12 packet are two-sided comparable with and without terminal, with constants uniform for fixed \(R,k\) and bounded \(\tau/\mu\) at \(m_j\asymp\mu\). If the octave is used at both scales while holding the terminal fixed, \(\tau/(\rho\mu)\) still has a fixed bound. Any use of a physical ladder to certify the octave must keep these comparison constants in the numerator/denominator, and prove the required strict ratio after the loss. Do not apply convexity directly to that product of signed powers, or take each mass expectation independently before forming it.

For an ordinary decomposable raw source word of even degree \(r\), orthonormal row completion bounds its complementary insertion by its row Gram-volume times the product of the largest \(n-r\) full-list singular values to power \(1/2\). Replacing them by the corresponding filtered singular values and filling in the omitted factors costs at most \(\mu^{-r/2}\). Thus the raw coefficient is bounded by its row volume times \(\mu^{-r/2}P_\mu\) even at singular configurations. In the actual unmarked vacuum law the same octave ratio, if proved, would supply all fixed-degree polynomial ordinary bounds for the B02 half-Wick null transfer. The original marked B08.5 measure still needs its own ratio and signed Ward residual; the argument transfers a target, not the measure or a physical conclusion.

The sharp product-gap algebra was replayed in 44,099 BigInt grid cases, plus 8,607 exact secant inequality cases. The terminal comparison is independently an analytic compression argument (including the noncommuting case). No full cutoff-uniform pressure bound or score credit.
