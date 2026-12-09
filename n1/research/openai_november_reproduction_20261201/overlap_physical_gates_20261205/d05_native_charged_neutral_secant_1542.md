# D05: charged and neutral same-ensemble finite-floor tests

Use the original adjoint AP half-overlap on \(N=32\cdot3^j\), \(\beta=3\log N/\pi^2\), with its original collar and gauge measure \(\mu_\beta\). Fix the two independent separated opposite-Weyl calibration profiles defining \(c_1\), and one fixed separated same-Weyl test. All raw coefficients use the same vacuum units. The matched Gaussian comparator for the same-Weyl test is zero. The claim below is a sufficient same-ensemble lower test, not a continuum result.

## Upper bound for the physical calibration

Let \(x=3/(8N^2)\), \(G_P(t,U)\) be the same-history Poisson compensation, \(J_0(t)=\int_{\nu=0}G_P(t,U)d\mu_\beta\). The neutral contact-conjugated source has zero net axial charge, so its saturated coefficient vanishes in every sector of nonzero index, including vacuum-null fields. The finite separated Hilbert–Schmidt estimate uses the actual opposite-Weyl profiles and bounds the neutral raw coefficient pointwise by \(CN^2 G_P(x,U)\sum_i e^{-c N\sigma_i}\). This estimate includes exact paired neutral kernels via the saturation formula, not by division by the vacuum Pfaffian.

The exact logarithmic derivative of the compensator is a sum over the same slots, \(\partial_{\log x}\log G_P=(1/4)\sum_i\eta(\sigma_i^2/[x(1-\sigma_i^2)])\), where \(\eta(z)=\mathbb E e^{-e^{-\gamma_E}z/R}\) for the Gamma-plus-atom mixture. The Gamma scale can be fixed large enough for the derivative to dominate the ruler on \(\sigma_i^2\le1/2\); the other slots contribute at most \(C e^{-c'N}\) since the dimension is \(O(N^4)\). This domination includes \(\eta(0)=1\). Each log-floor derivative is nondecreasing in the floor, so \(s\mapsto G_P(e^s,U)\) is convex; positive integration and the forward secant give, for fixed \(a>1\),
\[
 c_1\le CN^2\left(\frac{J_0(ax)-J_0(x)}{\log a}+e^{-c'N}J_0(x)\right).
\]
Retain the stiff term even if the neutral response is small. Alternatively use the original neutral finite-source polynomial \(F_N(u)=\sum_{k\ge1}c_k u^k,\ c_k\ge0\): \(c_1\le F_N(u)/u\). Both denominators apply to the same \(c_1\), so use their minimum; the second uses the exact separated profiles and no spectral majorizer.

## Charged excess without a zero-floor extrapolation

The mandatory quartet yields \(G_P(t,U)=tR(t,U)\) on \(\nu=+4\), with \(R(0,U)=p_{\mathrm{red}}(U)\) on the minimal quartet and zero on larger kernels. The remaining Poisson product is nonnegative. Its individual excess above the zero-floor eigenvalue contracts by at least a factor \(\rho\) on \(x\mapsto\rho x\) for \(0<\rho<1\); a product expansion therefore gives \(0\le R(\rho x)-R(0)\le \rho(R(x)-R(0))\), including extra exact zero factors. Write \(J_{4,W}(t)=\int_{\nu=+4}W(U)G_P(t,U)d\mu_\beta\) for a bounded nonnegative floor-independent weight. The charged coefficient \(A_W=\int_{\mathrm{minimal},+4}W p_{\mathrm{red}}d\mu_\beta\) obeys
\[
\frac{J_{4,W}(\rho x)-\rho^2J_{4,W}(x)}{\rho(1-\rho)x}\le
A_W\le \frac{J_{4,W}(\rho x)}{\rho x}.
\]
For \(W\) take the exact positive polarized quaternionic pair weight of the chosen separated same-Weyl profiles, with zero on nonminimal fields. Then \(A_W\) is its raw Wick excess up to the fixed convention factor. The formula also holds for unweighted charge and there the extra-quartet threshold \(\rho^2\) is sharp. The interval width is the original weighted increment \(\int W(R(x)-R(\rho x))d\mu_\beta/(1-\rho)\), so cancellation in the lower estimator can be monitored directly. At fixed cutoff the bounds converge to the same coefficient as \(x\downarrow0\); there is no uniform interchange asserted.

Since \(xN^2=3/8\), a sufficient physical lower-margin test is a positive uniform lower bound on
\[
\frac{[J_{4,W}(\rho x)-\rho^2 J_{4,W}(x)]_+}
     {J_0(ax)-J_0(x)+e^{-c'N}J_0(x)}.
\]
Neither shifting the action nor controlling only the homogeneous topological coefficient supplies this ratio. A contact-only charged shape may still give zero fixed-profile numerator. A single measured positive margin would certify a lower bound at that cutoff, not a common limit. Exact arithmetic on 1,792 nonnegative cubic polynomial models checked the two secant orientations; the physical proof uses the separate contraction and axial selection above. No ledger change.
