# Native axial sampler with exactly integrated polynomial controls

Use the true Wilson-only one-copy conditional, on a fixed axial exterior with original signed real rows \(p_j(x,y)\) including the oriented vacuum if needed. Do not divide by the pointwise Pfaffian. Use the exact disk/Haar quotient \(x=\pm(1-t^2)/(1+t^2)\), \(y=2tz/(1+t^2)\), \(0\le t\le1,\ -1\le z\le1\), each hemisphere with measure \(8t^2\,dt\,dz/[\pi(1+t^2)^3]\). The polynomial degree \(d\) shared across rows can include padding; then \(p_j=N_j(t,z)/(1+t^2)^d\) for real polynomials \(N_j\). Set
\[
 V(t)=(1+t^2)^{-d-3}e^{H(x(t)-1)},\qquad
 M_j=\frac8\pi\sum_{\pm}\int t^2N_j(t,z)V(t)\,dt\,dz .
\]
This formula is the original unnormalized one-copy integral. Normalizing by a common independently certified positive \(Z(H)\) is allowed; multiplying two noisy estimates from the **same** copy is not.

## Deterministic control, stochastic remainder

Partition both charts into rational rectangles \(C=[a,b]\times[e,f]\). On each choose rational polynomial \(T_C(t)\) with validated \(\sup_C|V-T_C|\le\delta_C\). Let \(m_C=\int_C t^2\,dt\,dz=(b^3-a^3)(f-e)/3\). Integrate all polynomial terms \(N_j T_C\) against \(t^2\,dt\,dz\) exactly in the rational case (or keep outer arithmetic enclosures). Choose cell with any exact positive probability \(\pi_C\) whenever \(\delta_C N_j\) may be nonzero; in that cell sample \(t=\sqrt[3]{a^3+(b^3-a^3)U}\), \(z=e+(f-e)U'\) with independent uniforms. This has exact conditional density \(t^2/m_C\). Then
\[
 Y_j=\frac8\pi\left[\sum_C\int_C t^2 N_j T_C
             + \frac{m_C}{\pi_C} N_j(t,z)(V(t)-T_C(t))\right]
\]
is unbiased. The weighting is of the full raw signed tape, not of its sign nor of approximate absolute reference. For one prescribed direction \(a\), an outward Bernstein bound \(B_{C,a}\ge\sup_C |a\cdot N|\) gives
\[
 \operatorname{Var}(a\cdot Y)\le \frac{64}{\pi^2}\sum_C
 \frac{m_C^2}{\pi_C} B_{C,a}^2\delta_C^2 .
\]
Here the true centered variance subtracts the squared integral of the residual; this bound never assumes it to be large. The best allocation for this bound is \(\pi_C\propto m_C B_{C,a}\delta_C\) (Cauchy–Schwarz, with zero terms ignored); dedicating an \(\epsilon>0\) fraction to a defensive full-envelope allocation increases this bound by at most \(1/(1-\epsilon)\) and keeps all coordinates unbiased. For joint directions, bound \(\sup_C |a\cdot N|\) using the maximum over joint Bernstein coefficient vectors, not the sum of six separate coefficient suprema. Alternatively an outer ellipsoid on the coefficient vectors yields a common PSD second-moment bound for the vector residual. A threshold computed with the independent-copy reader is then meaningful: independent copies of \(Y\) have the original mean products and can use the exact first/second-order U-statistic variance decomposition. Never insert the conditional covariance as an original source term.

## Tilt certificate with controlled local high order

Write \(c=(a+b)/2\), \(h=(b-a)/2\). The complex extension \(V(\zeta)\) is analytic in \(|\zeta-c|\le1/4\). There, \(|\zeta|\le5/4\) and \(|1+\zeta^2|\ge(3/4)^2=9/16\). Thus \(|x'(\zeta)|<16\), \(|(1+\zeta^2)'/(1+\zeta^2)|<5\). Set \(R=[32(H+d+3)]^{-1}\). Integrating the logarithmic derivative radially gives \(|V(\zeta)/V(c)|\le e^{1/2}<2\) at radius \(R\). When \(h<R\) the degree-\(k\) Taylor tail is at most
\[
 2V(c)\frac{(h/R)^{k+1}}{1-h/R}.
\]
The Taylor coefficients are \(V(c)\) times rational functions of \(c,H\) for integer \(d\); compute them from the logarithmic derivative or formal series and round to rational values with directed errors \(e_\ell\). Add \(\sum_{\ell\le k} e_\ell h^\ell\) to the tail bound. Exact exponent and square/cube-root operations are mathematical primitives, or randomized procedures using progressive directed comparison; finite deterministic rounding of the final residual does not by itself promise exact unbiasedness.

For fixed exterior and fixed \(H,d\), uniform \(h\to0\) with stable range envelopes gives a variance bound \(O(h^{2k+2})\) when coefficient rounding is at the same accuracy and the cells are sampled in proportion to \(m_C\) up to a fixed positive floor. This is a higher-order variance bound on the **integral**, not improved single-link acceptance. The constants and actual relative variance near a vanishing Ward signal must still be measured. The same mechanism can be applied to each orbit numerator before summing, because integration and rational control are linear. On a tilted axial orbit \(h_y y\ne0\), preserve both true pair weights, not a simple even projection. For direct computability replace \(V(t)\) by \(V_\pm(t,z)=\exp[H(x(t)-1)\pm h_y y(t,z)](1+t^2)^{-d-3}\) and use the bivariate Taylor polynomial about the rectangle midpoint. On the polydisc of radius \(\mathcal R=[64(H+|h_y|+d+3)]^{-1}\) the same denominator bound applies; \(|\partial_t y|<21\) and \(|\partial_z y|<5\) using \(|t|,|z|\le5/4\). Integrating the two logarithmic derivatives along the straight line gives \(|V_\pm(\zeta,\omega)/V_\pm(c_t,c_z)|<2\). Cauchy's bound by total degree then gives tail
\[
 2 V_\pm(c_t,c_z)\,\rho^{k+1}
           \frac{(k+2)-(k+1)\rho}{(1-\rho)^2},
 \qquad \rho=\max(h_t,h_z)/\mathcal R<1,
\]
plus the directed coefficient-rounding error. The signed sum of the two orbit controls and the residual remain exact for the original orbit integral. For nonaxial exteriors the two-coordinate polynomial premise fails; use full sphere coefficients and a certified partition or use orbit averages with the actual higher-dimensional target. No ambient mixing, native sign, or score follows.

The exact replay checks the rational cell moment identities, exact target under a polynomial radial comparator, deterministic removal of deliberately large odd rows, and a case where coupling both physical histories to the same sampled residual gives the wrong product. Synthetic tests are not the native Ward sign.
