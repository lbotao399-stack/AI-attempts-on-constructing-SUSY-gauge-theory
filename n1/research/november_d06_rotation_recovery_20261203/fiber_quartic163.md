# R163 — curvature of the compact link keeps a measurable quartic signature on an actual dense heat-bath fiber

D06 Issue #300 / evidence PR #303, original Wilson–Majorana, Renko6626, native Dot neutral_dual163. Exact branch 3fc82f91f059173cc1fcc51cd60450feedb2cc88 and frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Companion fixed-coordinate jet of refined R134 representative μ_*; original R154 mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c; R162 shared_tree_masks162.md f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0; R161 thermal_strip_haar161.md 848aaf6609341d39c1dfa37cbdbad0c9c192b6f9. Same even equal all-AP homogeneous strict inner strip and β=4 log N. No signed conditional probability is used.

**Claim.** Fix any no-shared-plaquette mask S, |S|=J, and any strong held exterior Y (all actual Wilson staples satisfy 3/8≤|B_e|≤6). Adopt staple-centered quaternion geodesic coordinates \(X_e=\sqrt{\kappa_e}\theta_e n_e,\ \kappa_e=\beta|B_e|\), with \(U_e b_e^{-1}=\cos\theta_e+\sin\theta_e\,n_e,\ b_e=B_e/|B_e|\); the same formulas hold in the inverse convention. For the exact compact μ_* mask conditional, the law of the vector \(X\) has total variation at least \(1-C\beta^2/J\) from **every** product Gaussian law on these same coordinates, allowing arbitrary link-by-link means and covariances. The bound also holds in μ_c-exterior probability up to an additional superpolynomial loss. At the identically flat held exterior of the shared tree chart, these are the Maxwell editable linear coordinates up to a fixed rescaling, so no uniform whole-fiber TV comparison in that chart for μ_* is possible, even after moment refitting.

## 1. Fourth term survives actual determinant coupling

First freeze all the other editable links as well. R154 gives exact conditional log density \(\kappa_e\cos\theta + F_*(U)\) relative to Haar. The Haar Jacobian in the three angle coordinates is, apart from a constant, \((\sin\theta/\theta)^2\); write \(x=\sqrt\kappa\,\theta n\). By the companion actual jet, the local determinant shift from the mode b_e is
\[
 \frac{g\cdot x}{\sqrt\kappa}+\frac{x^T Hx}{2\kappa}
       +O\!\left((1+\log\beta)^2 |x|^3\kappa^{-3/2}\right),
 \quad |g|\le C,\quad \|H\|\le C(1+\log\beta).
\]
The gauge staple and tangent frame are fixed in a conditional expectation. Uniform angles on the scale \(|x|\le\kappa^{1/30}\) therefore give, after factoring \(e^{-|x|^2/2}\),
\[
 1+\kappa^{-1/2}g\cdot x+
 \kappa^{-1}\left[\tfrac12 x^T H x+\tfrac12(g\cdot x)^2+\tfrac1{24}|x|^4-\tfrac13|x|^2\right],
 \tag{1}
\]
with integrated L¹ remainder \(O(\kappa^{-3/2}(1+\log\beta)^2)\). Indeed \(\cos\theta=1-\theta^2/2+\theta^4/24+O(\theta^6)\), \(2\log(\sin\theta/\theta)=-\theta^2/3+O(\theta^4)\). On the displayed scale all exponent corrections are o(1), so the exponential remainder is bounded by the stated small factors times a fixed polynomial in \(|x|\) and its Gaussian integrals are fixed. Outside that scale the exact conditional has mass \(O(\exp(-c\kappa^{1/15}))\): the vMF weight uses \(1-\cos\theta\gtrsim\theta^2\) for \(0\le\theta\le\pi\), its relative mass normalization is \(\gtrsim\kappa^{-3/2}\), and the determinant single-link oscillation is uniformly bounded. The corresponding Gaussian and any polynomial correction tails are just as negligible. The same L¹ remainder thus holds for every bounded multiplier of (1) and for the normalization.

For a fixed unit first tangent axis, use \(e^{itx_1}\) at t=1,2. The Gaussian tilting moments are obtained by replacing Z by Z+it e_1 in the polynomials, with factor \(e^{-t^2/2}\); all coefficients are finite. In dimension d, \(E|Z+it e_1|_{\mathrm{bilinear}}^4=d(d+2)-2(d+2)t^2+t^4\) follows by expanding \(Z\cdot Z+2itZ_1-t^2\), not by taking a complex absolute value. Dividing by the true normalizer in (1) yields
\[
 e^{-t^2/2}\left[1+\frac{it g_1}{\sqrt\kappa}
 +\frac{-(H_{11}+g_1^2)t^2/2-t^2/12+t^4/24}{\kappa}\right]
 + O\!\left(\beta^{-3/2}(1+\log\beta)^2\right). \tag{2}
\]
Now average (2) over the true marginal of the other editable links conditional on Y. The expectations of the coefficients vary, but the Wilson quartic term does not. Taking the real part of the analytic log near 1 (equivalently log modulus) squares the imaginary linear term and changes only the t² coefficient. Consequently the genuine marginal characteristic function \(\phi_e(t)\) obeys
\[
 \log|\phi_e(2)|-4\log|\phi_e(1)|
 =\frac{1}{2\kappa_e}+O\!\left(\beta^{-3/2}(1+\log\beta)^2\right). \tag{3}
\]
No independence of μ_* editable links is assumed. A Gaussian has identically zero on the left. At t=1,2 the actual moduli are bounded uniformly below by (2). If a Gaussian has either modulus below half that lower bound, the corresponding difference in complex characteristic function is bounded below by a constant. Otherwise log modulus is Lipschitz on their bounded-away-from-zero modulus intervals, so (3) forces a ≥c/β complex difference in at least one of those two characteristics. Either its real or imaginary part yields a single-link cosine or sine witness bounded by 1. Choose its sign so that the expectation under μ_* exceeds the proposed Gaussian marginal by ≥c/β.

## 2. Actual fiber gap amplifies the single-link test

Let \(\mathcal S(X)=\sum_{e\in S} f_e(X_e)\) be the signed witnesses, selected deterministically given the two laws and exterior. The full μ_* conditional has gap ≥cβ by the R154 integrated Bochner proof for its actual fermion tilt. On the link sphere the principal log map gradient is bounded by \(C(1+\theta/\sin\theta)\) off the antipode; the squared derivative of the witness is thus \(C\kappa(1+\theta^2/\sin^2\theta)\). For θ≤π/2 this costs Cκ, and for θ≥π/2 the factor \(\sin^{-2}\theta\) cancels the Haar radial weight and is multiplied by the exponentially small vMF sector, with again bounded determinant tilt. Smoothly cut out an antipodal ball of radius ε and send ε→0 at fixed β: the derivative of its cutoff costs O(ε) in squared Dirichlet norm, since shell Haar volume is O(ε³). This puts the witness in the R154 form domain and proves \(\operatorname{Var}_{\mu_*}(\mathcal S\mid Y)\le CJ\). Under any product Gaussian, independence and boundedness give Var ≤J. The means differ by ≥c J/β. Threshold halfway between them; Chebyshev for both laws gives TV ≥1−Cβ²/J.

This theorem concerns the new same-law positive representative, not asserted pointwise for the old clipped μ_c: integrated total variation gives \(\int d_{\rm TV}(\mu_c(\cdot|Y),\mu_*(\cdot|Y))\,d\mu_{c,Y}\le2d_{\rm TV}(\mu_c,\mu_*)=\mathrm{sp}\), using common disintegration and the marginal TV triangle. Markov's inequality gives a superpolynomial conditional error outside a set of superpolynomial μ_c-exterior probability. Intersect with the R154 strong exterior event, whose own failure probability is O(N^-547/32)+sp, so the uniform product-Gaussian separation applies on that intersection. With flat held links in the common tree chart, all actual b_e=I, and Maxwell active Gaussian link innovations are independent because their d-columns are orthogonal for a no-shared-plaquette mask. That canonical pointwise example is for μ_* only. At general nonflat Y, the nonlinear passage of free shared-tree logs to staple-centered relative logs need not preserve Gaussianity. No no-go for nonlinear transport, energy-only comparisons, physical angular source rotation, or D06.

