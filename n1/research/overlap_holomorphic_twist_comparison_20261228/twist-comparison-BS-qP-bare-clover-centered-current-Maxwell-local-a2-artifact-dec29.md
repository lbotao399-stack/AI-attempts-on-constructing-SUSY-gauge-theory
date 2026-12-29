# Wilson/clover bare centered current Maxwell source: exact Fourier multiplier and local a² artifact

A concrete original-regulator style source diagnostic, not the selected all-age physical current. Take the literal centered linear clover at sites, bond-centered gauge potential, centered finite shell derivative and flat Wilson Feynman covariance on the infinite free lattice. Fix its overall current and Lie-generator units to the leading canonical continuum Maxwell source, so the following multiplier is normalized to leading local \(\gamma_\kappa X\). Actual occupied spin propagation, stationary renormalized gauge symbols, marked current improvement/contact coefficients and complete proper receivers are not replaced by these bare ones. This fixture identifies a term that any actual source comparison must either control or subtract in its true same-source way.

## 1. Exact free lattice source

In physical momentum \(p\) set \(\hat p_\mu=2\sin(ap_\mu/2)/a,\ c_\mu=\cos(ap_\mu/2),\ d_\mu=\sin(ap_\mu)/a=c_\mu\hat p_\mu\). For the centered clover, based at a site, the positive-link potential is Fourier phased at its bond midpoint. The linear curvature is
\[
 F_{\mu\nu}(p)=i c_\mu c_\nu(\hat p_\mu A_\nu-\hat p_\nu A_\mu).
\]
This follows directly from the four quadrant loop average: the midpoint phases of the four plaquettes in a plane average to \(c_\mu c_\nu\). The centered exterior derivative \(i d_\alpha\) satisfies exact three-index Bianchi on these clovers since the antisymmetrized expression has common \(c_\alpha c_\mu c_\nu\) and \(\hat p_\alpha\hat p_\mu\) is symmetric. The free Wilson Feynman covariance is proportional to \(\delta_{\nu\kappa}/\hat p^2\), with its proportionality canceled in the leading-current normalization. With \(\Gamma^{F}=\sum_{\mu,\nu} F_{\mu\nu}\gamma_\mu\gamma_\nu\), its linear contraction into a gauge index \(\kappa\) gives, up to this same global factor, \(c_\kappa((\gamma\cdot d)\gamma_\kappa-d_\kappa)/\hat p^2\). The gamma order is the literal \(\Gamma^F\gamma_\mu X\) of the ordinary current spectator calculation.

Use \(D_c=\sum_\mu\gamma_\mu\nabla^c_\mu\), \(\nabla_\mu^c f(x)=[f(x+ae_\mu)-f(x-ae_\mu)]/(2a)\), and \(K=-\Delta_{\rm mid}\) with \(\Delta_{\rm mid}\) the nearest-neighbor Laplacian. The literal fixed shell source is
\[
 Y=\sum_\mu \gamma_\mu(\nabla_\mu^c f) X,\qquad
 M_\kappa Y=c_\kappa(D_c\gamma_\kappa-\nabla_\kappa^c) K^{-1}Y .
\]
Here \(c_\kappa\) represents the site-to-bond midpoint average; the operator is normalized so \(M_\kappa D(fX)\) tends to \(\gamma_\kappa fX\) modulo a true gradient. In a full ordinary current formula restore the original overall sign/factor; we quote only this common normalized relative correction. The centered product has no exact ordinary Leibniz rule. It is incorrect to silently replace \(Y\) by \(D_c(fX)\).

## 2. The \(D_c(fX)\) piece and the true lattice gradient

The Clifford identity gives \((D_c\gamma_\kappa-\nabla_\kappa^c)D_c=\nabla_\kappa^c D_c-\gamma_\kappa\Delta_c\), with \(\Delta_c=\sum(\nabla^c_\mu)^2\). Thus the normalized momentum multiplier on \(fX\) in this piece is exactly
\[
 c_\kappa{\sum_\mu \hat p_\mu^2 c_\mu^2\over\hat p^2}\gamma_\kappa
 - {\hat p_\kappa c_\kappa^2\over\hat p^2}(\gamma\cdot d).
\]
The second term is NOT simply a gauge-gradient variation: the actual linear lattice gradient has symbol \(i\hat p_\kappa\), not \(i\hat p_\kappa c_\kappa^2\). Split off the true gradient and retain the residual. On fixed smooth compact profiles, Taylor expansion with the nearest-neighbor resolvent gives modulo the true gradient
\[
 M_\kappa D_c(fX)=\gamma_\kappa fX+
 a^2\left\{ {\gamma_\kappa\over8}\partial_\kappa^2(fX)
 +{\gamma_\kappa\over4}\sum_\mu\partial_\mu^4 \Delta^{-1}(fX)
 -{1\over4}\partial_\kappa^3(\gamma\cdot\partial)\Delta^{-1}(fX)
 \right\}+O(a^4).
\]
The expansion uses \(c_\kappa=1+(a^2/8)\partial_\kappa^2+\cdots\), \(\Delta_c=\Delta+(a^2/3)\sum\partial_\mu^4+\cdots\), \(\Delta_{\rm mid}=\Delta+(a^2/12)\sum\partial_\mu^4+\cdots\), and \(c_\kappa^2-1=(a^2/4)\partial_\kappa^2+\cdots\). In the fixed smooth compact source, Fourier Taylor remainders below a fixed fraction of the Brillouin boundary are integrable (the resolvent pole is at most order2 in four dimensions), while the large momentum/alias part has arbitrary Schwartz decay. This gives the stated fixed-source local remainder after every fixed number of continuum derivatives, not a UV loop estimate with a varying high detector.

Take \(X_2(x)=\tfrac12(p\cdot x)^2 X_0\), \(p^2=0,\ (\gamma\cdot p)X_0=0\), and f radial compact identically one near the root 0. In this region
\[
 \Delta^{-1}(fX_2)= {|x|^2 X_2\over16}+C X_2
\]
for a radial boundary constant C, by the harmonic radial Poisson equation and regularity. Consequently
\(\sum_\mu\partial_\mu^4(|x|^2 X_2/16)=3p^2X_0/4=0\), and
\[
 \partial_\kappa^3\partial_\nu(|x|^2 X_2/16)
 ={3\over8}(p_\kappa p_\nu+\delta_{\kappa\nu}p_\kappa^2)X_0.
\]
The Weyl relation kills the first gamma contraction. The local residual of this piece at the root is \(a^2(1/8-3/32)\gamma_\kappa p_\kappa^2 X_0=a^2\gamma_\kappa p_\kappa^2 X_0/32\).

## 3. Literal centered shell product correction

The exact centered product rule is
\(\nabla^c_\mu(fX)=(A_\mu X)\nabla_\mu^c f+(A_\mu f)\nabla_\mu^c X\) with \(A_\mu\) the two-site symmetric average. Since X is a degree-two polynomial, \(\nabla^c_\mu X=\partial_\mu X\) exactly and the ordinary free Weyl relation is also the centered one. Thus
\[
 Y=D_c(fX)+R,\qquad R=-{a^2\over2}\sum_\mu\gamma_\mu
 \partial_\mu[(\partial_\mu f)(\partial_\mu X)]+O(a^4)
\]
in the fixed smooth compact shell. The remainder is in the usual fixed finite smooth seminorms, since \(A_\mu X-X=(a^2/2)\partial_\mu^2 X\) exactly.

For \(X=X_2\), compute \(\partial_\alpha\Delta^{-1}R(0)\) directly using \(\Delta^{-1}=-G*\), \(G(x)=1/(4\pi^2|x|^2)\), and integrate by parts on the actual fixed f derivative support. The radial integral is \(\int_0^\infty f'(r)dr=-1\); the sphere averages are
\[
 \delta_{\alpha\mu}\langle n_\mu(p\cdot n)\rangle
 -4\langle n_\alpha n_\mu^2(p\cdot n)\rangle
 =-p_\alpha/6-\delta_{\alpha\mu}p_\mu/12 .
\]
Including the \(2\pi^2\) sphere area and kinetic normalization,
\[
 \partial_\alpha\Delta^{-1}R(0)
 =-a^2\left[{p_\alpha(\gamma\cdot p)\over12}
 +{\gamma_\alpha p_\alpha^2\over24}\right]X_0+O(a^4).
\]
The first term is zero by free Weyl. Use \(M_\kappa R=-(D\gamma_\kappa-\partial_\kappa)\Delta^{-1}R+O(a^4)\), since \(K^{-1}\) tends to \(-\Delta^{-1}\). The Clifford identity \(\sum_\alpha p_\alpha^2\gamma_\alpha\gamma_\kappa\gamma_\alpha=(2p_\kappa^2-p^2)\gamma_\kappa\) gives local \(+a^2\gamma_\kappa p_\kappa^2 X_0/24\). Thus the combined literal normalized source at the root, modulo the true midpoint gradient, has
\[
 \boxed{ a^2\left({1\over32}+{1\over24}\right)\gamma_\kappa p_\kappa^2 X_0
 ={7a^2\over96}\gamma_\kappa p_\kappa^2 X_0 }
\]
for this harmonic degree-two jet, no summation on \(\kappa\). The checker verifies the polynomial derivative identities, sphere constants, gamma algebra and actual selected \(p_n,p_m\) Weyl directions. None of these coefficients is fitted.

## 4. Why this matters for the actual source comparison

The local artifact is of order \(a^2\) and reduces the exterior degree-two jet to a constant. In a high marked qP coefficient it can multiply a quadratically UV-divergent lower-jet primitive; fixed smooth low-field convergence cannot decide the resulting finite term. Conversely the actual complete same-source proper Taylor normalization may subtract that lower-jet response, and thereby eliminate its feed. To prove either conclusion, one must use the actual original linear clover/current/profile, true source derivative and gauge Ward restoration (including the removed midpoint gradient), then the real lower/upper block of the full marked physical Gram and relative-anchor response. The actual selected retained operators need not equal this bare Wilson/clover fixture, and their O(a²) pieces cannot be inferred from the continuum kinetic normalization alone. This is a definite microscopic regulator-source difference, not a physical qP coefficient, not the regulator-independent completion of the preceding auxiliary heat ledger, and not a Q2 matching claim.
