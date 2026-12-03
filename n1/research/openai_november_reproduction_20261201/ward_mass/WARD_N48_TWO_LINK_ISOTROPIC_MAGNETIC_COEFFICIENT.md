# Certified full angular coefficient for two N=48 magnetic links

Evaluate the two leading terms in the [two-link angular expansion](WARD_TWO_LINK_FULL_ANGULAR_LEADING_TERMS.md) on the original flat exterior with two localized same-oriented spatial links, at \(N=48,m=-1/2,t=16\), and both complete linear magnetic clovers based at the transverse corner \(e_2\). This is a full Haar angular average at small positive radial coordinates, not the complete Ward row or the integral over the exterior. Common clover normalization factors are kept outside the numbers below.

For a spatial momentum \(p_i=2\pi k_i/48\), put \(B=\frac12+\sum_i(1-\cos p_i)\), \(S^2=\sum_i\sin^2 p_i\), \(h=(B^2+1+S^2)/(2B)\), \(s_h=\sqrt{(h-1)(h+1)}\), and \(\rho=(h+s_h)^{-1}\). Let
\[
 g_\ell=\frac{\rho^\ell-\rho^{48-\ell}}{2B s_h(1+\rho^{48})}.
\]
In the pinned free numerator convention, the Fourier sum \(G_{16}(r)\) has scalar, temporal gamma and spatial gamma coefficients
\[
48^{-3}\sum_p\left\{\cos(p\cdot r)
\left[B g_{16}-\frac{g_{15}+g_{17}}2+\gamma_0\frac{g_{15}-g_{17}}2\right]
 +\sum_i\gamma_i\sin p_i\sin(p\cdot r)g_{16}\right\}.
\]
The negative clock \(G_{-16}\) reverses just the temporal gamma coefficient. This implements both AP images.

For endpoints \(u,w\in\{0,1\}\) let \(v=1-u,z=1-w\) and \(V_0=-I+\gamma_1,V_1=I+\gamma_1\) from the two Wilson vertices after extracting the real adjoint linear generator. The noncollinear coefficient \(C\) is the \(\gamma_0\) coefficient of
\[
 \sum_{u,w} G_{16}(e_2-u e_1)V_u G_{-16}((v-w)e_1)V_w G_{16}(z e_1-e_2).
\]
With \(A_1=[I]G_{16}(e_1)\), \(C_1=[\gamma_1]G_{16}(e_1)\), \(B_0=[\gamma_0]G_{16}(0)\), the Pfaffian mixed-times-free coefficient is \(P=16[(A_1-C_1)^2+B_0^2]B_0\). The extra factor four relative to the Cartan angle derivative converts two adjoint angles to the quaternion-vector expansions.

Outward interval computation over all \(48^3\) spatial momenta gives
\[
5.75577161\,10^{-22}<C<5.75577165\,10^{-22},\qquad
1.83039862\,10^{-21}<P<1.83039864\,10^{-21}.
\]
The replay used a rigorous \(\pi\) bracket, range-reduced trigonometric Taylor through order index 24 with remainder enclosed at \(10^{-33}\), outward primitive arithmetic widening and square-root cross-checks. An independent floating point replay of the displayed Clifford products gave \(C=5.75577162757167\,10^{-22}\), \(P=1.830398627089174\,10^{-21}\). Thus the isotropic leading coefficient \((P+2C)/3\) is strictly larger than \(9.93\,10^{-22}\). The sign is in the stated temporal gamma convention, before common curvature prefactors.

For a strictly positive-radius implication, combine this with the bivariate remainder bound in the angular expansion. With \(\rho_0=1/8\) the complex radius there and \(C_{\rm mark}\) the normalized source norm product, the error divided by \(r_1^2r_2^2\) is at most \(4M \max_i r_i^2/\rho_0^6\) when \(r_i\le\rho_0/2\). The displayed bound for \(M\) makes this coefficient at most \(6.50\,10^9 C_{\rm mark}\max_i r_i^2\). In these conventions \(0<r_i\le10^{-17}/\max(1,\sqrt{C_{\rm mark}})\) is one conservative explicit region with the same sign. The two local Wilson radial weights on the frozen flat exterior are positive and even and can be integrated over that range. This certifies a restricted native linear magnetic integral. No sign for the electric, cubic, density or contact companion terms, broad radii, unrestricted exterior or complete physical Ward observable is implied.
