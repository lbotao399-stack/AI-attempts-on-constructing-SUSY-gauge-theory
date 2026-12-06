# Ward: uniform two-link physical finite difference through mesoscopic separation

Keep the original two parallel mirrored spatial links x,y with disjoint touched plaquettes on the finite identity AP exterior, one common direction \(\mu\), separation vector \(r=R e_\nu\), fixed regular near-identity chart. All estimates are uniform for \(1\ll R\le N/4\), modulo the displayed scale factors. The expectation is the original normalized positive **two-link** Wilson–Haar/collar/Pfaffian chart law at the original mass used for that chart (zero or \(O(N^{-1})\)), not a product of isolated laws. We use a four-endpoint observable, distinct from the unmodified compensated tangent; this distinction is essential.

Write \(S_{0,m}=D_{0,m}^{-1}\), \(\Delta_m(u,v)=(1-m)[D(u,v)-D_0]\), and \(T_m=\Delta_m(I+S_{0,m}\Delta_m)^{-1}\), with \(D_m=D+m(1-D)\). The actual contact-subtracted variation is \(\dot F_m=-S_{U,m}\dot D S_{U,m}\), so dividing \(\dot T_m\) by \(1-m\) strips exactly the original free pair. Define the literal four-endpoint contrast
\[
 C_m(u,v)=\frac{T_m(u,v)-T_m(u,0)-T_m(0,v)+T_m(0,0)}{1-m}.
\]
Each endpoint is truly admitted; all four are evaluated at the same chart coordinates and the same AP cutoff and mass. Let \(J_m^{\rm mix}\) be the joint exterior constant contraction of \(X C_m\), where \(u=(a+b)/\sqrt{2}, v=(b-a)/\sqrt{2}\) and \(X=a\cdot\partial_a\) is the existing compensation. The expectation of its square retains the actual two-link measure, including its gauge/Pf correlations.

**All mixed Taylor orders retain a bridge.** On the two-dimensional parameter boxes use the exact mixed Wilson-sign resolvent difference at four physical endpoints. All mixed terms contain a gapped Wilson resolvent joining fixed-rank link insertions; its norm between these anchors is \(O(e^{-cR})\). Gapped resolvent powers and finite derivatives preserve the bound after weakening the exponential once. Consequently the exact two-link \(\Delta_m\) differs from the sum of exact isolated link perturbations by \(O_{\rm anchored}(|u||v|e^{-cR})\), with uniformly small analytic factors on a common complex neighborhood of the small chart (stability of the gapped imaginary-axis resolvents under a small complex coefficient perturbation). Use a sum of two fixed exponential anchor weights. In this norm the free AP covariance is uniformly bounded, and between different anchors its operator norm is \(O(R^{-3})\). The anchored Neumann series for \(T_m\) converges uniformly. Terms involving the sign nonadditivity retain the exponential bridge; among remaining additive words the pure-x and pure-y words cancel in the displayed four-endpoint contrast. Every retained mixed word contains at least one \(W_x S_{0,m} W_y\) or its reverse. Choosing a slightly smaller analytic box gives a uniform \(O(R^{-3})\) bound on every specified finite-order derivative of the fixed contrast, in particular on all derivatives entering the Taylor remainder and the Laplace expansion. A different proof is to factor out the first mixed bridge in the absolutely convergent Neumann sum; combinatorial differentiation only costs a fixed polynomial in word length.

**Finite-mass and AP reference comparison.** Between the two anchors the massive AP free kernel differs from the infinite massless one by
\[
 O(|m|R^{-2}+N^{-3}),\qquad |m|\lesssim 1/N .
\]
Indeed the free normalized overlap dispersion has the unique order-one massless zero. On momentum shells \(\rho\gtrsim N^{-1}\), the literal resolvent identity gives derivative symbol bounds \(C_k |m|\rho^{-2-k}\) for the difference (at real m, \(|D_m|^2=m^2+(1-m^2)|D_0|^2\)). Dyadic Fourier/image summation gives \(C|m|R^{-2}\): each shell costs \(C_L|m|\rho^2(1+\rho R)^{-L}\), with AP signed images producing at most \(C|m|N^{-2}\). The finite set of transition shells at the AP minimum have the same latter bound; shells below the first momentum give no AP sample. The independent massless image error is \(O(N^{-3})\). Exponentially anchored convolution with the fixed link derivatives preserves these bounds. The finite-volume gapped sign derivative itself differs from the infinite endpoint vertex exponentially, without using a massless free inverse norm.

The mixed quadratic term of \(J_m^{\rm mix}\) is thus the two Born orderings calculated at 23:12, including the original exact mixed sign term, with leading matrix
\[
 -\frac{\gamma_\mu\gamma_\nu\gamma_\mu\otimes {\rm ad}(a\times b)}
        {4\pi^2 M R^3}.
\]
Here a,b are the original compensated coordinates and \(X(a\times b)=a\times b\). The error in this bilinear is \(O(R^{-4}+|m|R^{-2}+N^{-3})\,|(a,b)|^2\). The cubic and higher remainder, in contrast to the unsubtracted mark, is \(O(R^{-3}|(a,b)|^3)\) with the same bound on the needed higher jet coefficients. There are no linear or pure-link contributions at all before applying X; X preserves total degree.

Choose the same real readout \(\ell\) as in the 23:12 pair, normalized to pick the third color of \(\gamma_\mu\gamma_\nu\gamma_\mu\). The unchanged two-link Wilson Hessian is \((3/2)I_6\). The symmetric chart and uniformly smooth positive Pfaffian factor give the usual centered Gaussian polynomial leading expectations with a cutoff-uniform \(O(\beta^{-1})\) relative correction for a degree-four moment. The degree-five contribution from the product of the exact quadratic and cubic jet integrates to \(O(\beta^{-3})\), by odd parity of the leading Gaussian; degree six and above cost \(O(\beta^{-3})\) by absolute moments and bounded derivatives. Apply this to \(R^3 \ell J_m^{\rm mix}\), whose Taylor coefficients are uniformly bounded by the mixed bridge argument. Thus
\[
 \mathbb E_{\mathrm{true}}\big[(\ell J_m^{\rm mix})^2\big]
 =\frac{1}{18\pi^4M^2\,\beta^2 R^6}
   \left[1+O\!\left(R^{-1}+|m|R+(R/N)^3+\beta^{-1}\right)\right].
\]
The leading Wick factor \(2(3/2)^{-2}\) is unchanged. Consequently this actual mixed endpoint contrast has a nonzero native same-history paired signal throughout \(1\ll R\ll N\) with \(|m|\lesssim N^{-1}\) and \(\beta=4\log N\), not only \(R\ll\beta^{1/6}\). The contrast precisely isolates the bridge interaction and may be a useful benchmark for multiscale subtraction; the original unrestricted Ward row has not been shown to admit this subtraction. No ambient/canonical score claim.
