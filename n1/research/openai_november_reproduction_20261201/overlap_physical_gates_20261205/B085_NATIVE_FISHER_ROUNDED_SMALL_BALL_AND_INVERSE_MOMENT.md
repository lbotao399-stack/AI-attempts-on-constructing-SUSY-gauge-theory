# Matched-scale small-ball to inverse-square criterion with a true soft density factor

This extends B085_NATIVE_SEAM_SPECTRAL_COORDINATE_FISHER_TEST.md on the same native Haar-disintegrated arc. It is a conditional lemma; do not substitute an artificial reference law or infer a retained zero factor from a divided propagator.

Assume the actual density used by the susceptibility has the verified factor \(w=(f^2+\delta^2)^k h\), for a real differentiable native low coordinate \(f\), \(k\ge1\), a positive spectator \(h\), and an actual physical rounding scale \(0\le\delta\le s\) (zero allowed). Fix a real compactly supported smooth probe \(g\). For \(0<t\le s\), define \(\Phi_t(x)=\int_0^x(z^2+\delta^2)^k{\bf1}_{|z|\le t}\,dz\). The same cutoff-boundary integration by parts gives
\[
 |\mathbb E_w[g f' {\bf1}_{|f|\le t}]|
   \le \frac{Z_h}{Z_w}\sqrt{I_h}\, t(t^2+\delta^2)^k,\qquad
 I_h=\mathbb E_h |g'+g(\log h)'|^2 .
\]
The exact primitive, or \(\delta=0\) factor \(t^{2k+1}/(2k+1)\), may sharpen this. Piecewise smooth primitives are sufficient by approximation and do not require regular level sets.

Suppose \(g f'\ge c>0\) on the entire soft interval preimage \(\{|f|\le s\}\). More generally, on a verified subset use the exact negative-slope correction from the primitive bound and account for the omitted set separately. It is enough to establish on the true spectator
\[
 \mathbb E_h f^2\ge c_0 s^2,\qquad \sqrt{I_h}/c\le C/s.
\]
These are separate from the factorization. Jensen gives \(Z_w/Z_h\ge(\mathbb E_h f^2+\delta^2)^k\), hence
\[
 \mathbb P_w(|f|\le t)
   \le C' \frac{t}{s}\left(\frac{t^2+\delta^2}{s^2}\right)^k .
\]
For \(0\le\delta\le s\) this yields the desired uniform bound \(\mathbb E_w[(f^2+\delta^2)^{-1}]\le C''s^{-2}\). In fact retain \((s^2+\delta^2)^{-1}\) outside and integrate \(\int_0^s 2t(t^2+\delta^2)^{-2}\mathbb P_w(|f|<t)\,dt\) inside. At \(k=1\) the remaining integrand is \(O(t^2/(t^2+\delta^2))\), giving a bound uniform even at zero; larger powers only help since \(t^2+\delta^2\le2s^2\). The layer-cake formula also shows why an unfactored \(k=0\) bound is not enough. Bad-slope and bad-occupation terms must be integrated in the same layer-cake measure; with \(\delta>0\), a coarse independent sufficient condition for an omitted event is probability \(O((\delta/s)^2)\).

At \(s^2\asymp\tau/V\), this is exactly the inverse-square normalization needed for a matched single-coordinate terminal missed-mode model. It may bridge the existing native spectator second-moment diagnostic to a useful inverse moment only if the actual top density really retains the soft factor and a true spectral derivative/local reduction fits this \(f\). An arbitrary determinant weight may cancel the factor; a matrix velocity may not define a monotone scalar branch, especially under the reflected multislice symmetry. No true ambient factor, adverse slope, occupation, or score gate is asserted.
