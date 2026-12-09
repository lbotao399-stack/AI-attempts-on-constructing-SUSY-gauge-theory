# D05: open-box lower bound for the actual separated neutral source

Use the original AP adjoint half-overlap, strict gauge collar, \(N=32\cdot3^j\), \(\beta=3\log N/\pi^2\), \(V=N^4\). Fix the original separated opposite-Weyl profiles \(f_*,g_*\) with a nonzero flat continuum cross-inverse pairing; \(c_1\) is their full raw coefficient and \(Z_g\) is the original pure-gauge integral. No replacement with the homogeneous susceptibility is made.

## Transfer the neutral coefficient, not only the vacuum Pfaffian

On the flat field, take a smooth input and output supported on subregions where \(g_*,f_*\) are positive and the continuum cross pairing is not zero. Lattice consistency \(2N D_{\rm free}J_N\psi=J_ND_{\rm cont}\psi+o(1)\) on the smooth inverse of the input, and the AP free gap \(c/N\), show the corresponding matrix element of the compressed \(D_{\rm free}^{-1}\) is at least \(cN\) in modulus. The contact identity does not contribute to the opposite-Weyl block. The true separated coefficient is the positive squared Hilbert–Schmidt pairing times \(p_{\rm free}/2\), hence its flat value \(a(0)\) is at least \(cN^2p_{\rm free}\).

Use the [joined open-box law](../../overlap_adjoint_20261205/open_box_pressure.md) and [its native radial proof](../../overlap_adjoint_20261205/massless_relative_pressure.md), centered at the flat field. In box gauges the real logarithm arrays in the joined domain obey sup norm \(O(d)\), \(d=O(\beta^{1/32-2/5})\). Their analytic continuations use the original complexified half-overlap, with \(\|D(z)-D_{\rm free}\|\le C d\) on \(|z|\le4\). The coefficient \(a(z)\) is the original finite Grassmann polynomial expanded as a sum of Pfaffian minors, not an analytic continuation of an absolute-value-squared formula. Each separated degree-two term deletes at most four skew coordinates and there are \(O(V^2)\) terms with bounded source factors. This is the same finite polynomial and compression mechanism employed for the charged source in [the separation law](../../overlap_adjoint_20261205/chiral_bilinear_separation_law.md). The bounded local charge-conjugation form does not add transported rows.

Write \(\sigma_i\) for the increasing original free singular values. For a minor with \(k\le4\) deleted coordinates, singular-value compression bounds its modulus by a product of the largest \(12V-k\) factors \((\sigma_i+Cd)^{1/2}\). Perturbing the full product is at most \(p_{\rm free}\exp(Cd\sum_i\sigma_i^{-1})\), and deleting \(k\) factors costs at most \(C N^{k/2}\) using \(\sigma_i\ge c/N\). The original AP fourth-power count gives \(\sum_i\sigma_i^{-1}=O(V)\). Dividing by \(a(0)\) yields
\[
 \log\sup_{|z|\le4}|a(z)/a(0)|\le C(Vd+\log N).
\]
On every real ray the raw coefficient is nonnegative, including Pfaffian-null histories by its original exact saturation formula. Hence the normalized Blaschke–Harnack estimate of the radial proof applies again: the average over \(1-\beta^{-1/32}\le z\le1\) is at least \(a(0)\exp[-C(Vd+\log N)(1+\log\beta)]\). The contraction \(Y=zX\) stays inside the joined domain; gauge action, Gaussian factor, collar, and radial Jacobian compare by the same bounds as that proof. No sector is discarded from the integral. In particular on the stated trajectory the combined loss is \(O(V\beta^{-1/40})\), proving
\[
 c_1\ge cN^2p_{\rm free} Z_g\,e^{-C V\beta^{-1/40}} .
\]

## Use in calibrated units

For the deterministic-library gauge-saturated link tubes of [the local tube estimate](d05_native_gauge_saturated_local_tubes_1642.md), take unrestricted exterior, \(m\) constrained links, \(k\) incident sites, and \(\delta=N^{-\kappa}\) for fixed \(\kappa>0\). Since \(p_{\rm free}\ge e^{-CV}\), \(Z_g\ge e^{-6V\log\beta-CV}\) and \(xN^2=3/8\), any bounded minimal charged profile \(W\) obeys
\[
 \frac{A_W(T)}{c_1}
 \le C_W M\exp[3(m-k)\log\delta+6V\log\beta+CV].
\]
The claim now applies in the original separated-calibrator units, for any positive fixed box fraction and even the shrinking \(R=N/(\log N)^u,\ u<1/4\) examples, allowing \(M=\exp[O(V)]\) deterministic templates. This proves no lower comparison between the charged source and \(c_1\) for the full ensemble. The coarse neutral lower bound makes specified tubes negligible; it does not bound the probability of all concentrated kernels or prove a common continuum value. No score change.
