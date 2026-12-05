# Native reversible thermal cold-path flux under the true absolute AP mark

Use the actual massive AP overlap, positive terminal top, literal ordered reader \(n\), and original gauge factor \(W\). Let \(E\) be stripped Wilson energy, \(V=N^4\), \(Z_{\rm abs}=\int W|n|\,d{\rm Haar}\), \(\nu=W|n|\,d{\rm Haar}/Z_{\rm abs}\), and \(\beta=4\log N\). The previous true absolute thermal pressure gives \(\nu(E>KV/\beta)\le e^{-c_KV}\) for sufficiently large fixed \(K\). This does not evaluate the directional phase imbalance.

## Adaptive symmetric throttle, uniformly for either phase

Pick a link \(e\) uniformly, propose an isotropic centered Haar-ball right displacement of radius \(r\), reject forbidden fields, and otherwise use the original absolute-mark Metropolis acceptance. Let \(S_e(U)\) be the original gauge deficit in a radius-\(R\) plaquette box containing all faces affected by link \(e\). Each face belongs to \(O(R^4)\) boxes. For \(A\) a sufficiently large fixed constant define
\[
 d(U)=d_0+\frac{A R^4 E(U)}{\varepsilon V}.
\]
Multiply accepted off-diagonal probabilities by \(\phi(S_e(U)/d(U))\phi(S_e(U')/d(U'))\), where \(0\le\phi\le1\) is one on \([0,1]\) and zero on \([2,\infty)\), depositing discarded probability on the diagonal. The throttle is symmetric, so the original \(\nu\) remains reversible.

For a short one-link geodesic from \(U\) to \(U'\), the actual affected plaquettes obey \(|\Delta E|=|\Delta S_e|\le C r\sqrt{S_e(U)}+Cr^2\) by the unit-quaternion chord identity and Minkowski. If \(S_e(U)\le d(U)/4\), then \(r\le c\sqrt{d_0}\) gives \(|\Delta S_e|\le d(U)/8\). When \(A R^4/(\varepsilon V)\le1\), one has \(d(U')\ge7d(U)/8\), and both masks are one. At every fixed starting history the fraction of other link labels is bounded by \(4 C R^4 E(U)/(Vd(U))\le\varepsilon\). Thus either sign-conditioned rate loses at most \(\varepsilon\), with no lower assumption on the probability of that sign.

## Thermal cold paths and a raw derivative budget

Choose \(R\asymp\beta^\alpha\), \(d_0=\beta^{-\delta}/R^2\), with \(\alpha,\delta>0\), \(6\alpha+\delta<1\), and \(\varepsilon\asymp R^4/(\beta d_0)\). On the thermal starting set \(E\le KV/\beta\), \(d(U)=O_K(d_0)\), so accepted masked jumps start with \(S_e=O(d_0)\). Along the whole short jump that block remains \(O_K(d_0)\) by the same chord inequality. This applies at the thermal proposal radius \(r=c/\sqrt\beta\) because \(\beta d_0\to\infty\). The nonthermal contribution to total stationary accepted flow is at most the original \(\nu\) thermal tail.

On the actual hard tracial collar, an affected normalized plaquette trace is a sinusoid of the link angle. Two admitted endpoints of the short arc lie in the same positive allowed interval, so the interpolating arc is admitted. The trace is positive there and its corresponding Wilson deficit is convex. For a smooth local collar this comparison uses the actual positive near-flat plateau on the finitely many affected factors, where their ratios are bounded; no assertion is made for additional nonlocal zeros. The exterior and all unaltered factors are unchanged. Pure Wilson weight \(w(U_t)\) is bounded below by the smaller of its two endpoint values by convexity. On an opposite-sign jump choose the endpoint \(i\) with smaller pure Wilson weight and any raw node between the endpoints. The accepted raw crossing weight is no larger than the weighted endpoint magnitude \(w(U_i)|n(U_i)|\), up to the same unchanged factors and bounded plateau factor. Integrating the raw derivative only from that endpoint to the node gives the bound \(\int w(U_t)|\dot n(U_t)|dt\); no Wilson endpoint-to-midpoint upper ratio is needed. This stronger thermal-radius step is specific to sign crossing, not arbitrary Pfaffian or source transport.

Haar invariance of the geodesic shift for fixed displacement, and the literal derivative of the source reader, thus bound the masked directed flux by the exponentially small nonthermal term plus
\[
 \frac{C r}{Z_{\rm abs}|\mathcal L|}\sum_e
 \int_{S_e(U)\le C_Kd_0,\ U\ {\rm admitted}}
  W(U)\|\nabla_e n(U)\|\,d{\rm Haar}(U).
\]
The derivative includes the actual donor, terminal and literal ordered sources. No division by a nodal \(n\) occurs. This absolute derivative budget remains to be compared with the true directional imbalance.

## Positive denominator, exact same-law witness

The two audited signed angular pilots have the same compact static defects and differ only on a coherent temporal pulse away from those defects. Freeze the common links and use the analytic off-node hybrid argument inside the pulse-link product balls of radius \(O(N^{-1})\). There is an actual single-link opposite-sign crossing there with its whole \(R\)-box far from the common defects and with \(S_e=O(R^4/N^2)\ll d_0\). Both masks are one; openness gives positive Haar flux at each audited cutoff for \(r\gg N^{-1}\). This proves strict positivity, not a uniform lower.

For the two masked rates \(k_+,k_-\) conditional on the original starting signs, detailed balance under unchanged \(\nu\) gives \(\sigma=(k_--k_+)/(k_-+k_+)\) exactly. A certified rate imbalance would determine the actual signed phase using a native thermal-scale probe. Neither a direction, quantitatively useful lower, mixing, nor a score change is implied.
