# Coherent localization relative to curvature above a retained toron band

In the compact commuting flat chart retain the actual holonomies \(H_\mu\) as coordinates, not a Taylor expansion around the identity. In a constant gauge representative the covariant discrete shifts in a color charge sector have \(p_\mu=(2\pi n_\mu+\theta_{\mu,c}(H))/N\), with the adjoint phase for the entire cycle. On co-closed tangent edge modes, \(d_H^\dagger d_H\) acts by \(\lambda=\sum_\mu|e^{ip_\mu}-1|^2\). Carry **all** modes with \(\lambda\le\tau^2\) unchanged with the toron, including harmonic modes. Retaining only zero modes would not suffice uniformly because charged nonzero eigenvalues can be arbitrarily small near special holonomies.

For the complementary \(a\) the actual physical curvature obeys \(\|d_Ha\|^2\ge\tau^2\|a\|^2\). Apply the [coherent smooth windows](RG_COHERENT_CLOSED_CURL_LOCALIZER.md) to \(a\), not directly to the curvature, and retain their isometric common-coordinate embedding. The quadratic localization error satisfies
\[
 \left|\sum_i\|d_H(\chi_i a)\|^2-\|d_Ha\|^2\right|
 \le\frac{C}{(L\tau)^2}\|d_Ha\|^2 .
\]
Constants are uniform across the compact toron parameters since the unitary transports and finite-degree stencil enter only through bounded norms. With \(\tau=K/L\) the relative error is \(O(K^{-2})\). The localized curvatures remain exact and obey the covariant closedness relation in the same flat chart. This leaves the true slow band and toron measure untreated; it is not a local mass insertion bound or a signed RG comparison. The cutoff split is a spectral comparison on that single fixed compact history, not independent window variables.
