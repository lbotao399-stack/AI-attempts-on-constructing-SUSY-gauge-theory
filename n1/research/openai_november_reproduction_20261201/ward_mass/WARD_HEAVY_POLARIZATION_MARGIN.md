# Heavy Ward sign from polarized electric and magnetic amplitudes

Use [the exact full electric–magnetic contrast](WARD_ELECTRIC_MAGNETIC_CLOCK_CONTRAST.md) at \(m=-1/2,t=N/3\), retaining both AP arcs. On the dominant folded orientation, \(\omega>0\) and \(L=-\sinh\omega\), so take \(e=E_+\), \(b=B_-\) as the correct heavy-spin channels, and \(E_-,B_+\) as the leakage. Let \(I(Y),J(Y)\) denote their \(\sinh\omega\)-weighted folded squared norms, respectively without and with \(z=\tanh((N/2-t)\omega)\). All quantities use the original normalization. Write \(S=I(e)+I(b)\) and \(L_{\rm wrong}=I(E_-)+I(B_+)\).

In the absence of leakage the full current's two affine coefficients are \(G_0=J(e)+J(b)\), \(A_0=I(b)-I(e)\). The contrast slopes are \(-S\) and \(J(b)-J(e)\). Substitution in the published formula cancels the terms involving one channel alone and gives
\[
(P/Z_N^2)_0=-I(e)J(b)-I(b)J(e).
\]
Both channels can have arbitrarily soft or disjoint gap distributions. Strict negativity requires positive cross-channel signal, not a uniform hard gap or a positive full reader weight.

For the actual mark \(\chi=e+b+E_-+B_+\), Cauchy–Schwarz in the original \(\sinh\omega\)-weighted norm gives simultaneous current coefficient errors \(|G-G_0|,|A-A_0|\le L_{\rm wrong}+2\sqrt{SL_{\rm wrong}}\), using \(0\le z\le1\). This retains the potentially signed current interference. The two electric–magnetic slope errors are at most \(L_{\rm wrong}\) separately because the mixed terms cancel in the real part. Hence
\[
\left|P/Z_N^2+I(e)J(b)+I(b)J(e)\right|
 \le (L_{\rm wrong}+2\sqrt{SL_{\rm wrong}})(S+L_{\rm wrong})+SL_{\rm wrong}.
\]
It suffices that \(L_{\rm wrong}\le\eta^2 S\) with \(0<\eta\le1\) and \(7\eta<(I(e)J(b)+I(b)J(e))/S^2\). The minority channel and the clock-weighted balance appear explicitly.

An ordinary heavy hopping expansion does not supply the native leakage estimate. In Wilson hopping conventions \(\kappa=1/[2(4+m)]=1/7\) at this mass; already at identity the spatial zero/AP temporal \(\pi/N\) mode of the hopping matrix has eigenvalues \(6+2e^{\pm i\pi/N}\), whose magnitude times \(\kappa\) exceeds one for \(N\ge36\). The ordinary inverse Neumann series fails there. No actual leakage or all-period negativity bound is asserted.
