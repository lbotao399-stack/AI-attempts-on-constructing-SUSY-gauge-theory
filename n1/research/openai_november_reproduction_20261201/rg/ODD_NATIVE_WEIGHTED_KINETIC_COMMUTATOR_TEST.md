# A weighted spatial kinetic criterion for the native AP odd clock

Use the original [one-step loss](ODD_AP_CLOCK_LOSS_AND_NATIVE_ONE_STEP_FORM.md), \(B=A^{1/2}T^{N-1}A^{1/2}\), \(Z=\operatorname{Tr}(BK)\), \(X=A^{-1/2}OA^{1/2}\) and \(f=O^2\), with the actual squared-resolvent softened blade. For the native positive \(B\) define
\[
 \epsilon_B(Y)=Z^{-1/2}\|[K^{1/2},Y]B^{1/2}\|_{\rm HS}.
\]
Write \(V=K^{1/2}B^{1/2}\) and \(Q=\|OV\|_{\rm HS}^2/Z\). The difference between \(\operatorname{ReTr}(B fK)\) and \(\operatorname{Tr}(B K^{1/2}fK^{1/2})\) is bounded by \(\sqrt Z\|[K^{1/2},f]B^{1/2}\|_{\rm HS}\) by cyclicity and Hilbert–Schmidt Cauchy–Schwarz. Thus \(|Q-C(0)|\le\epsilon_B(f)\).

Also \(\sqrt{C(1)}=Z^{-1/2}\|K^{1/2}X^\dagger B^{1/2}\|_{\rm HS}\). Insert \(X^\dagger V+[K^{1/2},X^\dagger]B^{1/2}\). The pointwise fermionic estimate gives \(\delta=\|X^\dagger-O\|_{\rm op}\le C_\eta(|m|+L^{-1})\) under the small-mass hypotheses; hence \(|\sqrt{C(1)}-\sqrt Q|\le \epsilon_B(X^\dagger)+\delta=:d\). With \(\|O\|\le1\) and native spectral clock inequality,
\[
 C(t)\ge C(0)-t\,[\epsilon_B(f)+2d] .
\]
If these two **weighted** kinetic costs are \(O(L^{-1})\) this gives constant positive overlap for a sufficiently small multiple of the shorter clock \(L\). To conclude at \(t=N/3\) on the actual critical history would still require a distinct large-scale argument. There is no control of \(\epsilon_B\) here from the equal-time gradient alone, no \(\operatorname{Tr}B/Z\) bound assumed, and no independent unmarked gauge law.

## Finite support and a conditional local angular estimate

There is also a directly scaled packet \(Q=c_0 L^{-5/2}K^2(a,\cdot)\), with small fixed \(c_0\), instead of matrix softening. The same heat bounds give row operator norm at most one and the spatial spectral-window event supplies constant mass; the same mixed-power derivatives give the mean gauge gradient \(O(1)\) and the fermionic half-density error \(O(|m|+L^{-1})\). This packet admits explicit finite polynomial approximants. For \(X_0=(\Delta_R-6I)/6\), \(a=6+L^{-2}\) and \(\tau=6/(a+\sqrt{a^2-36})=1-\Theta(L^{-1})\), use the Chebyshev expansion
\[
 K=(a^2-36)^{-1/2}[1+2\sum_{n\ge1}(-\tau)^n T_n(X_0)].
\]
The degree-\(n\) resolvent has uniform error \(CL^2e^{-cn/L}\). Square it and scale the row to get \(CL^{3/2}e^{-cn/L}\). At any fixed inverse-power accuracy, choose \(n=O(L\log L)\); the Clifford blade then has exact gauge-polynomial support in radius \(2n\), total gauge-coordinate degree \(\le6n\), and is still gauge covariant. Its replacement in the exact AP norm costs a uniformly normalized \(O(\|O-\widehat O\|_{\rm op})\) at any \(t\) by Schatten Hölder, \(\|T^{(N-t)/2}(O-\widehat O)T^{t/2}\|_{\rm HS}\le \sqrt Z\|O-\widehat O\|\). No \(\operatorname{Tr}B/Z\) factor appears.

To see a sufficient native shell condition, for a polynomial multiplier \(Y\) supported on links \(S\) shifting each doubled spin by at most \(d\), split \(K=K_S K_{S^c}\), set \(D_B=K_{S^c}^{1/2}B^{1/2}\) and let \(P\) cap every spin label on \(S\) at \(D\). On \(P\) and the shifted cap, the Wilson kinetic estimate gives \(\|I-K_S^{1/2}\|\le \kappa\), \(\kappa\lesssim |S|(D+d)(D+d+3)/\beta\). For \(\kappa<1/2\),
\[
 \epsilon_B(Y)\le 2\|Y\|\,[\,\kappa/\sqrt{1-2\kappa}+\|(1-P)D_B\|_{\rm HS}/\sqrt Z\,] .
\]
Indeed \(P\) commutes with the kinetic term and \(\|K_S^{1/2}D_B\|_{\rm HS}^2=Z\), so \(\|PD_B\|_{\rm HS}\le\sqrt{Z/(1-2\kappa)}\); splitting the commutator into its action on \(P\) and the complementary tail proves the claim. The unweighted **local** angular tail is still in the genuine \(B\) state, and is not known. This applies directly to the finite polynomial blade or its square, not to \(X^\dagger\) without a separate controlled localization of the coherent conjugation. No actual clock lower bound follows from this shell condition until supplied.
