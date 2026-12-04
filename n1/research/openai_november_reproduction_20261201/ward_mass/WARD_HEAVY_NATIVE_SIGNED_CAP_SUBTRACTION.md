# Signed subtraction for the native temporal bad cut at practical stiffness

Keep the original heavy AP transfer, mass \(-1/2\), source/endmark contacts and positive original vacuum \(Z\). Here \(K=K_\beta\) is the strictly local temporal link convolution, \(K_{\rm cap}\) is its restriction to the two good adjoint-angle caps \([0,\rho]\cup[\pi-\rho,\pi]\), and \(K_{\rm bad}=K-K_{\rm cap}\) is the sharp temporal complement. This compares two linear readouts on the **same** actual opposite endpoints, not ensembles with new vacuum normalization. Since \(K_{\rm bad}\) is practically the entire native kinetic convolution at small gap-chart cutoffs, do not estimate it by a small positive modulus. Use the signed identity \(K_{\rm bad}-K=-K_{\rm cap}\) instead. In particular a bound on the difference does not license discarding the signed bad term.

Suppose \(0<\rho<\pi/2\) and \(\beta\sin^2\rho\le\cos\rho\), as at \(\beta=4\log36\) for every \(\delta\le1/28\). Set
\[
 A=\frac{2\rho^3}{3\pi}\left(1+e^{-\beta(1+\cos\rho)}\right),\qquad \nu=\sqrt6/\rho .
\]
The (signed) dimension \(d\) coefficient \(a_d\) of \(K_{\rm cap}\) obeys the exact bounds
\[
 |a_d|\le A\min\!\left(1,\frac{6}{\rho^2d^2}\right),\qquad
 |K_{\rm bad}-K|\preceq 2A G_\nu,\qquad G_\nu(d)=\frac{\nu^2}{\nu^2+d^2}.
\]
Indeed, the first constant comes from Haar cap mass and \(|\chi_d|\le d\). The spectral integral is \(2/(\pi d)\) times the integral of \(\sin(d\phi)\sin\phi\,e^{-\beta(1-\cos\phi)}\) over the two caps. On each cap orient its angle \(t\) from its center. Both functions \(f_\pm(t)=\sin t\,e^{-\beta(1\mp\cos t)}\) are increasing for \(t\le\rho\). Integration by parts separately gives at most \(2f_\pm(\rho)/d\), including the boundary term, before the spectral prefactor. This yields the \(d^{-2}\) bound, whose coefficient is proportional to \(\rho\), not order one. Finally \(\min(1,1/x)\le2/(1+x)\). No decision about the sign of \(a_d\) was made in deriving those envelopes. For small \(d\) with \(d\rho\le\pi\), however, \(a_d\ge0\): near-cap \(\sin(dt)\) is nonnegative, and the far cap enters with parity sign \((-1)^{d-1}\) and smaller pointwise weight. Thus one can use a positive omission form on that specific band without assuming \(K_{\rm cap}\succeq0\) in all irreps.

The localized massive Green glue has an explicitly positive coordinate kernel
\[
 g_\nu(\phi)=\frac{\pi\nu^2}{2\sin\phi}
               \frac{\sinh(\nu(\pi-\phi))}{\sinh(\nu\pi)},\qquad 0<\phi<\pi .
\]
If \(F(\phi)=\sinh(\nu(\pi-\phi))/\sinh(\nu\pi)\), then \(F''=\nu^2F\) and \(F(0)=1,F(\pi)=0\); two integrations by parts give \((\nu^2+d^2)\int_0^\pi F(\phi)\sin(d\phi)d\phi=d\), precisely the stated multiplier with normalized Haar. The kernel tends to a finite limit at \(\pi\); near zero it is \(O(\nu^2/\phi)\) and integrable. It commutes with the original Gauss projections. At practical N36 and \(\delta\le1/28\), the already-proved \(\rho<1/55\), \(e^{-\beta}=36^{-4}\), \(\cos\rho>0\) and \(\pi>3\) give \(2A<2.68\cdot10^{-6}\). This prefactor multiplies the **measurable localized glue** \(G_\nu\), whose low multipliers are near one, not the physical kinetic norm and not the old \(d^{-2}\) Green norm without a scale change.

For the actual complete opposite ordered endpoint maps \(R,L\), write \(A_Y=Y^\dagger G_\nu Y/Z\). For a source contraction matrix \(C\), the signed difference of the sharp-bad and original raw cut numerators has rigorous bound
\[
 |\operatorname{Tr}(C R^\dagger(K_{\rm bad}-K)L)/Z|
 \ \le 2A\|A_L^{1/2} C A_R^{1/2}\|_1 .
\]
This is polar contraction, leaving the same original histories and sign conventions. To tighten it, exactly subtract the signed finite pins \(-\sum_{d\le J}a_d R^\dagger P_d L/Z\), and use the same bound only with the actual positive reflected glue \(G_\nu Q_J\) on the tail. This is distinct from requiring that the modulus of the bad reading itself be small. It permits selecting a central comparator (with known low signs or near-invariant directions) and directly testing original-versus-sharp differences using one localized massive kernel and signed low pin data. All spatial link factors other than this selected kinetic cut are unchanged. A product of different cut corrections needs actual common Gram controls; one-link estimates cannot be multiplied as independent.

A second exact low representation isolates the two center contributions. Let \(A_+\) and \(A_-\) be the **actual** near and far cap masses, and let \(\mathcal Z\) translate the cut link by \(-I\). The low dimension coefficient of
\(K_{\rm cap}-A_+ I-A_-\mathcal Z\) has modulus at most
\[
  (A_++A_-)\rho^2(d^2-1)/6 .
\]
Use \(\chi_d(t)/d=d^{-1}\sum_{j=0}^{d-1}\cos[(d-1-2j)t]\) and the sum of squared torus weights \(d(d^2-1)/3\). \(\mathcal Z\) introduces exactly \((-1)^{d-1}\); it is not dropped merely because the fermion is adjoint, since the other Wilson factors can depend on fundamental centers. The identity and center-shifted comparison are signed cross readouts of the same actual pre-cut endpoints. The former can be implemented by the four Green glues of WARD_HEAVY_NATIVE_GREEN_GLUE_UPSTREAM_GRAMS.md; inserting the central shift in each glue gives the latter. Use this refinement only when the gain on the measured low channels outweighs paying the shifted raw Gram. There is no uniform guarantee that the required Green Gram or signed low cap correction is small compared with the Ward numerator itself, nor an unrestricted Haar sign or score change.

The adjacent exact rational checker evaluates 9,216 envelope and character-weight comparisons and the two practical N36 prefactors.