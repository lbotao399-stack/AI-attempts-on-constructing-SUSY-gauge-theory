# Application of the angular excess criterion to actual commuting flat torons

Work with the original adjoint AP lattice Dirac operator at each flat SU(2) history in this restricted family. Give the four real Cartan holonomy parameters their specified angular chart measure (bounded above and below relative to four-dimensional angular Lebesgue near a resonance). This measure is on the **exact flat family**, not the physical thick Haar ensemble or a statement about the latter's conditional angular law. The native Wilson and collar factors of these histories are constant.

In a flat frame the neutral momenta use the original temporal AP shift, and the charged frequencies have the four shifted grids \(p=(2\pi n+\pi e_4\pm2\theta)/N\). Around a common charged resonance, write \(\eta\) for the four-dimensional displacement, \(r=|\eta|\le r_0\), with small fixed \(r_0>0\) and one fixed near-zero label per charged grid. The labels for the two signs are conjugate including the AP phase, with the same true dispersion. The exact function for Wilson mass \(1\) is
\[
 \sigma^2(p)=\tfrac12\left[1+\frac{w(p)-1}
 {\sqrt{(w(p)-1)^2+\sum_\mu\sin^2 p_\mu}}\right],
 \qquad w(p)=\sum_\mu(1-\cos p_\mu).
\]
Its unique zero on the momentum torus is \(p=0\); near it \(\sigma(p)\sim |p|/2\). The two charged momentum labels and four spin components per label give eight complex low slots, \(q=2\) in the quaternion-quartet convention. The neutral component has AP gap \(c/N\). All other charged modes have gap \(c/N\) in this small angular chart, and counting grid points of the exact dispersion gives \(\#_h(\sigma\le s)\le C(1+(Ns)^4)\).

The required hard determinant profile is uniform in \(\eta\), despite the full product over all hard modes. Let \(f=\log\sigma\), smooth off \(p=0\). Pick a fixed radial \(C^\infty\) cutoff near \(p=0\) and set \(f_N=-\log N+\chi(Np)(f+\log N)\) there, equal to \(f\) off that patch. Here \(\chi=0\) near the origin and \(\chi=1\) outside a fixed-radius ball in its argument. Choose the radii so the few near labels eventually deleted are the only ones possibly affected; equivalently delete all fixed candidate labels and put their gapped finite factors back separately. On a derivative of order \(k>4\) of \(f_N\), the \(O(N^{-1})\) transition layer contributes \(O(N^{k-4})\) in \(L^1\), since \(f+\log N=O(1)\) there, and the outer derivative \(O(|p|^{-k})\) has the same bound. Thus by integration by parts, for any nonzero \(\ell\in\mathbb Z^4\),
\[
 N^4|\widehat f_N(N\ell)|\le C_k|\ell|^{-k}.
\]
The angular Fourier expansion of the shifted grid sum (only Fourier labels \(N\ell\) survive) implies oscillation \(O(1)\) uniformly in angle. On removed labels \(f_N+\log N=O(1)\), so subtracting them contributes only \(O(1)\) additional angle oscillation. Fixed spin and quaternion Pf powers do not change the uniform bound. This proves \(p_h(\eta)/p_h(0)\asymp1\) on this chart, directly for the real original AP overlap dispersion. One may work in a local covering chart instead of quotienting by the finite Weyl action, which changes no normalized power law.

A bounded, positive angular density therefore satisfies the normalized hard-weighted sublevel on both sides, \(\mu_h(r\le t)\asymp t^4\) at small \(t\). The companion angular estimate with \(q=2,d=4\) gives
\[
 \frac{Z_{G_N(1/N),\,\mathrm{flat\ chart}}}{Z_{0,\,\mathrm{flat\ chart}}}-1
 \asymp (\log N)^{-4}.
\]
It compares original Pfaffians on actual flat histories, not a modeled dispersion. It does not control the ratio under the true interacting ensemble, any thick full-Haar neighborhood, or any physical X3 sign.
