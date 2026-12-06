# Ward: volume-uniform four-angle flat benchmark and a quantified almost-flat chart

Use the literal \(N^4\) canonical AP torus, \(N\) even, with flat commuting adjoint torons in uniform-link gauge. Nearby the charged AP resonance, let \(u\in\mathbb{R}^4\), \(|u|\le u_0\), be the three spatial angle differences from phase 0 and temporal angle difference from phase \(\pi\). The charged shifted momenta are \(p=(2\pi k\pm u)/N\) after recentering the AP labels in the two charged colors; the neutral temporal AP momenta stay at least \(\pi/N\) away from zero. The two charged \(k=0\) momenta give eight complex spin–color modes, exactly four skew singular pairs. Their massless eigenvalue magnitude is common and \(s\asymp |u|/N\). Uniformly for all flat momenta, \(H(p)=D^\dagger D\ge W(p)/16\), \(W(p)=\sum_\nu(1-\cos p_\nu)\): for \(W\ge1\), \(H\ge1/2\), while for \(W\le1\) the overlap-circle expression gives \(H\ge W/8\). Shrink the fixed detuning chart so all other modes are strictly separated by \(c/N\) in singular value, uniformly in \(N\), from the four soft pairs.

Set \(E=[\eta^2/(H+\eta^2)]^2\), \(0<\eta\le c/N\), \(|m|\le\eta\). At any link endpoint exponential spatial weight \(W_e(x)\), let \(\ell_\sigma=\operatorname{Tr}(W_e \Pi_\sigma E^2)\). The weights are uniformly summable; individual plane waves have squared site mass \(N^{-4}\). Trace the chirality block in each momentum, giving exactly half the spin degeneracy. With \(b=N\eta\),
\[
 cN^{-4}\min(1,(b/|u|)^8)
 \le \ell_\sigma
 \le CN^{-4}\{\min(1,(b/|u|)^8)+b^8\}.
\]
The upper hard term uses the uniform convergent fourth-dimensional momentum sum \(\sum_k(1+|k|)^{-8}\). For \(r\le3\) the native cofactor envelopes satisfy
\[
 \frac{P_{r+1}(D_m)}{P_4(D_m)}
 = s_m^{3-r},\qquad
 s_m^2=m^2+(1-m^2)s^2 .
\]
Here \(P_4\) retains all hard pairs from that same history; it is not bounded by, or replaced with, a different normalization. Radial integration over the fixed detuning ball gives
\[
 \int_{|u|\le u_0} \frac{P_{r+1}}{P_4}\sqrt{\ell_+\ell_-}\,du
 \asymp \eta^{7-r}.
\]
Indeed the upper bound is a constant times \(N^{-(7-r)}\int_0^{u_0}\rho^3(\rho+b)^{3-r}[\min(1,(b/\rho)^8)+b^8]d\rho\). On the annulus \(b\le\rho\le2b\) both the soft leverage and the cofactor factor have matching lower bounds, giving sharpness for this positive envelope. At \(\eta=c/N\) the smooth soft split selects a fixed-width angular region, not an asymptotically shrinking set. The actual Wilson action is identically zero throughout this family. This is a uniform geometry calculation in the flat-angle measure \(du\), not a native ambient Wilson–Haar expectation, and it neither lower-bounds nor exhausts an original signed Ward mark.

One stable but very thin near-flat criterion is available. For an admitted history in a common toron gauge with \(\|D-D_{\rm flat}\|\le\varepsilon\), put \(B=\gamma_5D\) and \(B_0=\gamma_5D_{\rm flat}\). Then \(B^2=H\), and \(E=\{\eta\,\operatorname{Im}(B-i\eta)^{-1}\}^2\) (positive sign for the imaginary part). Resolvent identity gives \(\|E-E_0\|\le2\varepsilon/\eta\); with the same local weight the root leverage differs by at most \(C\varepsilon/\eta\), by the Hilbert–Schmidt triangle inequality. Weyl gives \(P_{r+1}/P_4\le C(|u|/N+\varepsilon+|m|)^{3-r}\) whenever the perturbed four soft pairs remain the smallest. In particular at \(\eta=c/N\), maintaining the flat volume scale with this estimate requires \(\varepsilon=O(\eta/N^2)\); generic cap or even sup-link \(O(N^{-1})\) is far too weak. No physical probability of this narrow chart is claimed. A real cutoff argument must control local spectral leverage under interacting native histories, not merely invoke kernel closeness or the Wilson energy of a toron.
