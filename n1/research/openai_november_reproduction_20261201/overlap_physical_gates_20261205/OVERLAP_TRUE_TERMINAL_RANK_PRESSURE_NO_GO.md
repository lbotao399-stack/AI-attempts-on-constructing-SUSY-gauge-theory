# Actual terminal-rank pressure obstruction for physical low overlap pairs

Keep the original half overlap \(D\), AP sign, Wilson/collar and physical Majorana orientation. This is about the genuine canonical shifted Gaussian top, not an unshifted proxy. No ambient prevalence, C14 closure, or score claim.

## True finite-rank derivative budget

For \(0<m<1\) write \(D_m=(1-m)D+mI\), \(A_{m,\tau}=D_m+\tau Q^\dagger Q\), \(p_m=\operatorname{Pf}(CD_m)\), \(T_{m,\tau}=\operatorname{Pf}(CA_{m,\tau})\). The physical \(Q\) may depend on gauge fields and have arbitrary geometry, with \(\|Q\|\le1\), rank at most \(r\); \(Q,\tau\), the gauge field, and any conditioning event are held fixed when taking the mass derivative. The deterministic terminal Gaussian constant has no effect on this derivative. Both Pfaffians are strictly positive for \(m>0\) by accretive positive-mass continuity.

For \(G_m=D_m^{-1}\) and \(X=I+\tau QG_mQ^\dagger\), the actual Sylvester identity and accretivity yield
\[
 (T_{m,\tau}/p_m)^2=\det X,\qquad 1\le T_{m,\tau}/p_m\le(1+\tau/m)^{r/2}.
\]
Let \(L=\operatorname{Re}X\). Then \(\operatorname{Re}G_m\ge mG_m^\dagger G_m=mG_mG_m^\dagger\), so both inverse-ended factors \(\sqrt\tau\,G_mQ^\dagger L^{-1/2}\) and \(\sqrt\tau\,L^{-1/2}QG_m\) have norm at most \(m^{-1/2}\). Since \(X'=-\tau QG_m(I-D)G_mQ^\dagger\) and \(\|I-D\|\le1\), \(\|L^{-1/2}X'L^{-1/2}\|\le1/m\). The inverse with normalized real part obeys \(\|L^{1/2}X^{-1}L^{1/2}\|\le1\). Taking the trace in the actual rank-\(r\) range therefore gives
\[
 \left|\partial_m\log T_{m,\tau}-\partial_m\log p_m\right|\le \frac r{2m}.
\]
It is not the naive \(O(\tau r/m^2)\) bound, and it does not assume normal compressed inverses. Any deliberate variation of \(Q,\tau\) with \(m\) would require extra derivative terms.

For each massless eigenvalue \(z\) of the actual \(D\), \(\operatorname{Re}z=|z|^2\) gives squared singular value \(m^2+(1-m^2)|z|^2\), hence
\[
 \partial_m\log p_m=\frac12\sum_j\frac{m(1-|z_j|^2)}{m^2+(1-m^2)|z_j|^2}\ge0.
\]
With \(j\) actual singular slots \(\le\epsilon m\), \(\epsilon\ll1\), the shifted derivative is at least \((cj-r/2)/m\). At \(m=0\) the exact min-max statement is that a right low-singular subspace of \(D\) of dimension \(j\) retains at least \(j-r\) comparable singular slots for \(D+\tau Q^\dagger Q\), by intersecting it with \(\ker Q\). These are physical overlap slots, not Wilson-donor eigenvalues.

## Actual conditional pressure obstruction

Use the genuine index-zero protected compact slab \(E_1\) of the [protected microscopic pressure construction](OVERLAP_INDEX_ZERO_THERMAL_NEAR_ZERO_MICROMASS.md). It has original Wilson energy \(O(V/\beta)\), Haar chart measure \(\ge e^{-CV}\beta^{-(9V+3)/2}\), and \(j\asymp V/\beta^2\) protected physical singular slots at most \(N^{-M}\) for the chosen fixed exponent \(M\). At the prescribed comparison micromass \(m_*=N^{-p}\) with \(p<M\), the old bare Pfaffian \(p_{m_*}\) is at least \(e^{-CV}\) there by its actual native count, and the shifted one is no smaller. On every such field the bound above gives derivative \(\ge(cj-r/2)/m_*\).

Let \(E_0\) be the disjoint actual near-free comparison chart with genuine bare massless and original literal absolute-mark pressure lower \(e^{-CV}\beta^{-(9V+3)/2}\). Its compact tree chart has an upper of the same \(\beta\) power up to \(e^{CV}\), and the massive shifted rank only adds at most \((1+\tau/m_*)^{r/2}=\exp(o(V))\) for \(\tau\asymp N^{-1}\), \(r=o(V/\beta^2)\), \(\beta\asymp\log N\). Inside \(E_0\) retain an \(E'_0\) with at most the true \(T_{m_*,\tau}\)-mass of \(E_1\), preserving both comparison pressures up to an \(e^{-CV}\) factor: for each of the two nonnegative original massless amplitudes choose a top likelihood subset relative to the positive actual shifted law on \(E_0\) of at most half the mass of \(E_1\), and take their union. Nonatomic Haar permits the needed cut. Each subset keeps at least the smaller of \(1\) and the corresponding shifted mass fraction of its original integral. This uses genuine normalized shifted mass for the quantiles, not vacuum Haar volume. The mark stays a separate pressure input and is not replaced by the shifted vacuum. Hold \(E=E_1\cup E'_0\) fixed in all subsequent derivatives, as well as the chosen detector.

In the true shifted law conditioned on \(E\), \(E_1\) has probability at least \(1/2\) at \(m_*\). The other part has derivative at least \(-r/(2m_*)\). Therefore for \(r=o(V/\beta^2)\)
\[
 \left.V^{-1}\partial_m\log\int_E W_\beta T_{m,\tau}\,dU\right|_{m=m_*}
 \ge \frac{c}{m_*\beta^2}.
\]
Thus original index zero, the thermal action scale and genuine separate absolute-source pressure do not by themselves give a tame shifted terminal pressure in conditional histories. This says nothing about the likelihood of this event in the unrestricted physical law. In this conditional example avoiding the rank obstruction needs \(r\gtrsim V/\beta^2\); if a regular volume block has \(r\asymp(N/b)^4\), it would need \(b\lesssim\sqrt\beta\). A deterministic larger low reservoir of order \(V/\beta\) would need \(b\lesssim\beta^{1/4}\). These are necessary on their indicated examples, not sufficient capture criteria.

As an expressly **nonlocal benchmark**, using the true \(P_{\rm low}=\mathbf1_{|D|\le\lambda}\) shifts a selected eigenvalue to \((1-m)z+m+\tau\). Its log-singular derivative is \((m+\tau)(1-|z|^2)/|(1-m)z+m+\tau|^2\le1/(m+\tau)\), in contrast to \(1/m\); unselected values contribute \(O(m/\lambda^2)\) per slot for \(m\le1/2\). It pays the actual rank of the true low channel and gives no proof that a legitimate local \(Q\) captures those modes or their literal currents. Independent scoped audit, 44,100 exact rational identities. No scoring change.
