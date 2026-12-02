# A typical-output analytic disk for the signed restored gauge response

Work in the exact final-kernel setting of [fixed-direction Hessian restoration](FIXED_DIRECTION_HESSIAN_RESTORATION.md). The entire incoming marked-vacuum history is independent of the last prescribed outgoing links. Divide the signed and positive-angular input amplitudes by the same positive angular normalization, writing them \(\mu_0+\Delta,\mu_0\), with \(\mu_0(1)=1\) and \(\|\Delta\|_{\rm TV}\le\epsilon\). Define their outgoing densities \(p+r,p\) and the positive defect density \(h=K|\Delta|\) using the actual normalized Haar kernel. The result is volume-free for a fixed unit outgoing tangent \(A\) in link-color norm.

For real outgoing \(V\), extend \(V_e(z)=\exp(zA_e)V_e\) to complex \(z\), continuing the quaternion scalar-part function linearly on the complexification (not applying real-part conjugation to \(z\)). Let \(\phi(z)=\log(K(V(z)|H)/K(V|H))\) denote the analytic normalized-kernel exponent difference at a fixed incoming history \(H\), and \(s=\phi'(0)\). For \(|z|\le1\),
\[
 |\phi(z)-zs|\le e\kappa |z|^2/2 ,
\]
by the exponential Taylor remainder and \(\sum_e |A_e|^2=1\). The real Haar integration-by-parts moment estimate from the preceding note gives \(\int K(V|H)e^{s^2/(4\kappa)}dV\le\sqrt2\), uniformly in \(H\). Take \(\kappa>0\); the zero case has constant outgoing kernel. At each \(V\), let \(a_p(V)\) and \(a_h(V)\) be the posterior expectations of \(e^{s^2/(4\kappa)}\) in the two positive histories for \(p\) and \(h\), respectively. If \(h=0\), set \((h/p)a_h=0\). Then \(\int p a_p\le\sqrt2\) and \(\int h a_h\le\sqrt2\epsilon\).

Choose \(J\ge1,\ 0<\eta\le1/16\), and keep the event
\[
 a_p(V)\le e^J,\qquad (h/p)(V)a_h(V)\le\eta .
\]
Its complement has \(p\)-mass at most \(\sqrt2(e^{-J}+\epsilon/\eta)\). With \(X=s/(2\sqrt{\kappa J})\), posterior Hölder gives \(\mathbb E_p(e^{X^2}\mid V)\le e\) on this event, and the analogous posterior expectation for \(h\) is at most \(a_h^{1/J}\le a_h\). Put \(r_0=1/[64\max(1,2\sqrt{\kappa J})]\). For \(|z|\le r_0\), the pointwise Taylor bound gives \(|\phi(z)|\le (|X|+1)/64\).

Write \(p_z,r_z\) for the continued densities at \(V(z)\). Uniformly on the disk,
\[
 |p_z/p-1|\le \mathbb E_p[|\phi(z)|e^{|\phi(z)|}\mid V]\le4e/64<1/4,\qquad
 |r_z/p|\le 2(h/p)\,a_h\le2\eta .
\]
For the first inequality use \(|X|+1\le2e^{X^2/2}\) and \(e^{(|X|+1)/64}\le2e^{X^2/2}\); the second uses the dominated positive defect mixture. Thus neither the positive angular density nor the original signed density vanishes on this disk, and \(|r_z/p_z|\le (8/3)\eta\). The primitive analytic correction \(-\log(1+r_z/p_z)\) has modulus at most \(4\eta\) by its log series; any \(z\)-independent normalization does not affect derivatives. By Cauchy, all fixed-order derivatives \(j\ge1\) of the action difference along this fixed direction obey \(4\eta j!\,r_0^{-j}\).

The pointwise Cauchy bound can use \(4(h/p)a_h\) in place of \(4\eta\). Choosing \(\eta=1/16\) only to define the good set and integrating gives an all-fixed-orders bound \(4\sqrt2\,\epsilon j!r_0^{-j}\) on that common good set. For \(J=\log(1/\epsilon)\ge1\), the omitted positive-law mass is \(O(\epsilon)\).

When \(\epsilon=O(e^{-c\beta^2})\), choosing \(J\) of order \(\beta^2\) and \(\eta=e^{-c'\beta^2}\) with \(0<c'<c\) makes both the exceptional probability and each fixed-order error superpolynomial at \(\beta=4\log N\), for polynomially bounded \(\kappa\). Taking \(J\) fixed instead gives a disk of order \((1+\kappa)^{-1/2}\) at a fixed high positive-law probability. No division is asserted at prescribed atypical \(V\), and there is no simultaneous operator norm claim over directions chosen after seeing \(V\). This controls outgoing gauge-direction derivatives only, not incoming mass/coupling or arbitrary fermionic source derivatives, nor a tuned critical history.
