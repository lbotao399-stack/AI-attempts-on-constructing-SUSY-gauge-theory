# The first running-mass correction to the original one-loop scalar

Keep the same original Wilson–Majorana one-loop amputated inverse scalar, adjoint \(C_A=2\), periodic gauge loop momenta (zero removed) and external AP momentum \(p=(\pi/N,0,0,0)\) as in the [thermal calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/one_loop_thermal_scalar.md). Write its coefficient of \(g^2\) as \(c_{W,N}(m,\xi)\) in fixed covariant gauge \(\xi\), and \(c_W\) for the massless infinite-volume value. Then
\[
 c_{W,N}(m,\xi)=c_W+
 \frac{C_A(3+\xi)}{8\pi^2}m\log(1/|m|)
 +O_\xi(|m|+\log(2N)/N),
 \qquad 0<|m|\le\tfrac12 .
\]
In particular at \(m=-b/\beta_N\), \(g_N^2=4/\beta_N\), the first mass-dependent logarithm in the one-loop **contribution to the bare scalar**, for fixed \(b>0\), is \(-C_A(3+\xi)b\log\beta_N/(2\pi^2\beta_N^2)\). This is not the full order-\(g^4\) critical mass or a physical gauge-invariant Ward coefficient.

For the proof first put external \(p=0\) in the *infinite-volume integrand*. Let \(h^2=\sum_\mu \widehat k_\mu^2\), \(W=h^2/2\), \(S=\sum_\mu\sin^2 k_\mu\), \(d_m=(m+W)^2+S\), \(d_0=W^2+S\), and \(U_0=W(4-W)-S\). With \(C_A\) removed, the change in the Feynman-gauge integrand is exactly
\[
 \frac{m(4-W)}{h^2d_m}
 -\frac{(2mW+m^2)U_0}{h^2d_m d_0}.
\]
The tadpole is unchanged. For the longitudinal covariance use \(V(\widehat{k})=-iD_0(k)\). The spin trace of \(D_0D_m^{-1}D_0\) is \(W-m+m^2(m+W)/d_m\), so the longitudinal change is
\[
 -(1-\xi)\frac{m(d_0+mW)}{h^4d_m}.
\]
This derivation holds for both signs of \(m\), with no use of an on-shell gauge-variant pole matching.

For small \(r=|k|\), \(h^2=r^2+O(r^4)\), \(W=r^2/2+O(r^4)\), \(d_0=r^2+O(r^4)\), \(U_0/d_0=O(1)\), and \(d_m=m^2+r^2+O(|m|r^2+r^4)\), comparable to \(m^2+r^2\). The second Feynman term has integrated absolute value \(O(|m|)\), including the \(m^2\log(1/|m|)\) term. The first and longitudinal terms together differ in \(L^1\) on a fixed ball from \((3+\xi)m/[r^2(r^2+m^2)]\) by \(O_\xi(|m|)\), using the relative denominator error \(O(|m|+r^2)\). Outside the ball everything is smooth with a uniform mass derivative. The four-dimensional radial integral with surface normalization \(1/(8\pi^2)\) gives the displayed \(m\log(1/|m|)\) coefficient.

To pass to the finite thermal grid, the above \(p=0\) scalar integrands have gradient bounded by
\[
 C_\xi\big[r^{-3}+|m|/(r^3(m^2+r^2))\big].
\]
This follows by differentiating the explicit expressions; for example derivatives of \(d_m\) are \(O(r)\), and \(r^2/d_m\) stays bounded. Off the finitely many origin-adjacent cells, the displacement times the summed derivative bound is \(O(1/N)\) since \(\int_0^1 |m|/(m^2+r^2)dr\le\pi/2\). The origin-cell contribution of the mass term is at most \(C|m|\log(1+h_{\rm grid}^2/m^2)=O(h_{\rm grid})\), \(h_{\rm grid}=2\pi/N\); other origin-cell pieces are \(O(h_{\rm grid}^2)\). Moving the external momentum in the actual sum costs \(O_\xi(\log(2N)/N)\): \(|p|\le r/2\), the Wilson resolvents are \(\le C/r\) uniformly in this mass window, and their difference costs \(O(|p|/r^2)\). This does not replace the original AP external momentum in the finite coefficient.

At exactly \(m=0\) one can sharpen the finite error to \(O_\xi(N^{-2}\log(2N))\). The scalar spin numerators before the \(p\)-derivatives are \(O(r^2)\): the Wilson scalar part is \(O(r^2)\) and any term involving the vector part uses a sine from a vertex. The first and second \(p\)-derivatives of the numerator are \(O(r)\) and \(O(1)\); the scalar denominator is \(O(r^2)\) with derivatives \(O(r),O(1)\). The scalar second \(p\)-derivative, including the gluon propagator, is \(O_\xi(r^{-4})\). The complete grid sum is even in \(p\) by simultaneous momentum inversion, so its first derivative drops. At \(p=0\), midpoint symmetry of the grid cells replaces the first-gradient integration bound by \(O(h_{\rm grid}^2\sum r^{-4}/N^4)\); the finite origin cells again contribute \(O(h_{\rm grid}^2)\). Neither improved perturbative rate supplies the uniform interacting remainder on the same signed RG history.
