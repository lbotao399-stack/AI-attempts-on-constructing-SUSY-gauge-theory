# Infrared-shell budget of the original one-loop gluino mass

Keep the original one-loop mass coefficient \(c_W\) in the [counterterm calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/one_loop_mass.md), including its factor two from adjoint color. Let \(c_W^{<\rho}\) be its contribution from the exact momentum ball \(|\widehat k|\le\rho\), \(0<\rho\le1\). The contribution satisfies
\[
 \left|c_W^{<\rho}-\frac{3\rho^2}{8\pi^2}-\frac{\rho^4}{128\pi^2}\right|
 \le \frac{\rho^6}{48\pi^2}.
\]
In particular this infrared *momentum* tail is quadratic in the inverse length, rather than the \(O(L^{-1})\) boundary loss of the [spatial-cell mass trace](spatial_block_one_loop_mass.md). These are different elimination geometries.

To see the bound, use \(q_\mu=\widehat k_\mu=2\sin(k_\mu/2)\), \(r=|q|\), \(\theta=q/r\) and \(Q=\sum_{\mu<\nu}\theta_\mu^2\theta_\nu^2\in[0,3/8]\). The two denominators are \(r^2\) and \(r^2+\tfrac12 r^4 Q\). Thus the unweighted integrand is \(6/r^2-2Q+Q^2r^2/(1+r^2Q/2)\). The momentum Jacobian is \(J=\prod_\mu(1-q_\mu^2/4)^{-1/2}\). The logarithmic series gives \(0\le\log J-r^2/8\le r^4/48\) for \(r\le1\), hence \(0\le J-1-r^2/8\le r^4/25\). Multiplying the integrand by \(J\) now gives \(6/r^2+3/4-2Q\), with absolute pointwise error at most \(r^2\). For the uniform unit sphere in four dimensions \(\mathbb E(\theta_i^2\theta_j^2)=1/24\) for \(i\ne j\) and hence \(\mathbb E Q=1/4\). The surface normalization \(2\pi^2/(2\pi)^4=1/(8\pi^2)\) gives the displayed integral.

For a ratio-three momentum decomposition, on the actual single continuum Brillouin zone the shell between \(\rho/3\) and \(\rho\) supplies
\[
 \frac{3(1-3^{-2})\rho^2}{8\pi^2}
 +\frac{(1-3^{-4})\rho^4}{128\pi^2}
\]
up to \((1-3^{-6})\rho^6/(48\pi^2)\), integrating the same remainder on the annulus rather than subtracting unrelated readings. The perturbative mass contribution in bare \(g_N^2=1/\log N\) units is obtained by multiplying by \(g_N^2\). Equivalently, in \(\beta_N=4\log N\) units multiply the coefficient by four. For example dropping the formal low modes at momentum radius \(1/\log N\) changes that local one-loop mass only at order \((\log N)^{-3}\).

One may periodize this *same integrand* on the periodic gauge grid at spacing \(h=2\pi/N\), omitting the single zero vector. Its normalized Riemann sum on the ball differs from the integral by \(O(h\rho+h^2)\): on the finitely many cells adjoining the origin use the \(C/|k|^2\) bound and their \(O(h^4)\) volumes; elsewhere the gradient is \(O(|k|^{-3})\), whose four-dimensional integral to radius \(O(\rho)\) is \(O(\rho)\). The indicator disagreement is confined to an \(O(h)\)-thick spherical boundary collar (the exact sine coordinate is uniformly bilipschitz here); for \(\rho\gtrsim h\) its integral is \(O(h\rho)\). When \(\rho=O(h)\) both sum and integral are \(O(h^2)\). This is not an identification with the complete finite AP external-momentum coefficient, which involves the shifted fermion momentum.

This calculation separates one explicit geometric infrared error from the missing interacting normalized-source remainder, without assuming that sharp momentum cuts supply a local Wilson RG map. It neither locates the tuned mass via a long physical Ward clock nor crosses a proof gate.
