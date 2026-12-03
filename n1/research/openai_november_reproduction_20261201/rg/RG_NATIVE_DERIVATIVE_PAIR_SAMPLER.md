# Sample the normalized mass derivative through undivided confluence

Use the original Ward columns with \(s=-Rc+y\tau\), \(D=\det(c,\tau)\), and hold bare \(\beta_N\) fixed. Choose independent pilot values \(R_0,y_0,\kappa\) and form at the one-history level
\[
 E=s'+R_0 c'-y_0\tau'+\kappa c .
\]
Keep the complete derivative contacts and no derivative of the proposal. Since \(d(\det(\tau,\tau))/dm=0\), the exact correction is
\[
 R'-\kappa=\frac{\det(\tau,E)-(R_0-R)\det(\tau,c')+(y_0-y)\det(\tau,\tau')}{D}.
\]
Joint distinct-history U-stat intervals under the common positive proposal assess the displayed determinants and native mixing ratios. Only the determinants have unbiased estimators; the final division requires a denominator interval excluding zero. Near a certified root \(R_0=0\) with small interval for \(R\) can be advantageous. Changing the mass source, dropping derivative contacts, or using a Pfaffian inverse across zeros is a different calculation.

For fixed exterior \(V\) of one link, replace an importance-weighted row \(f/h\) by the exact conditional mean \(\int e^{\kappa(V)\cdot q}f(q,V)dq/\int e^{\kappa(V)\cdot q}h(q,V)dq\). The combined numerator is an original finite signed polynomial in the active link, so the [native radial moments](../ward_mass/WARD_RADIAL_FRACTION_FREE_STAPLE_FIXTURE.md) give certified conditional integration. Pay the denominator with an approximation to the actual positive envelope \(h\), including absolute value where needed. This is Rao–Blackwellization with respect to the actual proposal. Because distinct histories stay independent and the kernel is bilinear, it equals conditioning both slots of the symmetric kernel on their two exteriors. The variance decreases exactly by
\[
 \frac4M\mathbb E\operatorname{Var}(\psi\mid V)
 +\frac2{M(M-1)}\mathbb E\operatorname{Var}(h_2\mid V,V'),
\]
where \(\psi,h_2\) are its two centered Hoeffding projections. These identities do not assume useful signal-to-noise. For midpoint reflection, symmetrize the proposal first; then averaging the full kernel under \((U,U')\mapsto(\Theta U,\Theta U')\) removes its odd part by orthogonal projection, without assuming separate reflection of each sampled source. No physical derivative interval at the required scale has been computed.
