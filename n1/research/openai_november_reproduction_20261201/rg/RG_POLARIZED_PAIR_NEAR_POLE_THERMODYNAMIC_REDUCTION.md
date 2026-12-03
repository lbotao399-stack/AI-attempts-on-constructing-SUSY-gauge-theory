# Thermodynamic compression for the localized polarized fixture at the running mass

For the explicit finitely supported [nonaligned pair and reflected Cartan exterior](RG_POLARIZED_PAIR_NATIVE_PF_N36_OUTWARD.md), freeze the same finite pattern as \(N\) increases (odd/even seam restrictions as in the fixed AP setup). The fixed-dimensional charged projection can be compared to the free **massless infinite-volume** inverse without assuming a uniform spectral gap. For the original free Wilson symbol, with \(u_\mu=1-\cos p_\mu\),
\[
 D_0^\dagger D_0=m^2+2(m+1)\sum_\mu u_\mu+2\sum_{\mu<\nu}u_\mu u_\nu
 \ge m^2+c|p|^2\qquad(m\in[-1/2,0]).
\]
The finite AP mesh excludes \(p=0\), and the 4D sum of \(|p|^{-2}\) is uniformly bounded. The resolvent identity thus bounds each fixed-displacement compressed entry \(|K_N(m)-K_N(0)|\le C|m|\). At zero mass, the order-one inverse singularity and the order-two derivative singularity are integrable in four dimensions. Split the mesh into a central cell and lattice shells; outside the center the gradient quadrature estimate is \(O(N^{-1})\), while the central integral and its AP cell contribution are \(O(N^{-3})\). The same bound holds with the bounded fixed-displacement Fourier factor kept. Hence
\[
 K_N(-12/(25\beta_N))=K_\infty(0)+O(\beta_N^{-1}+N^{-1})
\]
in any norm of the fixed projected matrix. If the limiting \(M_\infty=I+K_\infty\Delta\) is invertible and the limiting mixed trace is strictly positive by interval, this proves eventual positivity of the **same localized** near-pole fixture (not its prevalence or contribution to the prescribed Ward current).

For the numerical checkpoint, integrate the temporal free frequency analytically: if \(B>2a>0\), the scalar temporal coefficient at separation \(r\) is \(\rho^{|r|}/\sqrt{B^2-4a^2}\) with \(\rho=2a/(B+\sqrt{B^2-4a^2})\). This leaves a 3D integral for the fixed compressed blocks. An independent triangular solve on a \(48^3\) spatial midpoint replay gave \(\|M^{-1}\|_\infty\simeq1.865935,\ \|K\|_\infty\simeq.821501,\ \|G_{\rm loc}\|_\infty\simeq.822294\), inverse residual \(4.03\cdot10^{-16}\) on the numerical matrix, \(H_{st}\simeq+.02397577516\), and a real positive numerical charged determinant \(\simeq .50972536660\). Reflection gives zero first derivatives and the corresponding first coefficient would be \(\simeq.03173\). These values supersede an invalid preliminary matrix solve, but the **continuum kernel quadrature error is not enclosed**. To certify the eventual limit, enclose the singular central spatial region analytically and propagate directed integration error for the complement through the residual and determinant bounds. No sign or score is asserted at the running mass here.
