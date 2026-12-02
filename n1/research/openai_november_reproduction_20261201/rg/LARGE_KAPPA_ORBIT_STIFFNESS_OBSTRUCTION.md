# A large-kappa obstruction in the flat gauge-orbit reduction

The [exact orbit-spin decomposition](FLAT_SCORE_GAUGE_ORBIT_REDUCTION.md) leaves an integral over the reweighted predictor geometry. The following positive gauge-invariant comparator shows that one cannot bound its conditional curvature-weighted absolute moments uniformly for all predictors merely by taking large final \(\kappa\).

Take the incoming probability supported on the gauge orbit of identity on a four-dimensional torus of coarse side \(M\ge5\). Its orbit posterior at outgoing identity is the ordinary SU(2) ferromagnet with quaternions \(g_x\) and Gibbs weight \(\exp(-\kappa E)\), where
\[
 E=\sum_{(x,y)}(1-\Re(g_x\overline g_y))=\tfrac12\sum_{(x,y)}|g_x-g_y|^2 ,
 \qquad n=M^4 .
\]
The posterior denominator is at least \(\exp[-C n\log(2+\kappa)]\) for \(\kappa\ge1\): force all spins into the same radius \(\kappa^{-1/2}\) Haar ball, whose per-spin probability is bounded below by \(c\kappa^{-3/2}\), and \(E\le C n/\kappa\) there. Hence \(\Pr(E\ge u)\le\min(1,\exp[C n\log(2+\kappa)-\kappa u])\), so \(\mathbb E E\le C n\log(2+\kappa)/\kappa\) and \(\mathbb E E^2\le C n^2\log^2(2+\kappa)/\kappa^2\).

For any divergence-free unit link/color direction \(A\), its score pairing with the imaginary part of \(g_x\bar g_y\) has a purely quadratic bound. Write \(g_x=\bar m+\delta_x\), where \(\bar m\) is the site arithmetic mean (not quaternion conjugation). Its constant contribution is real. The two linear imaginary terms are a site gradient because \(\bar m\,\overline{\delta_y}\) and \(\delta_y\overline{\bar m}\) are quaternion conjugates; their contraction with a divergence-free \(A\) is zero. Cauchy and the graph Poincaré inequality give
\[
 \left|\sum_e A_e\cdot\Im(g_x\bar g_y)\right|
 \le \left(\sum_e|\delta_x|^2|\delta_y|^2\right)^{1/2}
 \le C\sum_x|\delta_x|^2\le C M^2 E .
\]
The periodic Poincaré bound follows from the first nonzero graph eigenvalue \(4\sin^2(\pi/M)\). Therefore \(\widehat C_T(q)\le C M^{12}\log^2(2+\kappa)/\kappa^2\) for each axis Fourier mode using the corresponding normalized transverse direction. A complex Fourier direction is equivalently its real/imaginary pair.

The exact longitudinal Ward constraint for this invariant law gives \(\widehat C_L(q)=m_b/\kappa\) at each \(q\ne0\), where \(m_b=\mathbb E\Re(g_x\bar g_y)=1-O(\log(2+\kappa)/\kappa)\) by edge symmetry. Thus jointly along \(M^{12}\log^2(2+\kappa)=o(\kappa)\), \(\kappa(\widehat C_L-\widehat C_T)\to1\). At zero momentum the two entries agree by rotation. With \(q=2\pi/M\), the exact cosine kernel inequality implies
\[
 \sum_r r_\nu^2|C_L(r)-C_T(r)|\ge
 \frac{2-o(1)}{\kappa |e^{2\pi i/M}-1|^2}.
\]
This is inconsistent with any uniform-in-\(M\) \(O(1/\kappa)\) bound for absolute second moments over all incoming predictor laws. It also yields transverse stiffness of order \(\kappa/|e^{iq}-1|^2\), not an outgoing local curvature term with bounded coefficient on this sequence. The example is compatible with fine periods \(N=M3^d\) and \(\kappa\asymp\log N\), e.g. \(M\asymp d^{1/13}\). It is neither the original Wilson incoming law nor a no-go for its averaged stiffness. To use the orbit reduction in the native regime one needs actual reweighted-geometry control or a cancellation between orbit geometries, not just predictor-uniform low-temperature spin clustering.
