# Massive resolvent whitening on a nonflat near-Coulomb chart

For the [massive covariant row dresser](ODD_MASSIVE_RESOLVENT_DRESSER_CONSTANT_LINK_TEST.md), let \(A=\Delta_R+L^{-2}\) on a periodic spatial slice. For a unit root color \(v\), the whitening form is \(v^\ast M v=\|A^{-1}\delta_{a,v}\|_2^2\). Fix a gauge on a block around \(a\) and assume, on a smooth bump and its one-link collar, pointwise
\[
 \max_{y\sim x}\|I-R_{xy}\|\le C/L,\qquad
 \left\|\sum_{y\sim x}(I-R_{xy})\right\|\le C/L^2 .
\]
The second condition is approximate discrete Coulomb control of the skew link divergence: at the first bound the symmetric part of \(I-R\) is already quadratic in the distance to identity. No commutativity of the links or vanishing curvature is required.

Choose \(u_v(x)=\chi((x-a)/L)v\) supported in the block, \(\chi(a)=1\). The scalar Laplacian of the bump is \(O(L^{-2})\) per site. Expanding
\[
 \Delta_R u_v=(\Delta_I\chi)v+\chi\sum_{y\sim x}(I-R_{xy})v
     +\sum_{y\sim x}(\chi(y)-\chi(x))(I-R_{xy})v
\]
shows the full \(Au_v\) is \(O(L^{-2})\) on \(O(L^3)\) sites, so \(\|Au_v\|_2^2\le C'/L\). Since \(\langle A^{-1}\delta_{a,v},Au_v\rangle=1\), it follows that \(M\succeq c L I\). Domination by the scalar positive massive Green row gives \(M\preceq C L I\) for \(1\ll L\lesssim N\). The previous exponential tail estimate after whitening applies on these charts. This supplies a local link criterion, not an inference from a plaquette-only event or a source-weighted probability statement; deriving such charts, their native kinetic covariance and the real AP two-time lower bound remains open.
