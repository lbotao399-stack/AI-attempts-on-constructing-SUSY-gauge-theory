# Covariant spatial-band transport across one native time link

The [magnetic benchmark](HEAVY_SPIN_MAGNETIC_MAXWELL_BENCHMARK.md) suggests suppression of changed-source ultraviolet bands. A small thermal difference gap is not enough. In that same free benchmark for \(k=(k_1,0,0)\) write \(w=1-\cos k_1\). Then \(\cosh\omega=1+w\), \(\cosh E_f=5/4+w/[4(1/2+w)]\), equal at \(w=1/(2\sqrt2)\). Rounding the nonzero momentum to the mesh yields a gap \(O(1/N)\) without any small spatial Laplacian eigenvalue. The clover conversion between a transverse photon and gluino at this common momentum is nonzero, since the \(F_{12}\) symbol and a physical free spinor component are nonzero. The two-arc suppression in the benchmark is in their *absolute energies*, not this difference gap.

For the original compact fields identify adjacent slices by actual temporal adjoint links. Let \(T_i,T_i'\) denote their unitary spatial shifts after this identification. The scalar AP seam cancels in slice conjugation. Write \(D_i=T_i-I,\ D_i'=T_i'-I\), and \(W=\frac12\sum_i D_i^\dagger D_i,\ W'=\frac12\sum_i (D_i')^\dagger D_i'\). The actual shift discrepancy \(J_i=T_i'-T_i\) equals \((\operatorname{Ad}P_{0i}-I)T_i\) with the based temporal plaquette oriented by the chosen identification. Hence
\[
 W'-W=\tfrac12\sum_i[(D_i')^\dagger J_i+J_i^\dagger D_i].
\]
For \(P'=1_{[a,b]}(W')\), \(Q=1_{[0,d]}(W)\) with \(a>d\), differentiating \(e^{-sW'}P'Qe^{sW}\) and integrating gives the exact divided-difference formula
\[
 P'Q=\int_0^\infty e^{-sW'}P'(W'-W)Qe^{sW}\,ds .
\]
The spectral separation gives decay \(e^{-(a-d)s}\). Because the direct-sum gradient maps restricted to their bands have norms at most \(\sqrt{2b}\), \(\sqrt{2d}\), respectively,
\[
 \|P'Q\|\le
 \frac{\sqrt{2b}+\sqrt{2d}}{2(a-d)}
 \left(\sum_i\|J_i\|^2\right)^{1/2}.
\]
Thus when the bands are separated at comparable scale \(\Lambda^2\) the bound loses one power of \(\Lambda\) rather than two. The exact form retains mixed-plaquette-weighted source rows and is available before taking sup norms. It is not a small bound on physical \(\Lambda\sim1/N\) at logarithmic coupling, and does not yield independent successive band transitions in the actual signed current.

For an actual complete pre-propagation marked band \(J\), the positive transfer spectral pair with energy \(E_u+E_v\ge h\) loses at most a factor \(e^{-rh}\) when bounded by the same band's shortened-arc squared norm, shortening both exponents by at least \(r\) (factor each exponential separately). A candidate integrated supplier must control both low-*sum*-energy overlap and the band-sensitive shortened-arc norms relative to the unchanged full current. Neither follows from the uniform adjacent-slice sup bound or absolute kinetic means. The Ward sign remains open.
