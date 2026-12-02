# Full-spin flat AP benchmark and exterior detour cost

On an exactly flat commuting toron at \(m=-1/2\), let \(d_i=1-\cos p_i\) for the effective spatial momenta, \(B=1/2+\sum_i d_i\), \(S^2=\sum_i\sin^2p_i\). The **full-spin** Wilson square has time symbol \(2B(\cosh E-\cos\omega)\), with
\[
\cosh E=\frac{B^2+1+S^2}{2B}=\frac{5/4+3\sum_i d_i+2\sum_{i<j}d_i d_j}{1+2\sum_i d_i}\ge5/4.
\]
Therefore \(\rho=e^{-E}\le1/2\), attained for the spatial zero mode. In a temporal pullback frame the circle propagator of \(D^\dagger D\) is the image sum
\[
\frac{1}{2B\sinh E}\sum_{k\in\mathbb Z}(-\mathcal H)^k\rho^{|t+kN|}
\]
where \(\mathcal H\) is the unitary adjoint temporal holonomy (inverse it if using the opposite pullback convention). Multiplication by the local \(D^\dagger\) gives the complete inverse with both AP arcs retained. The absolute sum is at most \((\rho^t+\rho^{N-t})/[2B\sinh E(1-\rho^N)]\); it avoids the singular scalar time-first pivot.

A deterministic comparison with an arbitrary rough exterior can be made on the uniformly positive full-spin repairs of [the halo localization result](HEAVY_WILSON_LOW_PROJECTOR_HALO.md). Let \(L_0,L_1\) be uniformly bounded, finite-range, uniformly gapped positive operators, agreeing in the interior after one common gauge frame. Enlarge the changed set by one interaction range so the difference has both indices in the exterior \(Q\). Uniform Combes–Thomas bounds give \( |L_i^{-1}(x,y)|\le C e^{-\alpha d(x,y)}\). For local source endpoints \(a,b\), set
\[
d_{\rm detour}=\inf_{x\in Q}\{d(a,x)+d(x,b)\}.
\]
The resolvent identity is an exterior-only sum \(L_1^{-1}(a,x)(L_0-L_1)(x,y)L_0^{-1}(y,b)\), with \(d(x,y)\) bounded by the interaction range. For each \(\alpha'<\alpha\) extract \(e^{-\alpha'd_{\rm detour}}\), absorb the bounded interaction range, and sum the remaining positive exponential using finite lattice degree and polynomial volume growth. This proves a uniform absolute entry bound \(C_{\alpha'}e^{-\alpha'd_{\rm detour}}\) with no exterior cardinality factor. Finite source stencils apply by summing their original coefficients. The strictly positive repairs are essential; this comparison does not discard or bound the separate saturated cofactor halo term at true Pfaffian zeros.

For endpoints at the same spatial site and separated by \(t\le N/2\), if \(Q\) lies outside a spatial cylinder of radius \(R\), \(d_{\rm detour}\ge t+2R\) for nearest-neighbor graph distance, up to a fixed stencil correction. Even comparison to the flat zero-momentum temporal scale \(2^{-t}\) using only this bound requires \(2\alpha'R-(\log2-\alpha')t\) large if \(\alpha'<\log2\). At \(t=N/3\) a sublinear cylinder does not pay such a relative certificate. The flat signal is a benchmark only; the original interacting current scale can be different. This explains why absolute exponential localization alone cannot substitute for a current-weighted comparison along the full trajectory.

For very small uniform adjoint plaquette chord \(\epsilon\), a direct full-spin check at this mass also retains the positive spatial and temporal Laplacians. Write \(d_\mu=1-(V_\mu+V_\mu^\dagger)/2\), \(s_\mu=(V_\mu-V_\mu^\dagger)/(2i)\) for the AP covariant shifts and \(A_\mu=1-V_\mu\). Each mixed-direction shift commutator has norm at most \(\epsilon\). In \(D^\dagger D\), the independent-direction part is \(1/4+\sum d_\mu+\sum_{\mu<\nu}\{d_\mu,d_\nu\}\); the remaining commutators cost at most \(6\epsilon+12\epsilon\). The identity
\[
d_\mu d_\nu=\tfrac12 A_\mu^\dagger d_\nu A_\mu+\tfrac12 A_\mu^\dagger[A_\mu,d_\nu]
\]
has a positive first term; the second has norm at most \(\epsilon\). Taking Hermitian parts yields \(D^\dagger D\succeq(1/4-30\epsilon)I+\sum d_\mu\). This estimate uses the complete spin operator and the AP seam. Nonadmissible histories cannot simply be dropped.
