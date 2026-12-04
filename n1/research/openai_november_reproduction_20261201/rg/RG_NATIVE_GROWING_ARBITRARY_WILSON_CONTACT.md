# Growing, arbitrary-strength sparse Wilson clusters preserve the native AP mass contact

Retain the original \(4d\) Wilson–Majorana charge orientation, AP temporal seam, periodic spatial box, physical real \(m=\mu/N,\ |\mu|\le1\), and the original two independent onsite scalar bare-mass probes \(x,y\) at equal spatial coordinates, with \(d_{\rm time}(x,y)/N\in[\delta,1/2]\). The native sign is that of the Pfaffian cross Hessian, not the covariant scalar kinetic surrogate. Use the free results of RG_NATIVE_SPIN_RESOLVED_AP_CONTACT_SCALE and RG_NATIVE_WEAK_NONFLAT_WILSON_CONTACT:
\[
 \|G_0(u,v)\|\le C(1+d(u,v))^{-3},\qquad
 -H_0(x,y)\ge c_\delta N^{-6}.
\]
Here \(d\) is torus graph distance and the first bound keeps the AP image. All assertions below include the antipode.

The modified links are arbitrary genuine \(SU(2)\) elements in \(J\) disjoint clusters of diameter at most a fixed \(B_0\). Each cluster is at distance at least \(\delta' N\) from both probes. Take their pairwise distances at least \(R\ge2B_0+2\). There is a constant \(K_*\), depending on these fixed scales, such that for sufficiently large \(N\) and \(R\ge K_*N^{1/4}\) the native matrix \(D_U\) is invertible uniformly in all link values and all \(J\). Moreover
\[
 |H_U-H_0|\le C_{\delta,\delta',B_0}J N^{-9}.
\]
Increasing \(K_*\) if necessary, the strict native sign remains negative throughout the class, including when \(J=O(N^3)\) as allowed by packing. For \(J=o(N^3)\), the entire leading coefficient is unchanged. No stationarity, palindromicity, small amplitudes, commutation, or simultaneous diagonalization is used.

## Diagonal interfaces and original AP signs

Take mutually orthogonal coordinate embeddings \(E_i\) of endpoint spin/color blocks, absorb the coherent local AP seam sign for each cluster independently, and write \(V=\sum_i E_i B_i E_i^\dagger=E B E^\dagger\). Each \(B_i\) has uniformly bounded size and norm. The old bounded-cluster proof RG_NATIVE_BUFFERED_ARBITRARY_WILSON_CONTACT gives a uniform bound on the inverse of \(T_i=I+E_i^\dagger G_0 E_i B_i\), valid for all cluster positions and orientations. This uniformity is independent of \(J\): each block separately converges to its massless infinite-volume flat block on one of finitely many translated endpoint shapes. Its infinite-volume inverse exists for every actual bounded link pattern because a Woodbury zero would produce a nonzero \(\ell^2\) null vector of the massless covariant Wilson matrix; the real part is the positive covariant nearest-neighbor Laplacian, so the null vector would have constant pointwise norm on the connected lattice. Compactness of the genuine link parameters supplies a uniform diagonal inverse. No convergence rate or growing count enters this step.

## Four-dimensional packing and genuine cross-probe error

Take one representative per cluster. The representatives are \(R\)-separated. Balls of radius a fixed fraction of \(R\) about them are disjoint; actual lattice ball counts give
\(\#\{j:d(i,j)\le L\}\le C(1+L/R)^4\) for \(R\le L\lesssim N\) and \(J\le C(N/R)^4\) (the one-cluster case needs no spacing). Distances of endpoint pairs differ from representative distances by at most \(2B_0\); the same decay follows with an adjusted constant. Count representatives in the dyadic bands \(2^kR\le d<2^{k+1}R\). At fixed \(i\) their contribution to the kernel sum is at most \(C R^{-3}2^k\). Summing up to the torus diameter gives the **weighted row sum** \(C(R^{-3}+N/R^4)\), with the same column bound. This is stronger than bounding all \(J\) entries by the smallest spacing.

In the full Woodbury matrix \(T=I+E^\dagger G_0 E B\), multiply by the block diagonal \(T_i^{-1}\). The resulting off-diagonal matrix has block \(\ell^\infty\) and \(\ell^1\) norm at most \(C(R^{-3}+N/R^4)\); seam signs do not change block norms. Choose \(K_*\) so both norms are less than \(1/2\). Thus \(T^{-1}\) has bounded block \(\ell^\infty,\ell^1\) norms and, by the block Schur bound, bounded Hilbert norm independent of \(J\). The resolvent identity with the **true** perturbation is
\[
 G_U(x,y)-G_0(x,y)
  =-\big(G_0(x,\cdot)E\big)\,B\,T^{-1}
                    \big(E^\dagger G_0(\cdot,y)\big).
\]
The two external block vectors have Hilbert norms at most \(C\sqrt{J}N^{-3}\), since every cluster is macroscopically buffered from **both** probes. Hence the cross-propagator error is at most \(C JN^{-6}\) in both directions. The original factor \(1/2\) and spin/color trace defining the Majorana Hessian give the bound \(C(J N^{-9}+J^2 N^{-12})\). Packing and \(R\ge K_*N^{1/4}\) give \(J/N^3\le C K_*^{-4}\); this absorbs the quadratic error and, by increasing \(K_*\) against the actual free margin, proves the strict sign. All products retain both AP branches.

Equivalently one can use an arbitrary irregular cluster placement with directly bounded row and column decay sums instead of a uniform spacing, and replace \(JN^{-6}\) by the geometric mean of the actual two sums \(\sum_i(1+d(x,E_i))^{-6}\) and \(\sum_i(1+d(y,E_i))^{-6}\), times a fixed constant. A positive original mark supported on these fields preserves the pointwise lower sign margin times its mass. For a mark not supported there, no conclusion follows without control of the *original signed cross-contact* on the complement. This result is for one actual physical bare-mass contact, not the full electric/magnetic Ward reader, thermal gauge typicality, score, or a scalar replacement.
