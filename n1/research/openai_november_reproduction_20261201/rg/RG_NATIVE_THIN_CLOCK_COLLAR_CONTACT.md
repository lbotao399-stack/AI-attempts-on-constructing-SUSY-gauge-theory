# Native Wilson AP cross contact: constant spacing on a thin clock collar

Fix the original Wilson–Majorana AP operator \(D_U\) at real \(m=\mu/N,\ |\mu|\le1\), and original distinct on-site mass probes \(x,y\) at equal spatial site and clock distance in \([\delta N,N/2]\). Use the established flat estimates \(-H_0(x,y)\ge c_\delta N^{-6}\), \(\|G_0(u,v)\|\le C(1+d(u,v))^{-3}\), and the uniform single-cluster inverse of RG_NATIVE_GROWING_ARBITRARY_WILSON_CONTACT. Fix collar thickness \(T\) and cluster diameter \(B_0\), independently of \(N\). Let all varied-link endpoints lie on a consecutive time collar of thickness \(T\), and have distance at least \(\delta'N\) from both probes. The cluster spatial representatives are \(R\)-separated, \(R\ge R_*(T,B_0,\delta,\delta')\) a constant. Permit arbitrary genuine \(SU(2)\) links on the clusters, without any time symmetry or commuting hypothesis. All results are for sufficiently large \(N\).

Then the native \(D_U\) is invertible and the native Pfaffian mass cross contact has
\[
 |H_U-H_0|\le C JN^{-9},\qquad -H_U\ge \tfrac12 c_\delta N^{-6}.
\]
In particular a collar can accommodate order \(N^3\) clusters at constant sufficiently large spacing. Unlike summing absolute norms of free hops in three dimensions, the argument imposes no logarithmically growing separation. This is a deterministic result for the stated support, not a typicality statement, the complete electric/magnetic Ward observable, a tuned RG trajectory, or a score change.

## The AP inverse restricted to a clock collar

Choose a coherent lift of the collar across the AP seam, if necessary using a diagonal sign on its clock slices. Fourier transform only in space. With periodic spatial momentum \(k\), AP temporal momentum \(p=(2n+1)\pi/N\), put
\[
 A=m+1-\cos p+\sum_i(1-\cos k_i),\quad
 S=A^2+\sin^2p+\sum_i\sin^2 k_i.
\]
The exact inverse symbol is \((A-i\gamma_0\sin p-i\sum_i\gamma_i\sin k_i)/S\). Near the origin \(S\ge c(p^2+|k|^2)\) by the sine terms; away from it compactness and the no-doubler Wilson mass give the same bound with adjusted \(c\). Let \(a=\max(|k|,N^{-1})\); because the AP grid has \(|p|\ge \pi/N\), \(S\ge c(p^2+a^2)\) uniformly. The apparent temporal gamma singularity is removed by explicit \(p\mapsto-p\) pairing: for clock difference \(d_t\) the paired numerator is proportional to \(\sin p\sin(d_t p)\), bounded by \(T p^2\). The fixed point \(p=\pi\), if present, gives zero. The other numerators are bounded by \(C(p^2+a)\), using the bounded Brillouin cube and \(|m|\le N^{-1}\). The discrete midpoint sum \(N^{-1}\sum_p a/(p^2+a^2)\le C\): for \(|p|\le a\) use the count \(O(Na)\), and for \(2^j a<|p|\le 2^{j+1}a\) use the count \(O(N2^ja)\) and geometric decay \(O(2^{-j})\). The normalized sum of \(p^2/(p^2+a^2)\) is at most one. Thus every clock block has bounded multiplier, uniform over \(k,N,\mu\); the entire restricted inverse has operator norm \(C_T\). The pairing retains both physical AP images and is not an absolute pointwise kernel estimate.

For one spatial unit difference the free kernel obeys \(\|\Delta_i G_0(u,v)\|\le C(1+d(u,v))^{-4}\). Indeed the existing AP dyadic inverse proof applies with the multiplier \(e^{ip_i}-1\): on a shell of radius \(s\), its product with the inverse has \(j\)-th derivative bounded by \(C_j s^{-j}\). Fourier decay is then \(C_Ls^4(1+s|z|)^{-L}\); AP periodization followed by \(L>4\) gives the claim including wraparound. Coherent time signs are unchanged by spatial translations.

## From collar operator norm to an irregular cluster matrix

Use the endpoint embedding \(E\), with the interface grouped by clusters. For each marked endpoint \(u\), spatially average it over the cube \(u+[-r,r]^3\) at its own time, \(r=\lfloor R/100\rfloor\), with cardinality \(v_r=(2r+1)^3\); restrict \(R\) below a fixed fraction of \(N\), the bounded-cluster-count case at larger spacing being immediate from pointwise decay. Call the resulting embedding \(F\). The averaged supports of distinct clusters are disjoint for \(R\) large compared with \(B_0\); within one cluster there are boundedly many cubes. Cauchy–Schwarz on the bounded overlap gives \(\|F\|\le C_{B_0}v_r^{-1/2}\). Consequently \(\|F^\dagger G_0F\|\le C_{T,B_0}R^{-3}\), with the same order after deleting its diagonal blocks (the maximum norm of the diagonal blocks is at most the full norm).

For off-diagonal endpoints in clusters \(i,j\), telescope spatial displacements along unit steps in both averaging variables. All displaced distances remain comparable to the spatial representative distance \(d_{ij}\), since each cluster has bounded diameter and \(6r+2B_0<R/2\) after fixing \(R_*\). The off-diagonal difference between \(E^\dagger G_0 E\) and \(F^\dagger G_0 F\) therefore has block norm at most \(C R(1+d_{ij})^{-4}\). Three-dimensional packing yields at most \(C 2^{3k}\) representative centers in the dyadic band \(2^kR\le d_{ij}<2^{k+1}R\); both row and column sums are at most
\[
 C R\sum_{k\ge0}2^{3k}(2^kR)^{-4}\le C R^{-3}.
\]
Schur's bound controls the difference in Hilbert norm. Combining with the averaged operator, the true off-diagonal interface has norm \(C_{T,B_0}R^{-3}\), not the \(R^{-3}\log N\) of an absolute sum at decay power three. Neither equal orientation nor any regular grid of centers is necessary.

## Physical normalization, sign, and scope

For \(V=E B E^\dagger\), use the established uniformly invertible interface blocks \(I+(E^\dagger G_0 E)_{ii} B_i\), multiply by their direct-sum inverse, and use the off-diagonal operator bound to make the remaining Neumann factor smaller than \(1/2\). Thus \(T_{\rm int}=I+E^\dagger G_0 E B\) and \(D_U\) invert uniformly at the level needed for the original Woodbury formula. Both external free block vectors at \(x,y\) are \(O(\sqrt JN^{-3})\) by their actual macroscopic buffers. Hence each directional cross propagator changes by at most \(C J N^{-6}\). The original Hessian orientation \(H_U=\tfrac12\operatorname{tr}[G_U(x,y)G_U(y,x)]\) gives error bounded by \(C(JN^{-9}+J^2N^{-12})\). Packing gives \(J\le C(N/R)^3\), so the squared term is absorbed and increasing the constant \(R_*\) makes the Hessian error at most half the actual flat negative margin. If \(J=o(N^3)\), the native flat leading coefficient is unchanged; for fixed density below the spacing threshold, only the strict margin and relative error of order \(R^{-3}\) follow. The original signs, contact sources, and link dependence remain fixed. Complement contributions and a signed exterior-law estimate are not supplied here.

The exact finite-field replay checks AP Fourier pairing, the finite-difference multiplier, and the two-sided spatial averaging duality using the actual Wilson inverse scalar and gamma components. It passes 5,460 exact comparisons on 36 fixtures. This tests the finite algebra underlying the proof; the uniform estimates are proved above, not extrapolated from a numerical fit.
