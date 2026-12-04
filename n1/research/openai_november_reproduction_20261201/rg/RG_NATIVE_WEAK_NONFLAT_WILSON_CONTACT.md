# Native AP Wilson mass-contact stability on weak nonflat histories

Use the same real mass \(m=\mu/N,\ |\mu|\le1\), even \(N\ge4\), 4D fine Wilson–Majorana AP time boundary, and independent on-site bare scalar mass insertions as RG_NATIVE_SPIN_RESOLVED_AP_CONTACT_SCALE. Spatial sides are periodic. Fix sites \(x,y\) at equal spatial position with \(t/N\in[\delta,1/2]\), \(\delta>0\). For any genuine static or time-dependent \(SU(2)\) links \(U\), let \(D_U\) be the original fine adjoint Wilson Dirac operator. Write \(D_0\) for its flat-link operator at the same real mass (not zero mass), \(V=D_U-D_0\), \(G_U=D_U^{-1}\), and
\[
 H_U(x,y)=-\partial_{m_x}\partial_{m_y}\log|\operatorname{Pf}(CD_U)|
          =\tfrac12\operatorname{tr}\big[G_U(x,y)G_U(y,x)\big].
\]
Use local two-sided derivatives at the fixed field, where the Pfaffian is nonsingular. The result does not approximate this genuine Wilson contact by a scalar kinetic term.

**Theorem.** If in a periodic site gauge the genuine adjoint links obey \(\eta=\sup_e\|\operatorname{Ad}U_e-I\|_{\rm op}\le\varepsilon_\delta/N\), with sufficiently small fixed \(\varepsilon_\delta>0\), then \(D_U\) is invertible and
\[
 |H_U(x,y)-H_0(x,y)|\le C_\delta (N\eta)N^{-6},\qquad
 -H_U(x,y)\asymp_\delta N^{-6}.
\]
All orientations, link directions, noncommutativity, volume, and time dependence within this global bound are allowed. The estimate includes the antipodal clock. If \(N\eta\to0\), the native flat continuum coefficient of \(N^6H_0\) is unchanged. In particular this is a fixed-field comparison for genuinely nonflat gauge fields, not a concentration assertion about interacting gauge law.

## Flat AP kernel, pointwise up to the lattice scale

Let \(d\) be cyclic \(\ell^1\) distance on the four-torus and use an unnormalized lattice sum for induced row/column block norms. The original AP kernel satisfies
\[
 \|G_0(u,v)\|\le C(1+d(u,v))^{-3},\qquad
 \sup_u\sum_v\|G_0(u,v)\|+\sup_v\sum_u\|G_0(u,v)\|\le CN. \tag{1}
\]
Here is a proof retaining the AP images. The free symbol is
\(D_0(p)=m+\sum_{\rho}(1-\cos p_\rho)+i\sum_\rho\gamma_\rho\sin p_\rho\).
It is normal, and on the centered Brillouin cube its least singular value is at least \(c|p|\) uniformly in \(|m|\le1/4\): near zero use the sine parts, and away from zero compactness and \(m+\sum_\rho(1-\cos p_\rho)\ne0\) on every nonzero corner exclude doublers. Thus on an annulus \(|p|\asymp s\) its inverse and derivatives through any fixed order \(j\) are \(O_j(s^{-1-j})\) by differentiating the matrix inverse. Insert a smooth periodic cutoff equal to one on every AP grid point and zero for \(|p|\le c_0/N\), with \(c_0\) small: the closest grid point has \(|p_0|=\pi/N\). The resulting smooth apparent inverse equals the true inverse on the complete periodic-spatial/AP-temporal grid.

Smoothly decompose it into dyadic shells \(s\ge c/N\) plus a smooth outer shell. Each continuous Fourier kernel is bounded by \(C_L s^3(1+s|z|)^{-L}\) at integer displacement by integration by parts on the centered torus. Translation by \(N\) in time in its periodization has the sign \((-1)\); summing over all image indices produces the finite AP grid Fourier coefficients exactly. For \(z\) in a nearest lift, the shortest images give \(C_Ls^3(1+s d)^{-L}\) up to fixed constants; the others are bounded by \(C_Ls^3(sN)^{-L}\), since their distances are at least a constant times \(N|j|\) and \(L>4\). Sum over shells with \(L>4\). Splitting at \(s\sim(1+d)^{-1}\) gives the first bound in (1), since the image-only sum is \(O(N^{-3})\) and \(d\le2N\). Summing over shells of lattice sites at distances \(0,\ldots,2N\), whose shell counts are \(O((1+d)^3)\), gives the second bound. No positivity assumption on the kernel or its AP signs is used.

## Genuine weak-link stability

The exact Wilson hopping difference \(V\) lives on nearest-neighbor links (including the original AP link sign), and its block row and column sums of absolute norms are each \(\le C\eta\). For \(CN\eta<1\), the genuine \(G_U=\sum_{n\ge0}(-G_0 V)^nG_0\) converges in the block row-sum norm. The absolute sum of the \(n\)-th kernel has \(n+1\) free kernel hops and \(n\) nearest-neighbor \(V\) hops. Along any such path,
\[
 1+d(x,y)\le(n+1)\big(1+\max_{0\le j\le n}d_j\big)
\]
with \(d_j\) the cyclic lengths of free hops. Select one maximal free hop or sum over all \(n+1\) choices. Its kernel factor is bounded by \(C(n+1)^3(1+d(x,y))^{-3}\) by (1). Remove that hop from the path bound and sum leftward/rightward with the absolute column and row sums of the remaining \(n\) free factors and \(n\) link factors. This proves
\[
 \big\|[(-G_0V)^nG_0](x,y)\big\|
 \le C(n+1)^4 (1+d(x,y))^{-3}(CN\eta)^n.
\]
For \(CN\eta\le1/2\), summing \(n\ge1\) costs \(O(N\eta)\). Both \(G_U(x,y)\) and \(G_U(y,x)\) therefore differ from the free pair by \(O_\delta(N\eta N^{-3})\); the flat blocks themselves are \(O_\delta(N^{-3})\). Hölder's trace bound in the fixed spin-color dimension then yields the claimed Hessian perturbation. The actual Wilson antipodal margin at flat field is \(-H_0=6(B+A)(B-A)\) with each \(B\pm A>N^{-3}/32\) (see pinned spin-resolved theorem). Choose \(\varepsilon_\delta\) so the perturbation is less than half this rigorous flat lower margin. Gauge transformations preserve the on-site mass source, both norms of the covariant blocks and the trace, and no scalar pole or scalar comparison entered.

## Buffered \(\ell^1\)-weak link sets

There is a separate improvement that does not require a link-by-link \(1/N\) smallness condition. Assume every endpoint of a varied nearest-neighbor bond lies at cyclic time distance at least \(\delta' N\) from both probing sites, and
\[
 v=\sum_{u,v'}\|V(u,v')\|\le v_0
\]
with fixed sufficiently small \(v_0\) (bounded total link perturbation suffices in the true link measure). Then the same Hessian obeys \(|H_U-H_0|\le C_{\delta,\delta'}vN^{-9}\), including antipode, retaining the exact free leading coefficient. Indeed the full series converges because \(\|G_0V\|_{\infty\to\infty}\le(\sup_{u,v'}\|G_0(u,v')\|)\,v\), independent of \(N\). In each term with \(n\ge1\) both *first and last* free segments are buffered by time distance and cost \(O_{\delta'}(N^{-3})\) each, while internal free blocks have uniform bound. Dropping all other positional restrictions and summing each defect factor separately costs \(v^n\), hence each cross-block perturbation is \(O_{\delta'}(vN^{-6})\). The original \(\frac12\) from Majorana and all color traces remain. This allows fixed finite spatially localized defect sets of sufficiently weak but \(N\)-independent strength, without requiring time separation among the defect links themselves. It does not justify arbitrary-strength clusters, typicality in the signed or positive gauge ensemble, or a continuum Ward/score claim.

The integer/modular replay checks finite AP aliasing and the maximum-hop inequality, exact geometric resolvent expansion on noncommuting block fixtures (including actual rational adjoint \(SU(2)\) rotations), and independent cross-Hessian perturbation identities. It is not a numerical simulation of the full Wilson integral.
