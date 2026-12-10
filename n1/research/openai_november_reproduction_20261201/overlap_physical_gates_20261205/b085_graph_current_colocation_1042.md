# Co-location test for actual Schur link currents

The preceding phase dual tests the true zero-energy Schur derivative. A positional test for that derivative must use its graph embedding, rather than silently replacing it by the compression of the overlap derivative.

Fix the real base field, \(P\) as before, \(Q=1-P\), and suppose \(H=QAQ|_Q\) invertible. Differentiating the exact Schur complement while holding \(P\) fixed yields \(S'=E^*A'E\) with \(E=(I,-H^{-1}QAP)^T\). For an actual selected link \(\ell\) and its real axis \(a\), the overlap derivative factors as \(A'_{\ell a}=D_\ell^{1/2}B_{\ell a}D_\ell^{1/2}\), \(D_\ell(x)=e^{-c\,\mathrm{dist}(x,\ell)}\), with \(\|B_{\ell a}\|\le C\). This follows by differentiating the uniformly gapped Wilson sign integral: two exponentially local Wilson resolvents surround the bounded, fixed-support link insertion. Choose \(c\) below the fixed locality exponent; summing either exponential endpoint yields a uniform operator bound. This is for the actual links and their three components, not freely chosen rank-one directions.

For collar depth factors \(d_\ell\), put \(\chi=\sum_\ell d_\ell D_\ell\), \(\Lambda_\ell=d_\ell D_\ell/\chi\), so \(\sum_\ell\Lambda_\ell=I\) pointwise. With the original chiral normalization \(M_\pm\), let \(F_\pm=\chi^{1/2}E P_\pm M_\pm^{-1/2}\). These need not be isometries: \(E\) need not be the trivial embedding, or preserve chirality in the full space. The marked physical slope satisfies
\[
d_\ell K_{\ell a}=F_+^*\Lambda_\ell^{1/2}B_{\ell a}\Lambda_\ell^{1/2}F_- .
\]
For unit incoming \(v\) and unit outgoing \(w\), normalize \(\|\Lambda_\ell^{1/2}F_-v\|^2\) and \(\|\Lambda_\ell^{1/2}F_+w\|^2\) by their respective sums, obtaining link probability vectors \(p(v),q(w)\). Direct Cauchy–Schwarz yields
\[
\sup_{\|\mathbf v_\ell\|\le1}|\langle w,J(\mathbf v)v\rangle|
\le C\|F_-v\|\|F_+w\|\sum_\ell\sqrt{p_\ell(v)q_\ell(w)}.
\]
Thus for \(w=J_*v\) in the previous phase proof, a necessary condition for margin \(j\) is that the right-hand side is at least \(j\) for every \(v\). If \(P\) actually reduces \(A\), then the graph correction vanishes and \(M_\pm=P_\pm\chi P_\pm\) gives both norm factors 1. In general one must retain both factors or prove bounds on them. Good scalar marks or spatial overlap alone do not imply the lower bound: exact reducible neutral modes can have zero first-order color response.

**Global approximate reducibility is too rare to give the generic obstruction.** Suppose there exists an adjoint line field preserved by each link to tolerance \(\eta\) in unoriented line distance (the oriented case is included). Each nonwrapping temporal plaquette approximately preserves its base line to \(4\eta\) by isometric telescoping. In temporal tree gauge these \(M=3(N-1)N^3\) plaquette matrices are independent Haar under product gauge measure, as proved in the native angle-entropy note. For any *fixed* base line a Haar-rotated line has preservation probability at most \(C\eta^2\) by spherical cap area. A net covering the site line fields has at most \((C/\eta)^{2V}\) entries; it can be applied after temporal gauge because the projected event is gauge invariant and the net covers all possible site lines independently of how they were obtained. For any fixed net point the event is then a genuine product estimate. Allowing up to \(K\) exceptional plaquette constraints,
\[
q_*(\text{this line-field event})\le
\min\left\{1,\ e^{CV(1+\log\beta)}\!
   \left[\sum_{j\le K}\binom Mj\right]
   (C'\eta)^{2(M-K-V)}\right\}\quad(M-K>V).
\]
Here the original polynomial-floor density is bounded relative to product Haar as in the angle-entropy note. In particular for \(\eta=e^{-\beta^\gamma}\) and no exceptions this is \(\exp[-\Omega(V\beta^\gamma)]\) along the prescribed coupling. This does not assess local neutral patches, cancellations, actual graph-profile separation, or physical control on nonrare irreducible fields. No score change.
