# Compressed inverse and local smoothing for coarse holonomies

Use the positive-mass sea with \(D=A+K\), \(A=d+W>0\), \(K^*=-K\), \(G=D^{-1}\), \(0<d\le1\). Accretivity and the factorization by \(A^{1/2}\) give \(\mathrm{Re}\,G=G^*AG=GAG^*\le A^{-1}\). For the coordinate projection \(\Pi\) onto loop endpoints, \(\|G\Pi\|_{\rm HS}^2,\|\Pi G\|_{\rm HS}^2\le d^{-1}\operatorname{Tr}(\Pi A^{-1}\Pi)\). The covariant Wilson heat kernel is dominated in matrix norm by the positive scalar periodic heat kernel; the finite AP phases do not affect the domination. In four dimensions its diagonal is bounded by \(C[(1+u)^{-2}+1/V]\). Integrating against \(e^{-du}\) gives \(\operatorname{Tr}(\Pi A^{-1}\Pi)\le C\ell[1+(dV)^{-1}]\).

In the [prefix rotation](RG_COARSE_HOLONOMY_PIVOT_TUBES.md), \(D',D''\) are supported on \(\Pi\) with bounded norms. Thus
\[
|\operatorname{Tr}(GD'GD')|\le C\|\Pi G\Pi\|_{\rm HS}^2,\qquad
|\operatorname{Tr}(GD'')|\le C\sqrt{\operatorname{rank}\Pi}\|\Pi G\Pi\|_{\rm HS}.
\]
Together with the Wilson action Hessian this bounds the folded log-density's lower second derivative by \(-L\), with \(L=C[\beta+d^{-1}(1+(dV)^{-1})]/\ell\), replacing \(d^{-2}\).

For a folded circular density \(h\), \((\log h)''\ge-L\) implies \([h(\theta+s)+h(\theta-s)]/2\ge e^{-Ls^2/2}h(\theta)\). Average over \(s\in[-a,a]\). The Haar-preserving orbit argument therefore bounds each nonnegative holonomy test by its average after a small rotation, at cost \(e^{La^2/2}\). Apply in three fixed mutually orthogonal Lie algebra axes, with \(a=\min(a_0,L^{-1/2})\) for a sufficiently small absolute \(a_0\). The product of the three rotations gives local coordinates with bounded inverse Jacobian; its density relative to Haar is \(O(a^{-3})\). Hence for any holonomy test set \(E\) and fixed off-loop links,
\[
\Pr(H_\ell\in E)\le C(1+\sqrt L)^3\operatorname{Haar}(E).
\]
For \(d\asymp\beta^{-1}\) and large volume, this bound is \(O(1)\) at \(\ell\gtrsim\beta\) and \(O(\beta^{3/4})\) at \(\ell\asymp\sqrt\beta\). The latter improves narrow-window estimates but does not rule out broad coherent flux or transfer to the physical negative endpoint.

The fermion bound can be sharpened further. With \(X=A^{-1/2}\Pi\) and \(G=A^{-1/2}CA^{-1/2}\), \(\|C\|\le1\), Schatten Hölder gives \(\|X^*CX\|_2\le\|X\|_4^2\) and \(\|X^*CX\|_1\le\|X\|_2^2\). Thus the Pfaffian Hessian is bounded by \(C\operatorname{Tr}[(\Pi A^{-1}\Pi)^2]+C\operatorname{Tr}(\Pi A^{-1}\Pi)\). Heat domination bounds the first term by \(C\sum_{x,y\in\mathrm{supp}\Pi}g_d(x-y)^2\) for the scalar periodic Green function. Extending the sum over \(y\) to the full torus and integrating the heat diagonal with weight \(u e^{-du}\) yields \(C\ell[\log(2+d^{-1})+(Vd^2)^{-1}]\). On thin rectangular loop supports, the bound \(g_d(z)\le C[(1+\mathrm{dist}\,z)^{-2}+(dV)^{-1}]\) and at most linear growth of the number of support points in a ball replace the logarithmic term by \(C\ell\), with finite-volume correction \(C\ell^2/(dV)^2\). These improve the fermion estimate without a cancellation of the Wilson Hessian.
