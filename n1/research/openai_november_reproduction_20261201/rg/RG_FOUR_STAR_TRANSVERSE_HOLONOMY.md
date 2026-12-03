# A native four-star blocking loop detects transverse holonomy

Take four parallel links in direction \(\mu\), at the corners of a transverse square of side three. Release each central link and its six neighboring parallel leaves. Freeze the transverse links to be identical on the two longitudinal slices; the exterior transverse square can have arbitrary holonomy \(U\). Freeze other longitudinal links at identity. Every *varying* incident longitudinal–transverse plaquette is flat at identity longitudinal links, even if the purely transverse background is curved. Use the quadratic tangent at this minimum.

The four facing leaf pairs couple across the four sides. The other four leaves at each root do not face any other variable. In orthonormal adjoint coordinates all diagonal entries of the rooted quadratic network are \(6\); a nonzero cross entry is \(-R_{ij}\) for the actual adjoint transport, with \(R_{ji}=R_{ij}^{T}\). The Schur complement of a facing pair is obtained from
\[
 \begin{pmatrix}6I&-R\\-R^T&6I\end{pmatrix}^{-1}
 =\frac1{35}\begin{pmatrix}6I&R\\R^T&6I\end{pmatrix}.
\]
An isolated leaf pays \(1/6\) on its root; a paired leaf pays \(6/35\) and gives a facing interaction \(1/35\) composed with the two root-to-leaf transports. This leaves the four-root precision \(aI-bA_{\rm cov}\), \(a=6-4/6-12/35=524/105,\ b=1/35\), where \(A_{\rm cov}\) is the transported cycle adjacency. These transports multiply along each physical three-edge side; the twist of the cycle is \(\operatorname{Ad}U\).

Tree gauge along the first three sides leaves one twist. Per phase \(\phi\), the Fourier eigenvalues of the precision are \(a-2b\cos((2\pi k+\phi)/4)\), \(0\le k<4\), with product
\[
 C-2b^4\cos\phi,\qquad C=a^4-4a^2b^2+2b^4 .
\]
The three adjoint phases are \(0,\theta,-\theta\), so the real Gaussian determinant contributes to the effective action, relative to trivial twist,
\[
 \log\frac{C-2b^4\cos\theta}{C-2b^4}.
\]
It is strictly positive away from trivial adjoint holonomy. Independent replacement of the elementary transports by untwisted precisions would erase this term although every varying plaquette is initially flat.

For a fixed positive bare mass bounded away from zero, the full positive Pfaffian divided by its value at the reference longitudinal links is asymptotically constant on the finite patch at the \(1/\sqrt\beta\) tangent scale: a fixed-link finite-rank update combined with the uniform positive-mass inverse bound controls the log difference by the sum of the local angles. This does not remove the frozen Pfaffian baseline. The displayed correction is the conditional tangent gauge contribution, not a uniformly accumulated RG estimate on the massless trajectory or a bound on the ambient weight of this exterior.

## Fixed-exterior repair criterion

For an arbitrary set of \(k\) free links in the compact positive-mass sea, write \(S_P\) for the Wilson action of incident plaquettes and \(s_*=\min S_P\) at this exterior. In the \(\beta^{-1/2}\) product caps around a minimizer the first variation vanishes, the geodesic Hessian costs at most a bounded constant times the sum of squared link angles (bounded incidence), and the relative Pfaffian changes by at most \(\exp[O(k)]\) using the same local rank bounds. The caps have Haar volume at least \(\exp[-O(k\log(2+\beta))]\). Comparing numerator and denominator gives the uniform conditional bound
\[
 \mu_m(S_P-s_*\ge u\mid\mathrm{ext})\le
  \exp[Ck\log(2+\beta)-\beta u].
\]
Consequently, for rooted clusters with a connected bounded-multiplicity repair support of size \(O(|\Gamma|)\), and a genuine Wilson action gain at least \(c|\Gamma|\) at fixed exterior, the usual exponential count of rooted supports yields \(\exp[-c'\beta|\Gamma|]\) for large \(\beta\). The hypothesis requires an actual sparse repair, not merely the presence of adjoint rough plaquettes. This argument does not establish such a repair for arbitrary adjoint-rough clusters.
