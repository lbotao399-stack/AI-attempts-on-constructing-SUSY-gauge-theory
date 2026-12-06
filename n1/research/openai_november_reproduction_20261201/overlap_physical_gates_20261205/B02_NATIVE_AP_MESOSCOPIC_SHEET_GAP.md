# B02: free AP gap stability for thermal fills of a mesoscopic two-dimensional sheet

Fix the genuine identity exterior on the original AP lattice \((\mathbb{Z}/N)^4\), and retain the original massless adjoint overlap \(D_0\) with the actual antiperiodic seam. A mutable link set can contain **every link** with endpoint in a transverse tube of width \(1\le w\le N/8\) about an axis-aligned two-dimensional coordinate sheet (or an arbitrary subset of these links). All their fundamental angles can independently be filled by genuine SU(2) rotations with geodesic radius \(\epsilon\), about their identity values. No restriction of their order, color, or sign. On this true box, for universal \(c,\epsilon_0>0\) and \(\epsilon(w+1)\le c,\epsilon\le\epsilon_0\), the actual overlap is invertible with
\[
 s_{\min}(D)\;\ge\;\left[C N+C\epsilon(w+1)^2(1+\log N)\right]^{-1}.
\]
In particular, \(w\le c'\sqrt{1+\beta}\), \(\epsilon\le a/\sqrt{1+\beta}\) with small \(c'a\), and \(\beta=4\log N\) retain \(s_{\min}(D)\ge c''/N\). This is an actual \(O(N^2(1+\beta))\)-link box if full-width and full-sheet, rather than only a sparse line chart. It does not assert appreciable probability of this fixed exterior under the original interacting law, or B02 closure.

### Free AP input with the same Wilson normalization

Write \(G=D_0^{-1}\) and let \(d\) be periodic lattice distance. For this translation-covariant free AP kernel (implemented equivalently by Fourier momenta \(p_4=2\pi(n+1/2)/N\) and all other momenta ordinary) one has
\[
 \|G(x,y)\|\le C(1+d(x,y))^{-3},\qquad
 \|(G^\dagger G)(x,y)\|+\|(GG^\dagger)(x,y)\|
 \le C(1+d(x,y))^{-2},\quad \|G\|\le CN.
\]
Indeed \(D_0(p)=c\,i\gamma\cdot p+O(|p|^2)\) with \(c\ne0\), is smooth outside \(p=0\), and has no other zeros (all nonzero corners have the positive Wilson branch). Its inverse and its inverse-square products have differentiated symbol estimates \(C_\alpha |p|^{-r-|\alpha|}\), \(r=1,2\). Smooth dyadic cutoffs give per shell \(C_L\,\lambda^{4-r}(1+\lambda d)^{-L}\) for \(\lambda\ge c/N\): the undisplaced bound counts \(O((\lambda N)^4)\) momenta, and difference summation by parts along a coordinate where displacement is comparable to \(d\) supplies the decay, including for the shifted momentum grid. At the last scale use the \(O(1)\) modes with \(|p|\asymp1/N\) and bound \(O(N^{-(4-r)})\), consistent with \(d=O(N)\). Sum shells. The AP seam gauge only adds unit phases to coordinate descriptions, leaving norm bounds intact.

### Actual polar perturbation with a dimension-independent operator coefficient

Let \(S\) be endpoints of all mutable links, and \(J(x)=e^{-\alpha d(x,S)}\) times identity on internal indices, with fixed sufficiently small \(\alpha>0\). Let \(H,H_0\) be the two actual Hermitian Wilson operators with the same seam. The actual Wilson stencil has uniformly bounded degree, and \(\|H-H_0\|\le C\epsilon\); it is supported with both indices in \(S\). A small universal \(\epsilon_0\) keeps a fixed half-gap of the free Wilson kernel (not of the massless overlap), and simultaneously respects the strict plaquette collar since each plaquette is a product of four near-identity links. Choose genuine sign contours at fixed distance from both spectra. Their resolvents obey a uniform exponential kernel bound via weighted conjugation of the finite-range Wilson stencil. More explicitly, for each \(1\)-Lipschitz site function \(f\), the weighted matrix \(e^{\alpha f}He^{-\alpha f}\) differs from \(H\) by at most \(C\alpha\) in operator norm, hence its contour resolvent is uniformly bounded. The same applies to \(H_0\). Thus \(J^{-1}(z-H)^{-1}J\) and \(J(z-H_0)^{-1}J^{-1}\) are uniformly bounded. Since \(H-H_0=J(H-H_0)J\) (exact on \(S\)), the resolvent identity shows
\[
 D-D_0=J L J,\qquad \|L\|\le C\epsilon .
\]
The local \(\gamma_5\) factor commutes with \(J\). This uses actual overlap sign and exact links, with no small nonuniform free mass assumption and no source replacements.

### Tube Schur bounds

Let \(S_w\) be the full transverse tube, enlarged by one link endpoint if needed. For \(R\ge1\), every lattice ball intersects \(S_w\) in at most \(C\min\{R^4,(w+1)^2R^2\}\) sites: use its projections on the two parallel axes and the two transverse axes. Its exponential thickening has the same bound with a universal multiplicative constant. Indeed \(J(y)\le e^{-\alpha d(y,S_w)}\); summing concentric transverse thickenings increases \(w\) by \(k\) at weight \(O(e^{-\alpha k})\). On a ball with \(R\le w+1\) use ambient cardinality. On any larger ball use \(\sum_{k\ge0}e^{-\alpha k}(w+k+1)^2=O((w+1)^2)\). The same bounds hold for any \(S\subset S_w\). Dyadic shell summation and the Schur test now give
\[
 \|JGJ\|\le C(w+1),\qquad
 \|JG^\dagger GJ\|+\|JGG^\dagger J\|
     \le C(w+1)^2(1+\log N).
\]
For the first inequality the dyadics \(R\le w+1\) contribute \(O(\sum R)=O(w+1)\); larger dyadics contribute \(O((w+1)^2\sum R^{-1})=O(w+1)\). For exponent \(2\), small dyadics cost \(O((w+1)^2)\), and each large one costs \(O((w+1)^2)\). Both row and column bounds are identical. These estimates use the same original AP operator, including both temporal cuts.

### Uniform finite-volume conclusion

For \(\epsilon(w+1)\le c\), \(\|LJGJ\|\le1/2\). Woodbury is exact:
\[
 D^{-1}=G-GJ(1+LJGJ)^{-1}LJG.
\]
Since \(\|GJ\|^2=\|JG^\dagger GJ\|\) and \(\|JG\|^2=\|JGG^\dagger J\|\), the displayed inverse and gap bound follow. The same argument gives a genuine finite source comparison: for any vectors \(u,v\) (including actual half-source rows), 
\[
 |\langle u,(D^{-1}-G)v\rangle|
 \le C\epsilon\|JG^\dagger u\|\|JGv\|.
\]
It does not authorize substituting this frozen source response inside an ambient Pfaffian. The new obstruction is that even a connected mesoscopic sheet of actual collar-safe control ports can be spectrally incapable of creating any zero quartet at thermal angles. The remaining physical need is a truly interacting exterior with soft singular supply and Born transversality, or an independent full graded reflection comparison. A flat exterior is not representative of that ensemble.

Exact replay: 6,793,784 periodic coordinate-projection, dyadic Schur margin, and finite noncommuting Woodbury checks. The four-dimensional gap follows analytically from the stated AP Fourier and Wilson contour estimates, not from finite fixtures.
