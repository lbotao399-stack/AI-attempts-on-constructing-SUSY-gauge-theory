# A genuine covariant dipole has a smaller native Wilson low band

Use the native static spatial Wilson–Majorana \(S_U\) and original temporal AP convention of AP_NATIVE_WEAK_LINK_LOCAL_SPECTRAL_DENSITY, \(B_U=S_U-I\), \(|m|\le1/2\). Let \(e_x\) be a unit spin/color/Nambu site pin, let \(T_i\) be the actual covariant shift on the doubled color fiber (including its conjugate on the second block), and set \(d_U=(T_i-I)e_x\). This is a gauge-covariant two-point vector, not the difference of two fixed-color basis vectors in unrelated gauges. It is dimensionless. Let \(\eta\) be the sup norm of the actual adjoint single-link disagreement with \(I\) in the chosen frame. For \(0\le u\le1\), put \(r=\max(u,K\eta+N^{-1})\) with a sufficiently large absolute \(K\). If \(r\le1\), the following holds:
\[
 \langle d_U,\mathbf1_{[-u,u]}(B_U)d_U\rangle
 \le C\bigl[r^5+\eta^2 r^3\log^2(2/r)\bigr].
\]
For \(r>1\), the constant bound \(4\) is enough. Thus \(\eta=O(N^{-1})\) at physical momentum \(u=O(N^{-1})\) gives \(O(N^{-5}\log^2N)\) instead of the onsite bound \(O(N^{-3})\). The mass \(m=\mu/N\), \(|\mu|\le1\), is allowed with either sign, and there is no gap or commuting assumption. For a physical difference quotient \(N d_U\), multiply the bound by \(N^2\).

## Argument with the original full transfer

Write \(V=B_U-B_0\), \(R_U=(B_U-ir)^{-1}\), \(R_0=(B_0-ir)^{-1}\), with both free reference and interacting transfers at the same \(m\). The earlier mixed-norm calculation on the original \(b^{-1}\) gives \(\|V\|_{1\to1}+\|V\|_{2\to2}\le C\eta\) and \(\|R_U^2\|_{1\to2}\le Cr^{-1/2}\) under \(r\ge K\eta+1/N\). In addition, self-adjointness gives \(\|R_U\|_{2\to2}\le r^{-1}\) and hence \(\|R_U^3\|_{1\to2}\le Cr^{-3/2}\).

Let \(d_0=(T_i^0-I)e_x\). The free Fourier multipliers for \(R_0^j d_0\) carry the genuine discrete factor \(e^{\pm ik_i}-1\). On an annulus of radius \(s\ge r\), derivatives through order 2 of the multiplier are bounded by \(C s^{1-j-|\alpha|}\); on the inner ball use \(s=r\). This uses the differentiated matrix inverse, not differentiated eigenvectors. Weighted coefficient Plancherel as in the earlier proof then gives an \(\ell^1\) bound \(C s^{1-j}\) per dyadic piece, and periodization is contractive in \(\ell^1\). Summing yields \(\|R_0d_0\|_1\le C\log(2/r)\), \(\|R_0^2d_0\|_1\le C/r\). Direct discrete Plancherel also gives
\[
 \|R_0^3 d_0\|_2^2\le C N^{-3}\sum_k\frac{|k|^2}{(r+|k|)^6}\le C/r ,
\]
by geometric shell summation and \(r\ge1/N\). The last bound is the reason for using the third resolvent: the analogous second-resolvent free square does not recover the fifth power.

Exact ordered telescoping and the resolvent identity give
\[
 R_U^3-R_0^3=-R_U^3 V R_0-R_U^2 V R_0^2-R_U V R_0^3 .
\]
For the first two terms use the indicated free \(\ell^1\) bounds and intervening \(V\) in \(\ell^1\); for the last use \(R_0^3 d_0\) and \(V\) in \(\ell^2\). The genuine pin change \(\|d_U-d_0\|_1\le\eta\) is a one-site contribution and costs \(Cr^{-3/2}\eta\) after applying \(R_U^3\). Thus
\[
\|R_U^3 d_U\|_2\le C\bigl(r^{-1/2}+\eta r^{-3/2}\log(2/r)\bigr).
\]
Finally \(\mathbf1_{[-r,r]}(\lambda)\le8r^6(\lambda^2+r^2)^{-3}\) yields the claimed bound. Exact zero modes are included.

## Patch version and mixed contacts

The same result holds when the links are weak only on a ball of radius \(R\) containing the two pins, replacing \(r\) by \(\max(u,K\eta+N^{-1},K'\log(2+R)/R)\). Indeed patch the field to identity outside the ball. In both native fields the true sparse-pencil approximant to \(R_U\) at \(ir\) has range \(4k\) and uniform operator error \(Cr^{-1}e^{-crk}\). The cubes of these approximants agree on the two pins for \(12k<R-O(1)\) and their difference from the true cubes costs \(Cr^{-3}e^{-crk}\). At the added radius scale this is \(O(r^{-1/2})\), after enlarging \(K'\), and therefore fits the first term. No inverse is truncated at the boundary. In a genuine contractible curvature patch use the earlier axial gauge with \(\eta\le(R+1)\kappa_R\), transforming both pins covariantly. There is no requirement on exterior links.

By Cauchy–Schwarz in the actual positive spectral projection, a mixed band entry with one site pin and one dipole has magnitude at most \(C(r^4+\eta r^3\log(2/r))\) when a common admissible weak reference/radius supplies the site and dipole bounds. These estimates distinguish zero- and one-difference contact directions but do not imply a graded OS pair estimate, interacting probability of \(\eta=O(N^{-1})\), or a score gate. The analytic proof includes the full transfer and keeps the native spin/color contact vector; the companion replay tests exact noncommutative telescoping, the spectral scalar inequality and the dyadic counting and discrete multiplier scaling.
