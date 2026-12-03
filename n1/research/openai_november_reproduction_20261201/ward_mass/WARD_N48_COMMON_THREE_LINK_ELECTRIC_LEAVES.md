# Combine both electric leaves at one native clock before averaging

Use three active links, all in spatial direction \(e_1\) at the same spatial base, in slices \(0,2,17\) on the \(N=48,m=-1/2\) frozen-flat exterior. Let their quaternion vectors be \(a_-,a_+,b\). The actual electric clover at \((1,x)\) has lower and upper contributions \(-a_-,+a_+\), and the magnetic clover at \((17,x+e_2)\) the chosen \(+b\) contribution. The other relevant leaves are flat. No plaquette contains more than one active link, so the three conditional Wilson radial factors are identical and independent under pure Haar directions. The original signed Pfaffian and gluino propagation are **not** factored by this observation.

For an individual electric-source term the linear clover factors require degree at least one in its chosen \(a_i\) and in \(b\). Independent angular symmetry forces even degree in each of these, and also in the spectator \(a_{-i}\). Thus total degree four can only be \((2,2,0)\) in those three variables; its coefficient is exactly the already certified [fixed-clock electric and magnetic leaf interval](WARD_N48_ELECTRIC_MAGNETIC_LEAF_SIGN_INTERVALS.md), evaluated with the spectator at identity. This uses the physical relative upper/lower orientation in one common geometry. With the same radii for both electric variables, the net leading coefficient lies in
\[
 (6.65953993,\ 6.65953997)\,10^{-22}
\]
before common curvature factors. More generally the leading term is \(r_b^2(L_+r_+^2-L_-r_-^2)\), with \(L_\pm>0\) the certified unsigned direction coefficients. Do not subtract the two finite-radius two-link path integrals as though the third-link defects were absent.

There is a conservative strictly positive common radial-ball region. On the complex polydisc \(|r_i|\le\rho=1/8\), the [free gap and defect estimate](WARD_TWO_LINK_FULL_ANGULAR_LEADING_TERMS.md) applies with the maximum over all three temporally disjoint supports; allowing rank 72 gives a Pfaffian relative bound \((8/5)^{36}\). Bound each of the two separated source terms by \(M=5C_{\rm mark}\rho^2(8/5)^{36}\) there. After angular average each has its two mandatory even powers and an even spectator expansion. On all radii at most \(r\le\rho/2\), its remainder divided by its own \(r_i^2r_b^2\) is at most \(6M r^2/\rho^6\), by summing the three geometric series and \((1-y)^{-3}-1\le6y\) for \(0\le y\le1/4\). In identical small Haar radial balls the upper and lower radii have the same second moment under the original pure Wilson weight. The error of the combined integral relative to the product of these second moments is thus at most \(12M r^2/\rho^6<5.49\,10^{12} C_{\rm mark}r^2\). For example \(0<r\le10^{-19}/\max(1,\sqrt{C_{\rm mark}})\) gives a strict positive restricted full-angle and radial integral for the complete linear electric–magnetic pair at this exterior. This is not a finite-radius estimate for the much broader physical gauge distribution.

The first omitted spectator dependence is at degree six. If \(K(c)=\mathrm{Pf}(CD(c))G(c)\) with \(G=D^{-1}\) and \(c\) the third quaternion vector, its spherical average to second order is \(K(0)+(|c|^2/6)\sum_j \partial_j^2 K(0)\). With \(D_j=\partial_jD,\ D_{jj}=\partial_j^2D,\ \ell_j=\frac12\mathrm{tr}(G D_j)\),
\[
 (\partial_j^2K)/\mathrm{Pf}
 =G[\ell_j^2+\tfrac12\mathrm{tr}(GD_{jj}-GD_jGD_j)]
 -2\ell_jGD_jG+2GD_jGD_jG-GD_{jj}G .
\]
Extracting bidegree \((2,2)\) in the marked link vectors from this operator retains the spectator Pfaffian, ordered propagation and quadratic contact together. Those coefficients are not evaluated. Exact angle-parity bookkeeping was checked on 216 octahedral direction triples. No exterior-integrated or full Ward sign follows.
