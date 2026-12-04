# Complete seven-row native sampler calibration on a noncentral N36 exterior

Fix the original heavy \(N=36,\ m=-1/2,\ \beta=4\log36\) Wilson–Majorana perimeter at physical clock 12. Vary the direction-one link at clock 0. Freeze the parallel link at the same spatial bond at clock 11 to the actual quaternion \((399/401,40/401,0,0)\). All other links equal \(I\). This frozen exterior is nonflat in both fundamental and adjoint variables. None of the six staples of the variable link meets clock 11, so its *exact* Wilson tilt is \(H=6\beta\). This differs from the earlier center-plaquette one-row benchmark. Include all six original raw source combinations \((t_1,t_2,w_1,w_2,k_1,k_2)\) and the native oriented vacuum as a seventh row. Keep full clover, relative electric/magnetic signs, both AP images and unmodified Gaussian compression. The \(q_0\) from each clover pulse, separated out in the previous positive quadrature, is restored before treating outputs as raw polynomial rows.

## Exact quotient degree and extraction

Write \(x=q_0\), \(y=\mathbf q\cdot\mathbf e_1\). Simultaneous conjugations fixing the frozen link rotate the other two components. Haar projection is the normalized uniform disk \(x^2+y^2\le1\), equivalently the component moments of \(S^3\); this does not replace the native Wilson tilt \(\exp[H(x-1)]\). The invariant restriction is polynomial in \(x,y\), since the only extra invariant is the squared perpendicular component \(1-x^2-y^2\). Exact center parity sends \((x,y)\mapsto(-x,-y)\) and fixes both the clover and adjoint row. From the native rank-four-per-oriented-Hop exterior expansion the vacuum degree is at most 8, and each *complete separated two-clover* row has degree at most 10. Consequently each row is
\[
  A(x^2,y^2)+xy B(x^2,y^2),\qquad
  (\deg A,\deg B)\le(5,4)
\]
for a current row; use \((4,3)\) for the vacuum. No argument using only a single great circle could extract both terms.

For \(i+j\le5\), evaluate the original outward 24-by-24 reduced spin/cofactor solve at \(x=(i+1)/8,\ y=\pm(j+1)/12\), along an actual quaternion with perpendicular coordinate \(\sqrt{1-x^2-y^2}\). Sum/difference pairs isolate the two polynomial parts and use one extra division by the known nonzero \(xy\) for the second part. The standard two-dimensional lower-set product Newton basis recovers coefficients: the basis indexed by \((i,j)\) vanishes at every earlier lower-set node, and its own value is nonzero; at degree \(\le d\) these polynomials span the unsigned \(x^2,y^2\) triangle by their leading monomials. This uses 42 native solve nodes for all seven rows; there are four additional withheld quaternions checked against direct determinants and all raw source rows. The divisions inside the selected block solver are certified by outward pivots at these nodes; no continued row is defined by division by its local vacuum. Degree, parity and invariance are used to extend the undivided row to the full sphere, including hypothetical vacuum zeros.

## Acceptance and the independent conditional Ward reading

Choose fixed row weights \(\lambda_j=10^{13}\) for all six currents and \(\lambda_{\rm vac}=1\). These weights are a benchmark based on the order of the fitted coefficient scale; keep them fixed if defining an ambient positive reference. For each row let \(S_j\) be an outward upper bound on its absolute coefficient sum in \(x,y\). A simple padded half-staple envelope is \(B=\sum_j\lambda_j S_j\) since each coordinate is at most one in modulus and the half attenuation is at most one. Use the exact normalized \(H/2\) vMF proposal and retain the signed rows in the eventual importance readout. Compute all even second/fourth powers of each raw polynomial in the genuine tilted input using normalized sphere moments and directed exponential summation; odd \(y\) terms integrate to zero. In the numerator for this calculation the rows contribute as absolute values. The sharp fourth-moment screen of the benchmark using \(\mathbb E[(p_j/S_j)^2]\) and \(\mathbb E[(p_j/S_j)^4]\) encloses the actual acceptance with lower endpoint in \((0.07374262262,0.07374262263)\) and upper endpoint in \((0.08578930486,0.08578930487)\). Thus with this intentionally simple padded \(B\), the full seven-row **conditional** acceptance is between \(7.374\%\) and \(8.579\%\) (outward). Individual nonvacuum signed means are much smaller than their absolute moments.

Separately integrate the **signed** original one-history rows, normalized by the Wilson-only \(Z(H)>0\), in positive flat vacuum units. Apply the exact original \((t,w,k)\) signs and factors, \(P=2(t_2w_1-t_1w_2),\ \widehat\delta=-2(k_1t_2+k_2t_1)\) on products of independently integrated rows:
\[
 P\in(-8.704970,-8.704967)10^{-52},\qquad
 \widehat\delta\in(9.055947,9.055951)10^{-52}.
\]
No same-history diagonal product or division by a pointwise vacuum is used. The positive conditional vacuum mean is about 0.9892 in the same units; using it as a common normalization would not change these signs. These are real native AP results on a single specified noncentral conditional, not unrestricted Haar or B08.3.3. In particular even successful block sampling at this cost does not estimate the true signed Ward numerator with a comparable relative error. Exterior gluing and a physical signed variance/mixing comparison still have to be supplied.

## Exact mirror averaging removes the dominant row fluctuations on this fiber

As a separate variance diagnostic under the true **Wilson-only conditional** \(e^{H(x-1)}d\sigma/Z(H)\), pair \(y\) and \(-y\). Both have exactly equal conditional weight; average the two complete raw readings **within one history** before making any independent-history product. This gives \(\Pi p=A(x^2,y^2)\) with the same one-history mean. It is distinct from discarding negative contributions or modifying any source tape. The same oriented native arithmetic encloses every RMS ratio
\[
 \left(\frac{\mathbb E_H[(\Pi p_j)^2]}{\mathbb E_H[p_j^2]}\right)^{1/2}
 \in (2.87,4.16)\,10^{-12}\quad(j=1,\ldots,6).
\]
By orthogonality of the even/odd terms this demonstrates where the huge signed cancellation resides. It does not by itself bound variance under a different absolute-source importance law; one can define a conditional proposal using the exact projected row after taking the conditional pair, but must use the matching positive reference and retain its exterior normalization.

For a staple with a nonzero parallel component \(h_y\), if the same \(x,y\) quotient is valid and the exponent is \(h_x x+h_y y\), the exact pair formula is \(A+xyB\tanh(h_y y)\); using the old unweighted average would bias the raw moments. The orbit weight on the quotient gains the matching factor \(\cosh(h_y y)\). This identifies the only odd-part leakage in that *axial* setting, bounded pointwise by \(|h_y y|\lvert xy B\rvert\). On an arbitrary exterior, orbit averaging remains conditionally unbiased only with the genuine pair weights and the entire native tape; no comparable suppression has been proved there.
