# Exact scale dictionary and residual-level error for held-out electric rows

Write the complete vacuum-normalized row matrix for two calibration and two electric holdouts as \(X=[A,s]=\left(\begin{smallmatrix}K&r\\J&t\end{smallmatrix}\right)\), with \(K\) square invertible. All rows use the original calibrated fit on the two top rows. If an actual physical same-clock blocking identity has \(X'=RXC\) with
\[
R=\begin{pmatrix}L&0\\M&H\end{pmatrix},\qquad
C=\begin{pmatrix}G&g\\0&z\end{pmatrix},
\]
and \(L,G\) invertible, then \(\det K'=\det L\det G\det K\) and \(h'=zHh\) for the held-out residual vector \(h=t-JK^{-1}r\). The triangular form permits each electric row to gain a calibration-row term and the supercurrent to gain mass or mixing contact columns; these cancel by the same fit. It does not permit feeding held-out directions into the calibration or reversing this mixing between columns. No native blocking identity of this form is asserted.

After dividing out only proved deterministic scalings, let each block change by \(\Delta\) and let \(x=K^{-1}r\). Then
\[
h'-h=(\Delta t-\Delta J x)-J'K'^{-1}(\Delta r-\Delta K x),
\]
and \(\det K'/\det K=1+\operatorname{tr}(K^{-1}\Delta K)+\det(K^{-1}\Delta K)\). For \(\eta=\|K^{-1}\Delta K\|<1\), the relative determinant is positive and at least \((1-\eta)^2\). This reduces the relevant tolerances to the actual transported residual contrasts, retaining possible cancellations between controlled source and contact terms. It needs the full signed normalization and transport of each history before products.

Even exact matching of the gauge law and conditional quadratic Grassmann covariances does not give all marked coefficients after fiber averaging. Mix the two source polynomials \(\exp(\pm(J_1J_2+J_3J_4))\) equally; the vacuum is one, quadratic coefficient zero, and quartic coefficient \(+1\). Replacing the plus between the quadratic terms by minus gives the same first two results but quartic coefficient \(-1\). Conditional averaging need not preserve quasi-free closure. For a fixed finite roster the [backward dual span](RG_UNDIVIDED_BOUNDARY_WARD_TEST_SPAN.md) needs undivided first moments of all relevant coefficient combinations, not just the covariance of the elementary quadratic source.

For an aligned positive retained reference \(\Lambda\) and likelihood \(\ell\) of the transitioned retained law, a raw signed mark \(X\) changes by \(\mathbb E_\Lambda[\ell(X'-X)]+\mathbb E_\Lambda[(\ell-1)(X-\mathbb E_\Lambda X)]\). Apply the contrast coefficients \((-x_1,-x_2,1)\) before this split. For several contrasts, their joint covariance matrix bounds the second term in each required linear combination by its corresponding quadratic variance times \(\|\ell-1\|_2^2\); the first term still needs the actual ordered source maps. This keeps common errors across the four rows rather than summing independent intervals for unrelated components.
