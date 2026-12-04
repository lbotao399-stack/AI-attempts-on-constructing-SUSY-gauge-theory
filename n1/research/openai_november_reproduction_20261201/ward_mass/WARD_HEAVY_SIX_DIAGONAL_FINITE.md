# A finite heavy-endpoint sign test with six original norms

Start from the original positive two-spin thermal diagonal representation in [the eight-reading theorem](../majorana_elimination/ward_two_clock_diagonal_endpoint.md) and opposite-spin adjunction in [the bare-cap analysis](../majorana_elimination/physical_cap_diagonal_comparison.md). Keep both thermal arcs, both source polarizations, the genuine independent-history numerator, and the same original signed vacuum. At the prescribed heavy \(m=-1/2,\ \beta=4\log N\), let \(j=N/3-1\) and retain \(D_\sigma(j),D_\sigma(j+4),U_\sigma(j)\) for each spin, where the dominant is \(E\) at spin \(+\) and \(B\) at spin \(-\). These are six raw comparisons. Write \(A_\sigma=D_\sigma(j)>0\), and choose bounds
\[
 r_\sigma^2\ge U_\sigma(j)/A_\sigma,\qquad
 s_\sigma^2\ge D_\sigma(j+4)/A_\sigma,\qquad
 g_\sigma\ge\max(1,\sqrt{A_{-\sigma}/D_{-\sigma}(j+4)}).
\]
The third bound requires a positive **lower** enclosure at the opposite late dominant, not a seventh or eighth diagonal reading. Adjunction takes \(U_\sigma(j+2)/U_\sigma(j)\) to \(D_{-\sigma}(N-j-2)/D_{-\sigma}(N-j)\). These clocks lie after \(j+4\) for \(N\ge36\), so log convexity bounds that ratio by \(g_\sigma\). A zero initial minority is zero at other separated clocks by the positive spectral measure.

Use the eight-reading proof's spectral notation \(d,m,X\) after normalization by \(\sqrt{A_\sigma}\), where here the letter \(m\) denotes the minority vector, not the bare mass. Write \(R=\|m\|\le r_\sigma,\ u=\langle d,Xd\rangle\le \|Xd\|\le s_\sigma\). Then \(V=R^2-\langle m,Xm\rangle\ge-(g_\sigma-1)R^2\). With \(x_\sigma\) the early-minus-middle full norm divided by \(A_\sigma\), and \(y_\sigma\) the corresponding dominant-minus-minority difference, it follows that
\[
 x_\sigma\ge1-u-(g_\sigma-1)R^2-2R\sqrt{1+s_\sigma^2-2u},\qquad
 y_\sigma\ge1-s_\sigma-r_\sigma^2.
\]
If \(2r_\sigma+s_\sigma\le1\), the lower bound on \(x_\sigma\) decreases in \(u\) and \(R\); the endpoint \(u=s_\sigma,\ R=r_\sigma\) gives
\[
 X_\sigma=(1-s_\sigma)(1-2r_\sigma)-(g_\sigma-1)r_\sigma^2,\quad
 Y_\sigma=1-s_\sigma-r_\sigma^2.
\]
If \(X_\sigma,Y_\sigma>0\) for both spins, the original determinant obeys
\[
 -P/(A_+A_-)\ge (X_+Y_-+X_-Y_+)/4 .
\]
This uses neither a new positivity assumption about the EM entry nor a late minority reading.

## Exact finite compact comparator at \(N=36\)

Sum the complete discrete compact reference at clocks 11 and 15, including the same normalized spatial zero covariance and both orientations as the eight-reading theorem. The 48-digit outward interval replay encloses the early minority and late dominant ratios, respectively, at approximately \((.03981541734745,.02594227258041)\) and \((.04714767749402,.02463307520650)\). If the two actual within-spin ratios are bounded multiplicatively between \(5/6\) and \(6/5\) times their corresponding compact ratios, the six-reading theorem gives
\[
 X_+>.1778,\quad X_->.1059,\quad
 Y_+>.7757,\quad Y_->.7714,\qquad -P/(A_+A_-)>1/20.
\]
The first four decimal lower bounds are rounded downward. The [standalone verifier](check_ward_heavy_six_diagonal_finite.mjs) confirms the last inequality using outward arithmetic, not the displayed roundings. The tolerance is a condition on ratios, weaker in terms of the number of measured input channels and stricter in relative distortion than the eight-reading condition documented for the compact comparison. Neither the six gauge-integrated numbers at \(\beta=4\log36\) nor a uniform six-reading comparison on the heavy trajectory has been measured here.
