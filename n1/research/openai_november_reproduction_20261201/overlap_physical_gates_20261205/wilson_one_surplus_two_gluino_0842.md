# Exact Wilson one-surplus reduction to the original two-gluino minor

Pinned main: 39ea3ae2f3baa99b82b18808fae847912bd3f8f4. Independent Wilson E07 contrast to [the reviewed three-surplus result](../../joint65_20261209/wilson/equation_surplus_defect_dec09.md). Use its original full physical defect, source-contact prescription, AP seam, Haar integral, and physical row factors. This note does not change the canonical score, and does not treat contact-surplus states as physical odd states.

## Exact two-channel decomposition including at vacuum zeros

Use \(k=l+1\) equation rows and \(l\) original ordinary rows, with the defect to the left, as in the reviewed packet. At fixed links after the *complete* prescribed equation–equation contact factor, each equation row must pair with one ordinary row. For a linear term of the defect there are exactly \(k\) ordinary rows. Place its one ordinary slot first, then the original \(l\) rows. Moving it across the \(k\) equations and applying the physical ordered contact identity gives the sign \((-1)^{k+k(k-1)/2}\), the full determinant of \(C^{-1}\) equation–ordinary pairings, and the original raw vacuum Pfaffian.

For each point-split cubic term, order the \(n=k+2=l+3\) ordinary slots with the three actual defect slots first. Let \(M\) be the same \(k\times n\) equation–ordinary contact matrix. Let \(J_{ij}\) be the **raw** ordered two-field coefficient for unpaired ordinary slots \(i<j\), in the original global \(\mathrm{Pf}(C)\) convention; \(J\) is skew. Do not replace it by a covariance average. The exact physical cubic word has source reading
\[
(-1)^{3k+k(k-1)/2}\sum_{1\le i<j\le n}
   \operatorname{sgn}(I,i,j)\det(M_I)\,J_{ij},
\qquad I=\{1,\dots,n\}\setminus\{i,j\},
\]
where \(I\) is increasing, \(M_I\) keeps columns in that order, and \(\operatorname{sgn}(I,i,j)\) is the shuffle sign to put the two remaining columns last. For a nonsingular Gaussian the formula is the Pfaffian expansion of the equation-first block \(\left(\begin{smallmatrix}0&M\\-M^T&H\end{smallmatrix}\right)\), where \(H\) is the ordered ordinary covariance; bringing the defect's three slots across the equation list contributes \((-1)^{3k}\). For the full original density it follows identically from the undivided contact polynomial. In particular the remaining two-field factor is \(J\), not \(H\), and the formula is valid even when the vacuum vanishes. A two-field source-saturated sector can contribute.

If every equation support is separated by fixed positive physical distance from the defect support, at sufficiently fine cutoff all columns from its one or three slots have zero contact at their actual original offsets. At most \(l\) usable columns remain, and both terms vanish exactly even on singular fields. No estimate on the physical inverse is used. The missing one-surplus test is thus an exact collision problem with its surviving ordinary two-row minor, not a generic distant current estimate.

## The physical powers and the remaining signed channel

Write \(h\) for the number of original gauge-cylinder tests. Summing the \(k\) contact deltas leaves the defect position, all \(l\) original ordinary positions and the \(h\) gauge base points as the possible independent sums. The physical input factor before the cubic coefficient is
\[
(a_n^{-1/2}/g_N)a_n^{3(l+1)/2}a_n^{5l/2}a_n^{4h}
 =\frac{1}{g_N}a_n^{4(l+h+1)-3}.
\]
The cubic has its actual \(g_N^2\), so after using cells for all \(l+h+1\) possible sums, the two factors left are \(a_n^{-3}/g_N\) for the complete linear signed channel and \(g_N a_n^{-3}\) for the point-split two-gluino minor channel. The loss \(a_n^{-3}\) is absent from the reviewed three-surplus proof. For example a source-weighted minor bound of order \(a_n^3\) in the **signed collision contraction** would make the cubic small by \(g_N\); it says nothing by itself about the linear channel. The absolute complete one-block coefficient bounds cannot produce either the physically required linear signed gain or cancellations between these terms.

This isolates the first new term preventing reuse of the three-surplus estimate. It retains all gauge factors, original current and source-variation contacts. No bound for the surviving minor at that scale, signed defect cancellation, or unrestricted physical E07 claim is made.

Exact sign audit: 160 integer cases with \(k=1,\dots,5\) checked the equation-first shuffle determinant against direct recursive Pfaffian expansion for arbitrary cross matrix and skew ordinary covariance. This verifies the finite identity only, not the physical cutoff estimate.
