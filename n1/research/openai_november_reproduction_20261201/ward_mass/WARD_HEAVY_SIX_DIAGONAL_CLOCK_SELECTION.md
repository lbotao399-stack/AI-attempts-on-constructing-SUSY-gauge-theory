# Six native heavy Ward readings with a longer choice of late clock

For the original mass \(m=-1/2\), separation \(t=N/3\), and original signed thermal normalization, the [six-reading finite criterion](WARD_HEAVY_SIX_DIAGONAL_FINITE.md) need not measure its late diagonal at \(t+3\). Put \(j=t-1\), choose \(h\ge2\) with \(j+2h\le N-j-2\), and retain just \(A_\sigma=D_\sigma(j)\), \(D_\sigma(j+2h)\), \(U_\sigma(j)\) for each spin. Here \(D_+=G_{+,EE}\), \(D_-=G_{-,BB}\), with minority \(U_\sigma\) the other polarization. With the same original transfer multiplier \(X\) from \(j\) to \(j+2\), spectral Jensen gives
\[
 \|Xd_\sigma\| \le [D_\sigma(j+2h)/A_\sigma]^{1/h}.
\]
This follows by taking the \(L^2\) norm of the multiplier relative to its \(L^h\) norm under the probability spectral measure of the normalized dominant vector; both AP thermal orientations are included. Opposite-spin adjunction and later secant convexity give
\[
 U_\sigma(j+2)/U_\sigma(j)
 \le [A_{-\sigma}/D_{-\sigma}(j+2h)]^{1/h}.
\]
A zero early minority has zero other separated moments. Use upper bounds \(r_\sigma\ge\sqrt{U_\sigma(j)/A_\sigma}\), \(s_\sigma\) for the first expression, and \(g_\sigma\ge1\) for the second. When \(2r_\sigma+s_\sigma\le1\), strictly positive
\[
 X_\sigma=(1-s_\sigma)(1-2r_\sigma)-(g_\sigma-1)r_\sigma^2,\qquad
 Y_\sigma=1-s_\sigma-r_\sigma^2
\]
give exactly the earlier bound \(-P/(A_+A_-)\ge(X_+Y_-+X_-Y_+)/4\). Taking a longer clock can reduce the penalty for multiplicative uncertainty in a late read, but going too close to the reflected clock can degrade its compact ratio; do not remove the backward thermal term in choosing it.

On all twenty finite admitted periods \(36\le N\le93\), a 48-digit directed calculation with the complete compact \(N^3\) spatial mesh, both thermal arcs and the original compact spatial zero covariance gives the following sufficient tests. The two actual ratios in each spin must both be within \([\eta^{-1},\eta]\) times their corresponding compact ratios; dominance \(A_\sigma>0\) is separately required.

| Cutoffs | \(h\) | Allowed \(\eta\) | Uniform strict lower bound on \(-P/(A_+A_-)\) under that hypothesis |
|---|---:|---:|---:|
| 36 | 5 | 1.8 | .013 |
| 39 | 6 | 2 | .026 |
| 42 through 93, multiples of 3 | 5 | 2 | .026 |

The [finite replay](check_ward_heavy_six_diagonal_clock_search.mjs) certifies the lower bounds and has no interacting input. This improves the former \(N=36\) six-read tolerance \(1.2\), but the required native ratios are still not computed. The procedure changes the auxiliary read clocks, not the original cross-read Ward observable, bare mass or running stiffness.

## The remaining unbounded range

For \(N\ge96\) return to \(h=2\), whose compact ratio enclosure has an analytic tail certificate. Replay the complete low-momentum cube and add the published positive shell upper bound before division, as in the [original eight-norm reference](../majorana_elimination/ward_two_clock_diagonal_endpoint.md). Unlike its sign proof this replay also keeps the **lower** enclosure of each late dominant ratio. With distortion \(\eta=2\), the same six-reading criterion now gives a uniform conditional lower bound \(11/100\) on the normalized negative numerator over \(N\ge96\). Approximate certified lower bounds in the four outward cells are \(0.11680,0.14558,0.16596,0.17892\). The [tail replay](check_ward_heavy_six_diagonal_uniform_tail.py) requires the original immutable interval routines (it checks both digests) and strictly certifies \(11/100\) by rational operations. Use \(\texttt{--source-dir}\) and \(\texttt{--cell}\) with \((96,128),(128,192),(192,384),(384,0)\), where zero is unbounded above.

Together, these results cover every \(3\mid N\ge36\) with **six** actual norm inputs rather than eight. If the actual within-spin ratios on the original signed law obey the stated compact distortions at the indicated two clocks, the original heavy Ward numerator is strictly negative. No comparison between the true interacting ratio and its compact reference is assumed as a result of the replays. The orientation determinant is a separate condition.
