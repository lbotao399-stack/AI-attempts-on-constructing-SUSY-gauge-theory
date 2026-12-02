# Projective calibration without premature signed normalization

Take a common positive reference \(\mu\), two genuine unnormalized real densities \(w_N,w_M\), transported fit marks \(F_N,F_M\) and held-out marks \(H_N,H_M\). Set \(\alpha=E(w_N F_N)/Z_N\), \(\eta=E(w_N H_N)/Z_N\), \(Z_N=Ew_N\ne0\). Write \(w_M=c w_N+e,\ \|e\|_2\le r\) for a reference scalar \(c\). With \(Y=F_M-\alpha\), the fitted fine constraint fixes \(E[eY]=k=-c E[w_N(F_M-F_N)]\), not generally zero. Use the uncentered Gram \(G=E YY^T\); otherwise unknown partition effects are lost.

If \(k\notin\mathrm{ran}G\) or \(k^TG^+k>r^2\) the proposed calibration and discrepancy bound are incompatible. Otherwise write \(e_0=k^TG^+Y\), \(R^2=r^2-k^TG^+k\), and \(K_\perp=K-E(KY)^T G^+Y\) for a test \(K\). Its fine unnormalized moment ranges exactly within
\[
E[(cw_N+e_0)K]\ \pm R\|K_\perp\|_2
\]
over the signed comparison class. This follows by projection and Cauchy–Schwarz, with extrema along \(K_\perp\); boundedness/positivity restrictions shrink the class. Test \(K=1\) for the partition sign \(s\), then \(K=\epsilon s\pm(H_M-\eta)\) for the normalized held-out ratio tolerance. The same uncertainty is used for numerator, denominator, and every cofactor row; it is not separately amplified by dividing early by a poorly bounded signed partition. If \(1\) lies in the fitted span, this calibration fixes the signed partition exactly relative to the discrepancy class.

One may collect the original complete cofactor rows together with \(Z_M\) in the same residual Gram ellipsoid and apply the single-ball determinant certificate without independently reweighting the two original histories. The needed physical unnormalized discrepancy, mass conversion and partition control remain open.

More finely, let \(\mathcal P_i\) be the actual common history filtration projections and \(\Delta_i=\mathcal P_i-\mathcal P_{i-1}\), including the constant component separately. Separate discrepancy bounds \(\|\Delta_i e\|_2\le r_i\) imply the calibrated upper certificate
\[
E[eK]\le\inf_\lambda\{\lambda\cdot k+\sum_i r_i\|\Delta_i(K-\lambda^TY)\|_2\}.
\]
This is immediate by summing orthogonal conditional increments and preserves exact cancellation of all layers above a measurable early test. For a truly normalized path ratio \(R_i=\prod_{j\le i}r_j^{\rm ker}\), with each conditional mean of \(r_j^{\rm ker}\) equal to one, the squared increment norm is exactly \(E_{\rm ref}[R_{i-1}^2\operatorname{Var}_{\rm ref}(r_i^{\rm ker}\mid\mathcal F_{i-1})]\). Actual signed initial and source terms must still be included in the corresponding budgets.

For positive normalized Markov histories, a separate telescoping compares the actual target prefix, a single changed transition, and the reference future. If \(K_i=E_{\rm ref}(K\mid\mathcal F_i)\), the contribution at layer \(i\) is \(E_{\rm tar,prefix}E_{\rm ref}[(r_i^{\rm ker}-1)K_i\mid\mathcal F_{i-1}]\). If the conditional transition is a product and the exact backward mark \(K_i\) uses only fresh links \(S_i\), the other ratios integrate to one. The absolute contribution is bounded by the target-prefix mean of \(\sqrt{\chi^2_{i,S_i}\operatorname{Var}_{\rm ref}(K_i\mid\mathcal F_{i-1})}\). This avoids a squared prefix ratio, but only actual support of the complete backward mark counts. Signed prefixes require variation norms and a separate nonzero normalization.
