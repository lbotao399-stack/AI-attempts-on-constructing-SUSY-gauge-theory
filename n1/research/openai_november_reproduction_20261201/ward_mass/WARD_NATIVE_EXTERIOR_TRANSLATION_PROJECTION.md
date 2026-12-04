# Full-exterior AP translation projection in the original Ward reference

This is a transport of the **whole configuration**, independent of the frozen-exterior native radial tests. It gives an exact estimator and a measurable test for removing temporal exterior fluctuations. It does not establish a physical endpoint sign.

Let \(W\) be the normalized original Wilson gauge law and \(F\) the vector of the original signed raw rows at the fixed insertion clock. All original source/sea/contact data remain in these rows. Let \(A=\sum_j\lambda_j|F_j|\) with fixed original positive weights (a vacuum term may also be included), and write
\[
  d\pi = (A/Z_A)dW,\qquad Z_A=\int A\,dW,\qquad R=F/A.
\]
The usual null-set convention sets \(R=0\) where \(A=0\). This \(\pi\) need not be translation invariant. Let \(T\) shift all gauge links by one clock and let \(G=\langle T\rangle\cong\mathbb Z/N\). Wilson action and product Haar law are invariant. At every shifted field we reevaluate **the same** signed AP rows, at the same clock/lag with the original insertions. Equivalently one may move the insertions with the correct AP spinor transport; dropping an AP seam sign in that equivalent implementation is not allowed. The proof does not require invariance of any individual signed marked row or of \(A\).

For a divisor \(r\mid N\) and \(k=N/r\), average over \(H=\langle T^k\rangle\) of order \(r\):
\[
 \bar A_H(x) = r^{-1}\sum_{h\in H} A(hx),\qquad
 \bar F_H(x) = r^{-1}\sum_{h\in H} F(hx),\qquad
 R_H = \bar F_H/\bar A_H .
\]
Then \(R_H=\mathbb E_\pi[R\mid \mathcal I_H]\), where \(\mathcal I_H\) is the sigma-field of \(H\)-invariant sets. Indeed for every bounded invariant \(\phi\), invariance of \(W\) gives \(\int\phi F\,dW=\int\phi\bar F_H\,dW\); use the same averaging on \(\int\phi R_H A\,dW\). This weighted conditional expectation therefore handles possible stabilizers automatically, and there is no assumption that each outer gauge history begins in a translated vacuum patch. Do **not** replace the ratio by an equal average of \(F(hx)/A(hx)\); starting from \(\pi\), that would generally change the expectation. Signed sums may cancel exactly and are never replaced by sums of magnitudes.

## In-orbit centered leakage and a sharp directional criterion

Fix a full orbit under \(G\), temporarily written as a list of \(N\) entries with repetitions allowed. Write \(a=N^{-1}\sum_s A_s>0,\quad c=(N^{-1}\sum_s F_s)/a\), and \(g_s=F_s-A_sc\). At a subgroup coset \(j\in\{0,\ldots,k-1\}\) use \(a_j=r^{-1}\sum_{m=0}^{r-1}A_{j+mk}\) and \(g_j^{(H)}\) similarly. Under the original full-orbit conditional reference this coset has probability \(a_j/(ka)\), **not** \(1/k\). Consequently
\[
 a\,z^T\operatorname{Cov}_\pi(R_H\mid \mathcal I_G)z
    =\frac1k\sum_{j=0}^{k-1}\frac{|z^Tg_j^{(H)}|^2}{a_j}.
 \tag{1}
\]
A zero denominator has zero numerator and no contribution. This is an *exact* exterior covariance residual, with the signed rows compared to their true common center. No separate large denominator error is charged in directions orthogonal to \(c\).

For the DFT \(\widehat g_\ell=N^{-1}\sum_sg_s e^{-2\pi i\ell s/N}\), roots-of-unity orthogonality gives
\[
 \frac1k\sum_j|z^Tg_j^{(H)}|^2
    =\sum_{d=1}^{k-1}|z^T\widehat g_{dr}|^2 .
 \tag{2}
\]
The DC mode vanishes by construction. If \(a_*\le a_j\le a^*\) with \(a_*>0\), divide (2) by \(a^*\) and \(a_*\) respectively for lower/upper bounds in (1). No positive lower bound is needed for the upper estimate of a coset audited directly by (1). A full \(G\)-projection (\(k=1\)) eliminates the entire first term in
\[
   \operatorname{Cov}_\pi(R_H)
     =\mathbb E_\pi[\operatorname{Cov}_\pi(R_H\mid\mathcal I_G)]
       +\operatorname{Cov}_\pi(c).
 \tag{3}
\]
The second is genuine orbit-to-orbit exterior covariance and is not claimed small. Equation (2) picks subgroups by **signed centered reader Fourier energy**, not magnitude or unweighted angle diagnostics. If sources were already averaged over the whole translation group at the level of \(F\) and \(A\) this improvement is identically zero.

## Use on the correct independent-history Ward observable

Let \(K\) denote an exact conditional-expectation operation in the original absolute reference, such as fixed-exterior angular/radial integration with the true absolute normalizer. Applying \(G\) or \(H\) to \(KR\) is still unbiased for the original signed mean; by Jensen its covariance cannot be larger than that of \(KR\). If computing \(K\) first, aggregate \(\sum_h A(hx)(KR)(hx)/\sum_h A(hx)\) at the sampled full configurations **using the actual whole-field weights**. One cannot simply replace this with \(\sum_h I(hx)/\sum_h a(hx)\), since different translated points may share different conditioning sigma-fields. A sequential conditional-expectation projection needs no commutation assumption. Formulae (1)–(3) apply to this sequence with raw numerator \(A\,KR\) and the same \(A\).

For the symmetric oriented Ward reader \(B\), let \(\mu=\mathbb E_\pi R\). Take **two independent original histories** and average each, producing \(\widehat\theta=R_{H}^{(1)T} B R_{H}^{(2)}\). Its expectation is \(\theta=\mu^TB\mu\). Its variance is exactly
\[
 2\,\mu^TB\Sigma_HB\mu+\operatorname{tr}(B\Sigma_H B\Sigma_H),\qquad
 \Sigma_H=\operatorname{Cov}_\pi(R_H).
\]
Both variance terms are monotone under the PSD decreases from conditional averaging, even for indefinite \(B\). For the trace term use the nonnegative mixed trace \(\operatorname{tr}(B S B D)\) for PSD \(S,D\), and expand with \(D\) the difference of two ordered covariance matrices. Equation (1) for \(z=B\mu\) is the relevant *linear* Ward variance monitor; the quadratic variance term must also be tracked. A shared translation index on two untranslated histories in general does not implement either history's weighted conditional expectation or remove the same-history covariance; do not use a common randomly sampled index as a substitute for independently projected histories.

For \(N=36\), inexpensive candidate subgroup orders are \(2,3,4,6\) before considering all \(36\) shifts. Signed row/coset scans should hold the insertion clock fixed, use the complete translated backgrounds (not translated marked pulses on an unchanged exterior), and report both (1) and the orbit-mean variability in (3) across actual exterior draws. All weights and original Wilson law stay fixed. The exact rational fixture checker verifies the averaging identity, centered covariance and its Fourier-norm equivalent by finite cyclic projection, nested covariance, and independent-history variance. It does not run a Wilson gauge draw.

**Scope of the three-pulse calibration.** The preceding three-pulse checker already loops over the complete support of the temporal source starts and includes a (1/36) clock normalization in its raw rows. If its reference is formed *after* that temporal averaging, repeating the full temporal orbit projection does not produce another gain. This new estimator is for a genuinely fixed-origin native exterior draw (or a reference with per-origin absolute weights). If existing raw rows and weights are already translation-invariant, use a different group or invest effort in the orbit-to-orbit term of (3).
