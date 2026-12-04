# Reusing independent native Ward histories without a diagonal bias

Keep the original heavy mass and running coupling, physical sources, AP signs, Pfaffian orientation and all within-history marks. At finite cutoff, arrange all raw one-history tape entries used in the ordered two-history reader in a real vector \(R\). If a slot already contains a product on the same history, that product is **one coordinate** of \(R\), not a product reconstructed across histories. Separate primitive labels may be included only with their correct law and weights. Use the common native, positive gauge sampling law (or a certified positive importance law with its full tape likelihood in \(R\)); this is not division by the pointwise Pfaffian. For the original independent-history scalar reader, write \(K(x,y)=R(x)^T A R(y)\), including the complete contraction weights. If any slot uses a differently defined row, concatenate both slot rows; do not replace either. The kernel's symmetric part \(B=(A+A^T)/2\) has the same integrated target since the two histories are identical in law and independent. A common positive scalar normalization can be suppressed for signs, but not when reporting physical units.

## Exact variance separation

For actual independent \(R_1,\ldots,R_n\) with \(\mu=\mathbb E R\), covariance \(\Sigma\), estimate the reader \(\theta_B=\mu^T B\mu\) by
\[
 U_B=\binom n2^{-1}\sum_{i<j} R_i^T B R_j .
\]
The diagonal is forbidden: contracting the empirical mean with itself adds \(\mathrm{tr}(B\Sigma)/n\), which is signed and could set the apparent small residual. No independent reader gets replaced by a coincident-history reader.

Writing \(X_i=R_i-\mu\), the exact decomposition is
\[
 U_B-\theta_B=\frac2n\sum_i \mu^T B X_i
       +\binom n2^{-1}\sum_{i<j}X_i^T B X_j .
\]
The two terms have zero covariance, and distinct centered pair terms (even with a shared endpoint) have zero covariance by independence and conditioning on the shared row. Consequently, for any symmetric \(B,C\),
\[
 \mathrm{Cov}(U_B,U_C)
   =\frac4n\,\mu^T B\Sigma C\mu+
     \frac{2}{n(n-1)}\mathrm{tr}(B\Sigma C\Sigma).
\]
This is an exact identity, not asymptotics or a claim that the summands themselves are independent. It applies directly to the signed simultaneous certificates \(B_{-P}\), \(B_{\widehat\delta}\), and their calibrated combinations (e.g. \(B_{-P}-r B_{\widehat\delta}\)). Reusing all pairs shrinks the quadratic noise term relative to using only disjoint pairs; for even \(n\) the latter has second term \(2\,\mathrm{tr}(B\Sigma B\Sigma)/n\). No asymptotic improvement is implied for a direction with sizable linear influence. Computation needs one tape per history and the formula \(\big[(\sum R_i)^TB(\sum R_i)-\sum R_i^TBR_i\big]/[n(n-1)]\), not a new native solve for every pair. Outward bounds or stable compensated evaluation are needed if these two aggregates nearly cancel.

## Certified inference can exploit a small original linear influence

A deterministic, or separately validated pilot, moment envelope \(0\preceq\Sigma\preceq S\), \(\mu=a+h,\;\|h\|\le d\) gives
\[
 L_B=\mu^TB\Sigma B\mu\le
      (\|S^{1/2}Ba\|+d\|S^{1/2}B\|_{\rm op})^2,\quad
 T_B=\mathrm{tr}(B\Sigma B\Sigma)\le\mathrm{tr}(BSBS).
\]
The latter follows from \(S\otimes S-\Sigma\otimes\Sigma=(S-\Sigma)\otimes S+\Sigma\otimes(S-\Sigma)\succeq0\), even for indefinite \(B\). A verified anisotropic support set can replace the Euclidean radius before the supremum. If the relevant native direction is genuinely null for the one-history fluctuation, \(L_B=0\), the standard deviation scales as \(1/n\) rather than \(1/\sqrt n\). Neither flat-background cancellations nor pointwise signs certify that hypothesis.

For independent blocks of \(n\) genuine histories, use their median of \(U_B\). If \(4L_B/n+2T_B/[n(n-1)]\le e^2/4\) then each block has failure probability at most \(1/4\) by Chebyshev. For odd \(k\) blocks, simultaneous signs of \(J\) prescribed readers follow with coverage error at most \(J\sum_{j=(k+1)/2}^k {k\choose j}(1/4)^j(3/4)^{k-j}\), plus any pilot failure probability. Covering signs at one cutoff is not proving the all-cutoff theorem. Samples from a local Gibbs chain are not iid; an independently proved total-variation bound for the entire collected tape law can be added to the coverage error. Formal irreducibility, rejection of single-link proposals, or local acceptance probabilities do not give this bound.

## Exact negative control and status

The replay uses integer rows with nontrivial centered signed covariance. In one indefinite quadratic reader the one-history drift is identically zero while the forbidden diagonal has nonzero bias. In other readers there is genuine linear drift, including mixed reader covariance. Exhaustive histories validate the centered expansion, expectation and covariance by integer identities for three reader matrices and \(n=2,3,4,5\). This is a certificate design for ambient measurements. It neither produces original unrestricted heavy histories nor proves the native uniform sign or changes the official score.
