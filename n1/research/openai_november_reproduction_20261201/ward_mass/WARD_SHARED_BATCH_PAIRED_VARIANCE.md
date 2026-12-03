# Complete paired Ward estimators from a shared batch

Let \(X\) be the complete real vector of undivided signed one-history source coefficients at the prescribed mass, time and AP seam. Keep the original positive gauge integration reference, signed source-free Pfaffian, and cofactor contacts as separate entries. For a real symmetric matrix \(A\), \(h(X,Y)=X^\top A Y\) on two independent gauge histories has mean \(q=\mu^\top A\mu\), \(\mu=\mathbb E X\). The same \(h\) covers a determinant or a fixed ratio contrast after symmetrization. A full batch of \(n\) independent histories permits
\[
U=\binom n2^{-1}\sum_{i<j}h(X_i,X_j)
=\frac{(\sum_i X_i)^\top A(\sum_i X_i)-\sum_i X_i^\top A X_i}{n(n-1)}.
\]
The self-pair subtraction is exact. Reusing all distinct pairs does not make them independent. Write \(M=\mathbb E XX^\top\), \(\Sigma=M-\mu\mu^\top\), \(\sigma_h^2=\operatorname{Tr}(AMAM)-q^2\), and \(\zeta_1=\mu^\top A\Sigma A\mu\). Then
\[
\operatorname{Var}(U)=\frac{2\sigma_h^2+4(n-2)\zeta_1}{n(n-1)}
=\frac{4\zeta_1}n+\frac{2\operatorname{Tr}(A\Sigma A\Sigma)}{n(n-1)}.
\]
Indeed disjoint pairs have zero covariance and those sharing exactly one index have covariance \(\operatorname{Var}(X^\top A\mu)=\zeta_1\). For the second expression expand \(M=\Sigma+\mu\mu^\top\). Neither variance formula requires a fourth-order source moment on one history. If deterministic upper enclosures are available, Chebyshev supplies a prespecified finite-period probability certificate, not a deterministic sign theorem. Proposal sampling, data-dependent fitting and correlated gauge histories need separate calibration. One possible workflow is to fit a contrast on an independent pilot batch, freeze it, and certify its held-out mean and variance with the original signed vacuum assessed separately. Replacing independent histories by independent fermion replicas on a *single* gauge history instead supplies only entries of \(M\), not \(q\).

Verification: exhaustive BigInt evaluation of \(3^n\) ordered batches for each \(n=2,\ldots,8\) checked the mean and both-copy overlap variance using a three-atom signed fixture. For the complementary shared-covariance method in [the quadratic certificate](WARD_JOINT_QUADRATIC_RATIO_CERTIFICATE.md), 750 exact congruence checks covered fraction-free Schur elimination: a positive pivot \(p\) reduces to \(pB-vv^\top\), a zero pivot requires its off-diagonal row to vanish, and a negative pivot rejects PSD. This also handles singular source covariance. An independent two-row fixture, with vacuum coefficients \(+1,-1\) and source rows \((1,0,0,1),(0,2,2,0)\), has total unnormalized determinant \(-3\) and signed vacuum zero. It checks the need for the separate normalization test. All examples are algebra fixtures; no native \(N=36\) integral or asymptotic gate was certified.
