# Independent-chain Ward determinants: exact variance without counting pairs as independent

This applies to the finite evidence in majorana_elimination/rhmc_ward_multiperiod.md (as recorded through 8b0c34613808651fd7496435820249e08c632728). Its fixed bare mass \(-1/2592\) differs from the outstanding B08.3.3 endpoint \(-1/2\); the arithmetic enclosure is not an ensemble or thermalization interval. The 47 Pfaffian certificates apply to the sampled configurations only.

Let \(X_i\) collect the original common-normalization real cofactor readings from one independent chain; average all its correlated origins/checkpoints within the chain first. Let \(h(x,y)=x^T A y\) be a symmetric polarization of the chosen determinant (numerator or denominator, with the existing fixed orientation and copies of each row placed in the correct coordinates). For iid chains with mean \(\mu\) and covariance \(\Sigma\),
\[
\widehat\theta=\frac{1}{n(n-1)}\sum_{i\ne j}X_i^TA X_j,\qquad
E\widehat\theta=\mu^TA\mu.
\]
The exact pathwise correction from the biased plug-in determinant is
\[
\widehat\theta=\bar X^TA\bar X-
\frac1{n(n-1)}\sum_i (X_i-\bar X)^T A(X_i-\bar X).
\]
Decompose \(X_i=\mu+\xi_i\); the first-order term is \((2/n)\sum_i \xi_i^T A\mu\), and the degenerate term is the original off-diagonal sum with \(\xi_i\). They are uncorrelated, and two distinct unordered terms in the degenerate sum are uncorrelated even if they share one seed, by conditioning on that seed. Consequently
\[
\operatorname{Var}(\widehat\theta)=\frac4n\mu^TA\Sigma A\mu+
\frac{2}{n(n-1)}\operatorname{tr}(A\Sigma A\Sigma).
\]
For numerator and determinant with symmetric matrices \(A,B\), the cross-covariance substitutes \(\mu^TA\Sigma B\mu\) and \(\operatorname{tr}(A\Sigma B\Sigma)\); the shared rows and chains are retained. This is a population formula, not a confidence enclosure from these samples. A cutoff-dependent total variation control on the whole stationary versus initialized chain-feature law would pay the explicit bias separately, not increase the formal pair count.

For phase-quenched chains, include the exact sign in the complete per-configuration cofactor feature before averaging, with no separate per-row rescaling. If \(X\) instead contains signed *conditional readings* after divided Pfaffian, their stationary mean over the absolute-Pfaffian law is the signed physical numerator divided by the absolute partition. The determinant then differs from the original unnormalized one only by the positive square of that partition. Sign agreement on finitely many checkpoints does not justify leaving the sign out at the population level. No evaluation at \(m=-1/2\), no thermalization theorem, and no scored gate follows.
