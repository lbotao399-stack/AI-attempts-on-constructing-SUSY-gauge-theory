# Finite-cutoff certification of the direct folded Ward readout

Use the common-measure quadratic bracket in
[FOLDED_MAGNETIC_CLOCK_READINGS](FOLDED_MAGNETIC_CLOCK_READINGS.md).
The following gives a deterministic enclosure procedure at a fixed admitted
period and \(m=-1/2592\). It does not evaluate the original endpoint at
any nontrivial physical period and does not claim a uniform sufficient margin.

Use the complete original *undivided* row vector \(f(U)\), with every
oriented source, original normalization factor common to its trace,
and centered difference retained. Its entries can be expanded as finite
link polynomials with exact algebraic coefficients, since the native
Majorana insertion is a complementary Pfaffian, not a divided inverse.
Any convention-dependent imaginary constants are handled by taking
the actual real readout components after the original contractions.
The desired bracket is a quadratic form \(Q(x)=x^T A x\) of the two
complete independently integrated histories: \(x\) lists their common
one-history means, and \(A\) is symmetric. All scalings by a common
positive gauge normalization cancel for its sign.

For \(X=E_{\max}-E(U)\ge0\), replace the true positive gauge weight
\(e^{\beta X}\) by the finite polynomial \(S=S_L(\beta_- X)\)
with rational \(0<\beta_-\le\beta=4\log N\) and exponential Taylor sum
through \(L\). Given \(0<\epsilon<1\), require
\((\beta-\beta_-)E_{\max}\le\epsilon/2\),
\(L+1\ge6\beta_- E_{\max}\) and \(2^{-(L+1)}\le\epsilon/2\).
The Poisson upper-tail Chernoff bound, or the exponential series
with exponential Markov, gives
\(e^{-x}S_L(x)\ge1-2^{-(L+1)}\) when \(x\le (L+1)/6\).
Therefore
\((1-\epsilon)e^{\beta X}\le S\le e^{\beta X}\) simultaneously.

Normalize by the *pure* polynomial mass (not by an absolute or signed
Pfaffian). The mean \(\mu\) and covariance \(\Sigma\) of \(f\) under this
law are exactly computable as finite sums: expand the product of link
polynomials; each independent quaternion coordinate vector is Haar on
\(S^3\), its odd coordinate moments vanish, and its even moments are
sphere monomial moments. Compute all products \(f_i f_j\) before
combining means. Under the true pure gauge density the row mean is
\(\mu+\Sigma^{1/2}v\) for some \(\|v\|\le c\),
\(c=\epsilon/[2\sqrt{1-\epsilon}]\). Indeed the positive weight ratio
\(\rho=e^{\beta X}/S\) lies in \([1,(1-\epsilon)^{-1}]\);
\(x-\mu=\operatorname{Cov}(f,\rho)/\mathbb E\rho\).
For every linear projection apply Cauchy–Schwarz and use
\(\operatorname{Var}\rho/(\mathbb E\rho)^2\le(M-1)^2/(4M)\) for
\(\rho\in[1,M]\); this follows by maximizing
\((M-\mathbb E\rho)(\mathbb E\rho-1)/(\mathbb E\rho)^2\).
Null directions of \(\Sigma\) have zero covariance.
Thus a simultaneous rigorous lower enclosure is
\[
 Q(\mu)-2c\sqrt{\mu^T A\Sigma A\mu}
 -c^2\max\{0,-\lambda_{\min}(\Sigma^{1/2}A\Sigma^{1/2})\}.
\]
A positive value certifies the signed numerator at that period.
This method involves no Pfaffian division, comparison of unrelated
ensembles, or pointwise product of the two histories. The polynomial
and all exact Haar moments may be prohibitively large; no nonzero
physical sign has been certified. No determinant or uniformity is
supplied by the algebra.
