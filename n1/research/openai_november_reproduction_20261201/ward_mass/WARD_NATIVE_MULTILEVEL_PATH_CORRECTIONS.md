# Native multilevel corrections with exact same-path covariance

Keep the original signed heavy Ward path, the full independent-history law, all AP source and contact terms, and the oriented vacuum. Every raw vector below includes the same native path weight and any fixed common positive normalization. The complete expensive vector is F. On the *same* physical path compute a ladder A_0,A_1,...,A_K=F of cheaper approximations or partial solves. They need not be unbiased, and none substitutes a frozen-flat or truncated gauge law for the sampled path. Use a common selection event for every component.

## Sequentially adaptive evaluation

Conditional on the underlying full path (and frozen training), define deterministic continuation probabilities q_l in (0,1]. A decision q_l may use all data evaluated through A_{l-1}, such as a cheap chart check, observed residual or estimated additional solve cost. It cannot depend on a fresh unobserved continuation coin or data not yet evaluated. A hypothetical full path defines the A and q that *would* be encountered; any additional algorithm random seed can be drawn up front and included in this conditioning. Starting with A_0, take a fresh q_l-coin once level l-1 was reached, stop on failure, and otherwise evaluate level l. Write I_l for the event of reaching l, P_l=q_1...q_l, P_0=1. The returned vector is
\[
  Y=A_0+\sum_{l=1}^K \frac{I_l}{P_l}(A_l-A_{l-1}).
\]
The actually used P_l is known when level l is taken. Put I_0=1. For any authenticated exact stopping case, the remaining residual is zero, so eliminate such levels before starting. A fallback branch not certified by the approximations may use q_l=1; this avoids additional thinning variance on that step, but it does not undo earlier thinning. In particular put q_1=1 on an uncertified path to guarantee a full replay if all later q also equal one.

Given the full path, E I_l=P_l and E Y=F. The identity
\[
Y-F=\sum_{l=1}^K\left(\frac{I_l}{P_l}-\frac{I_{l-1}}{P_{l-1}}\right)R_l,
\qquad R_l=F-A_{l-1},
\]
is exact by summation by parts. The brackets are orthogonal martingale innovations for the fresh nested coins. Their conditional variances are P_l^{-1}-P_{l-1}^{-1}; hence the full covariance is
\[
\operatorname{Cov}(Y)=\operatorname{Cov}(F)+
\mathbf E\sum_{l=1}^K(P_l^{-1}-P_{l-1}^{-1})R_lR_l^T.
\]
The formula includes all cross-coordinate covariance and correctly prices a cheap but correlated level. Predicting conditional squared residuals from registered pilot data changes efficiency, not unbiasedness. Independently repeat entire paths and their own fresh coins; on these outputs the direct two-history Ward U-statistic still estimates the original products. One coin cannot be shared across histories. Expected extra work is \(\mathbf E\sum_l P_l c_l\) for the hypothetical same-path stage costs \(c_l\), plus A_0 and path generation. Distinct tests may optimize on a simultaneous raw basis, but should count the variance and range after randomized evaluation, not after replacing skipped paths by A_0.

## Pointwise range from certified stage differences

For confidence based on exact native independent twins, bound each transformed correction with a certified difference envelope \(|H(A_l-A_{l-1})|_j\le b_{lj}\). This can follow at level l-1 from certified current and next residual tolerances via their sum, even though the actual difference has not been computed. Select q_l (or disable thinning in an earlier step) so that on every retained branch \(P_l\ge b_{lj}/L_{lj}\) for preallocated finite caps \(L_{lj}\) in all used contrasts. Then the total deviation of HY from HA_0 is at most \(\sum_l L_{lj}\). A proposed cap with \(b_{lj}/L_{lj}>P_{l-1}\) is infeasible: q_l≤1 is not a cure. Use an expanded registered range there, or enforce earlier survival floors that guarantee feasibility. Any deterministic arithmetic tube for a taken difference is divided by the exact P_l; an inexact probability may not be substituted in the weight for a different Bernoulli law. Using rational continuation coins selected by certified comparisons keeps this bookkeeping simple. A validated variance with a huge range may still be insufficient for a practical Ward sign.

For an exact illustrative scalar fixture, A_0 is zero, A_1 is an independent fair ±1/10, and F adds an independent fair ±1/1000. Use \(P_1=1/2,P_2=1/100\), hypothetically also evaluating level 1 on every exact level-2 call. Incremental costs 1 and 100 give expected extra cost 3/2 and exact variance 201/10000. Single-stage thinning of the full 101-cost evaluation at the same expected spend uses probability 3/202 and has variance 1010101/1500000. The fixture is synthetic. Near a certified selected-inverse chart, the practical trial is a sequence of paired original source solves with residual enclosures; the original Pfaffian error must be included when the full raw vacuum and currents are not yet known. No unrestricted N36 cheap coverage, native covariance gain, Ward sign, or score increment is claimed.

The companion replay passes 2,163 exact comparisons. It additionally allows path-dependent adaptive probabilities and tests a pair of correlated output coordinates and every reached-level branch.
