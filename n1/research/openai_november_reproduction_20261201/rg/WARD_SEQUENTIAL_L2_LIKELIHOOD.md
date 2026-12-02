# Sequential common-likelihood budgets from conditional second moments

The [separated multiplicative error criterion](COMMON_L2_BUDGET_FROM_SEPARATED_MARKS.md) controls products by rare-event domination. A different criterion works for arbitrarily dependent sequential draws if the actual comparison ratios can be normalized **conditionally**. Let a positive reference probability have an increasing filtration \(\mathcal F_i\). Suppose the actual common normalized density for all source entries is \(R_m=\prod_{i=1}^m r_i\), with each \(r_i\) \(\mathcal F_i\)-measurable, \(\mathbb E_0[r_i\mid\mathcal F_{i-1}]=1\), and \(\mathbb E_0[r_i^2\mid\mathcal F_{i-1}]\le1+\delta_i^2\), where the \(\delta_i\) are deterministic bounds. Then \(R_i\) is a martingale and
\[
 \|R_m-1\|_{L^2(\mu_0)}^2
 =\mathbb E_0 R_m^2-1 \le \prod_i(1+\delta_i^2)-1.
\]
Iterate \(\mathbb E_0[R_i^2\mid\mathcal F_{i-1}]\le(1+\delta_i^2) R_{i-1}^2\). The algebra is valid for signed increments when the conditional mean and second moment really exist. It does not give a product factorization for a signed global amplitude with vanishing conditional partial partitions.

For a strictly positive common unnormalized target multiplier \(w\) with \(\mathbb E_0 w\in(0,\infty)\), there is an exact choice of increments. Reveal all its dependence by \(\mathcal F_m\), set \(h_i=\mathbb E_0[w\mid\mathcal F_i]\) and take \(\mathcal F_0\) trivial or already separately compared. Then \(r_i=h_i/h_{i-1}\) and the product is the correct global \(w/\mathbb E_0 w\). The look-ahead function \(h_i\) includes all future shapes of the actual lift, contacts and source law; the conditional ratios are not obtained by simply normalizing each bare link factor in advance. If \(h_i\) conditionally lies in \([m_i,M_i]\) with \(0<m_i\le M_i\) (the endpoints can depend on the past) and \(\log(M_i/m_i)\le a_i\) deterministically, then
\[
 \mathbb E_0[(r_i-1)^2\mid\mathcal F_{i-1}]
 \le (M_i-m_i)^2/(4M_i m_i)\le\sinh^2(a_i/2).
\]
To prove this, if \(u=\mathbb E_0[h_i\mid\mathcal F_{i-1}]\), the secant bound gives \(\mathbb E_0[h_i^2\mid\mathcal F_{i-1}]\le(M_i+m_i)u-M_i m_i\). Maximize after dividing by \(u^2\); the worst \(u\) is \(2m_iM_i/(m_i+M_i)\). This is sharp for a two-point conditional distribution. Therefore a square-summable oscillation estimate is enough for a common normalized \(L^2\) budget of \(\exp(\sum_i\sinh^2(a_i/2))-1\) in squared norm, which feeds the [determinant certificate](WARD_NORMALIZED_L2_LIKELIHOOD.md). For small oscillations this needs a sum of squares, rather than the sum of all multiplicative likelihood costs. A uniform polynomial one-link comparison alone remains too weak, and a physical estimate of the true conditional look-ahead oscillations is not presently known.
