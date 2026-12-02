# A coefficient budget for mark mismatch on coupled suffixes

Suppose the two coupled histories agree on retained gauge data and the source rows can be put in the same ordered fine Hilbert chart. Let \(J_1,J_2\) be their actual linear row transport maps in that chart. For any ordered \(r\)-fermion exterior source, the operator difference on its tensor powers telescopes; alternation is a contraction. Thus
\[
 \|\wedge^r J_1-\wedge^r J_2\|
 \le r\max(\|J_1\|,\|J_2\|)^{r-1}\|J_1-J_2\|.
\]
No positivity of a marked density is needed. If \(L_i\) are the two linear standardized evaluations of the retained exterior source in that chart, the difference on a unit source can be bounded by
\[
 \|L_1-L_2\|\|\wedge^rJ_1\|
 +\|L_2\|\,r\max(\|J_1\|,\|J_2\|)^{r-1}\|J_1-J_2\|.
\]
For a fixed roster containing higher-degree contact terms, sum the bounds with the actual ordered coefficients, and with degree zero treated directly. The same inequality holds on each realized agreement path and can be averaged by Cauchy--Schwarz, requiring an \(L^2\) chart-mismatch cost times an \(L^2\) transport/mark norm. A pure gauge path TV estimate supplies neither quantity. Without a common fine chart the claimed operator difference is not defined; only a constructed embedding that respects source order and relative normalization makes this a native source estimate.

For two independently coupled Ward histories, first apply this comparison to each original signed-normalized source profile. The signed product difference obeys the exact Leibniz telescope and must retain the two actual denominators; any common amplitude factor must be divided only after that paired comparison. This provides a source-map budget for an eventual implementation, not a claim that the actual Majorana blocking is linear or that the full native source has already been transported. Generated nonlinear source terms need their complete coefficient maps and contact contributions.

## Separate conditional drift from likelihood covariance

On a common aligned suffix \(s\), let \(b_{i,\xi}(s)=\mathbb E_{q_i}[B_{i,\xi}\mid s]\) be the two comparator means on a common augmented fine fiber. The overlap contribution is \(\int \sup_\xi|b_{1,\xi}-b_{2,\xi}|\,d(P_1\wedge P_2)\); replacing this by a raw mark mismatch before projection is generally stronger than necessary. If \(L=dq_2/dq_1\) exists on the fiber, then exactly
\[
 b_{2,\xi}-b_{1,\xi}
 =\mathbb E_{q_2}(B_{2,\xi}-B_{1,\xi})
  +\mathbb E_{q_1}[(L-1)(B_{1,\xi}-b_{1,\xi})].
\]
The first piece is signed map drift; the second is bounded by \(\sqrt{\chi^2(q_2\|q_1)\operatorname{Var}_{q_1}(B_{1,\xi})}\). For any common ordered conditional filtration the covariance is the sum of products of matching centered martingale increments, so a weighted Cauchy bound avoids a multiplicative depth factor. For a genuine conditional local heatbath, gradient bounds on each revealed backward expectation must include the derivative of the future conditional kernel. In a smooth density chart, that derivative is precisely the sum of the conditional expectation of the direct mark derivative and its covariance with the conditional score \(\partial\log q_{\rm future}\). The original contact terms can enter both contributions.

If the native determinant has standardized floor \(c_N\), a combined path and mark budget \(\eta_N=o(c_N/N)\) permits a first-crossing threshold \(\eta_N\ll\lambda_N\ll c_N/N\). Exceptional probability then tends to zero and normalized error is \(o(N^{-1})\), rather than the unnecessarily balanced choice \(\lambda_N=\sqrt{\eta_N}\). This is conditional on the original two-history comparison reducing to the standardized error and on the native floor; neither the drift nor the centered fiber covariance is currently bounded at that scale.
