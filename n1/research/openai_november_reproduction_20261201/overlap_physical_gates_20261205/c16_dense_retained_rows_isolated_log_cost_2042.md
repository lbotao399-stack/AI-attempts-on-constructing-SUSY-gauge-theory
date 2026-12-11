# C16 isolated reinsertion cost at a dense retained-row baseline

A bound for the normalized positive-energy row determinant on the actual gauge law. It is not an identity for the physical Dirac Pfaffian or for a new port absent from the retained family.

Let \(\{P_i(U)\}_{i\in I}\) be the actual positive contributions of the retained C16 blocking rows (including their fixed penalty factors), uniformly bounded as a sum, and covariant under coarse lattice translations. Assume a periodic cutoff compatible with the prescribed coarse partition. Let \(H=D^\dagger D+sI\) for the true AP overlap and \(s=N^{-k}\), \(k>0\) fixed. Define
\[
 F_U(S)=\log\det\left(H+\sum_{i\in S}P_i(U)\right)-\log\det H .
\]
For \(S\subseteq S'\) and \(i\notin S'\), the marginal of \(i\) decreases: use
\[
 F_U(S+i)-F_U(S)
 =\int_0^1\operatorname{Tr}\left[P_i
       \left(H+\sum_{j\in S}P_j+tP_i\right)^{-1}\right]dt
\]
and positive inverse order. Blocks of rows satisfy the same property with their summed insertion.

For any collection of pairwise disjoint translated clusters \(A_j\) of rows,
\[
 \sum_j [F_U(I)-F_U(I\setminus A_j)]\le F_U(I).
\]
Indeed telescope the successive deletions; removal of \(A_j\) after some other clusters have already been removed costs at least its removal from \(I\), by diminishing returns. This is pointwise, so exact correlations between stars, exterior, and row coefficients cause no problem. If any prescribed fixed cluster \(A\) has at least \(c_A V\) disjoint coarse translates, translation invariance under the original positive-mass gauge law gives
\[
 {\mathbb E}\left[\log \frac{\det(H+\sum_{i\in I}P_i)}
                                  {\det(H+\sum_{i\notin A}P_i)}\right]
 \le \frac{{\mathbb E}F_U(I)}{c_A V}.
\]

**Native pressure supplier already sufficient for this lemma.** Pointwise \(\sum_i P_i\preceq C I\), so \(F_U(I)\le\sum_\ell\log(1+C/(\sigma_\ell(D)^2+s))\). Suppose the existing hard-mode estimate on the supported law controls the unregularized inverse-square trace of hard modes by \(CV\), and leaves at most \(C(1+\mathcal E)\) exceptional modes, where \(\mathcal E\) is the true unweighted Wilson action. Hard terms then cost at most \(CV\) by \(\log(1+x)\le x\). Exceptional terms each cost \(O(\log(1/s))=O(\log N)\), even if their singular values vanish. The proved native curvature mean \(O(V/\beta)\) at \(\beta\asymp\log N\) yields \({\mathbb E}F_U(I)\le C_k V\), without a microscopic packet bound or control of rare tiny values. Therefore reinserting the actual omitted row cluster into the baseline with all other rows genuinely retained has expected log cost \(O(1)\) and positive-probability bounded cost under this unconditioned original law. If the supporting hard estimate is known only on a subdomain, the complement must be paid separately before applying the native expectation bound.

This is the log cost of a real missing cluster, not a random auxiliary background mask, and not the per-volume pressure used as a surrogate for an isolated determinant. It applies only to additions that already belong to the translated full family and at polynomial positive \(s\). An arbitrary Krylov or endpoint port lacks the dense retained family for this averaging argument. No cutoff-uniform massless limit, Palm conditional exterior bound, odd fermionic determinant comparison, or complete second-layer acceptance follows without matching this precise positive-energy marginal to the repository gate.
