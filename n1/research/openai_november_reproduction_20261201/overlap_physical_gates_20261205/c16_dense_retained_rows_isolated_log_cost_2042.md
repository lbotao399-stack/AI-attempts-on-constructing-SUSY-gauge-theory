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

## Direct pressure supplier on the full native collar

No hard-mode packet estimate is in fact needed for the extensive expectation. Write \(\mu_{\rm bare}\) for normalized Wilson times the actual collar and \(f(U)=|\operatorname{Pf}(CD_m)|\le1\) for the physical massive weight, normalized in the same convention at every \(U\). Then \(\mu_m=f\mu_{\rm bare}/\mathbb E_{\rm bare}f\). Nonnegativity of the relative entropy \(\mathrm{KL}(\mu_m\Vert\mu_{\rm bare})\) implies
\[
 {\mathbb E}_{\mu_m}[-\log f]\le\log[Z_{\rm bare}/Z_m]\le CV.
\]
The last bound uses the temporal-tree Wilson upper for \(Z_{\rm bare}\) (drop the nonseam-independent terms as in the earlier pressure proof), and the thermal-box Pfaffian lower for \(Z_m\), with matching leading \(-\frac92 V\log\beta\). All factors are on the original support. At \(s_0=m^2/(1-m^2)\), exact massive normalization gives \(\det(D^\dagger D+s_0I)=f^4/(1-m^2)^n\) for complex matrix dimension \(n\). Hence the expected negative log determinant at \(s_0\) is \(O(V)\). At any fixed polynomial \(s=N^{-k}\) choose an integer \(p\) large enough that \(s\ge s_0^p\) at large \(N\). For \(x\in[0,1]\), \((x+s_0)^p\le 2^{p-1}(x^p+s_0^p)\le2^{p-1}(x+s)\), so the same expected bound, with \(k\)-dependent constant, follows. Adding the full bounded row sum has log determinant at most \(CV\) by bounded operator norm and dimension. Thus \({\mathbb E}F_U(I)\le CV\) directly without any assumption on the weighted microscopic packet. This argument does not infer an inverse moment from an expected log.

As a consequence, if \(\mathcal F_{\rm ext}\) is any actual exterior sigma field, all but \(\varepsilon\) of exterior mass have conditional mean cost at most \(C_A/\varepsilon\), by the tower rule and Markov. On those exterior fibers, at least half of the true conditional law has cost at most \(2 C_A/\varepsilon\). This statement samples the original conditional law, and does not show that a prescribed deterministic witness inside the fiber has small cost or that the fiber's orientation and source constraints hold. Coarse-stationary endpoint pairs with both marginals equal to \(\mu_m\) similarly permit a union bound. The conclusion also bounds a new test port *if its positive energy is pointwise dominated by a fixed multiple of the omitted row energy*; arbitrary extra outputs lack that domination.

**Accretive determinant comparison when the insertion matches.** Let \(A\) be an actual accretive endpoint with strictly positive \(H_A=\Re A\), and let \(R\succeq0\) be the same omitted positive row energy. Write \(A^{-1}=H_A^{-1/2} K H_A^{-1/2}\), where \(K=(I+iH_A^{-1/2}\Im(A)H_A^{-1/2})^{-1}\) is a contraction. For \(X=H_A^{-1/2}R^{1/2}\), each exterior trace obeys
\(\left|\operatorname{Tr}\bigwedge^j(X^\dagger KX)\right|\le \operatorname{Tr}\bigwedge^j(X^\dagger X)\)
by exterior multiplicativity and the Hilbert–Schmidt product bound. Expanding the determinant gives
\[
 1\le \left|\frac{\det(A+R)}{\det A}\right|
 \le\det(I+R^{1/2}H_A^{-1}R^{1/2}).
\]
The lower inequality follows by differentiating \(\log|\det(A+tR)|\): the derivative is \(\operatorname{Re}\operatorname{Tr}[(A+tR)^{-1}R]\ge0\). If \(A=D_m+E+\sum_{\rm ret}P_i\) with \(E\succeq0\), exact physical overlap gives \(H_A=mI+(1-m)D^\dagger D+E+\sum_{\rm ret}P_i\). Thus the native isolated log cost applies after factoring \(1-m\); monotonicity removes \(E\), even if it is not stationary. The same bound halves for the modulus of a compatible Majorana Pfaffian (both endpoints must be represented by the actual antisymmetric matrices). It does not give the Pfaffian's sign, a lower massless floor, or equality with unrelated source contacts. Any C16 claim must match the original rows, normalization, and actual conditional auxiliary before using this comparison.
