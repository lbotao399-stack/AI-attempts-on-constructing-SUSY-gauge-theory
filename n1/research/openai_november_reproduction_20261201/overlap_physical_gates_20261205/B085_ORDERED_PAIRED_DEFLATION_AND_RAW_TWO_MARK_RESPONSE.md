# B08.5: ordered-pair deflation and exact two-mark Pfaffian response

The original normalized pivot is \(A=D+\alpha Q^\dagger Q\), \(p_A=\operatorname{Pf}(\mathcal C A)\ge0\), and \(g_j=b\,s_j^{\mathbb H}(A)\) are its paired singular values in increasing order. Use exactly the original gauge density \(d\mu_g\). The estimating pressure \(p_B\), based on \(B_h=D+(h+a)E_h/b\), does not change the observable or the dynamical law. We extend the earlier one-pair estimate, and isolate when the second response of a single physical Pfaffian needs distinct pairs rather than the square of the worst inverse.

## Any fixed number of removed pairs, including exact-zero fibers

Let \(d\) and \(r\) denote the original complex dimensions of the low cluster and its coarse image. With \(\rho=h/(h+a)\), for every fixed \(j\ge1\) not exceeding the number of paired slots,
\[
 D_j(A):=\frac{p_A}{g_1\cdots g_j}
 \le C_{j,h}\,p_B\,\rho^{(d-r-2j)_+/2}.
\]
On singular fields define the left side by \(b^{-j}\) times the product of actual **retained** paired singular values, so it is continuous and nonnegative. To prove it, use the original uniformly bounded triangular Schur factors. Each ordered singular value of \(A\) is bounded below by a fixed multiple of the corresponding sorted singular value of \(\operatorname{diag}(L,C_H)\). In the latter comparison the \(j\) smallest pairs consist of \(k\le j\) low pairs and \(j-k\) hard pairs. Each hard divisor costs at most a fixed \(C_h\) in units of \(b\). The original low product after dropping \(k\) pairs is at most
\(m_h^{d/2-k}\rho^{(d-r-2k)_+/2}\).
Since \(b m_h=h+a\), division by the hard and low factors gives the claimed product with the weaker \(j\) exponent. Positivity and the limiting formula at exact nulls follow by adding \(\epsilon I\) at each fixed field and then taking \(\epsilon\downarrow0\), without varying its original cluster.

After original normalization,
\[
 \Pr_A(g_j<s,\mathcal F)\le
 C_{j,h}s^j\frac{Z_B}{Z_A}
   \mathbb E_B[{\bf1}_{\mathcal F}\rho^{(d-r-2j)_+/2}].
\]
In particular \(g_2^{-2}\le(g_1g_2)^{-1}\) on regular fields, so its mean is bounded if \(Z_B/Z_A\) is bounded. The probability estimate alone at \(j=2\) would not prove that moment, and there is still no bound on \(g_1^{-2}\).

## Exact raw two-mark bound with distinct underlying skew pairs

Let \(\mathcal A=\mathcal C A\) be the original complex skew matrix with the unitary canonical charge-conjugation normalization. Write \(B,C\) for any two original skew source derivative matrices, including a full local terminal correction if it is part of the stated source. Their actual trace norms will appear explicitly. Then
\[
 \big|[st]\operatorname{Pf}(\mathcal A+sB+tC)\big|
 \le C_0\,b^2 \|B\|_1\|C\|_1\,D_2(A).
\]
This is a universal single-Pfaffian Grassmann exclusion estimate, not an assumption that the actual lowest-mode overlap vanishes. To prove it, apply unitary congruence to the skew Takagi form with blocks \(\sigma_i\begin{psmallmatrix}0&1\\-1&0\end{psmallmatrix}\), where \(\sigma_i=g_i/b\). The determinant of that unitary congruence has unit modulus. In the coefficient exactly two distinct base blocks \(i,j\) are missing; all other variables are saturated by their original base pairs, so its absolute value is bounded by \(\prod_{\ell\notin\{i,j\}}\sigma_\ell\) times the absolute four-slot mixed Pfaffian of \(B,C\) on those slots. The largest remaining product is exactly \(b^2 D_2(A)\), also at original zeros.

It remains to justify a cutoff-independent sum over the removed pairs. Within their four slots the mixed coefficient is a sum of six products (two same-pair and four crossed). Summing the first type is bounded by \(\left(\sum_i|B_{i\bar i}|\right)\left(\sum_j|C_{j\bar j}|\right)\le\|B\|_1\|C\|_1\) up to the two orders; the diagonal paired bound is duality against a disjoint block phase matrix of operator norm one. The crossed products are bounded by the Hilbert–Schmidt Cauchy–Schwarz inequality after pairing complementary indices, each mapping used at most a fixed number of times. Their cost is \(C\|B\|_{\rm HS}\|C\|_{\rm HS}\le C\|B\|_1\|C\|_1\). This uses no rank-blind count of lattice sites, and covers arbitrary original compatible source matrices, not just Hermitian test directions. As a direct polynomial proof it also holds on exact zeros with positive bare measure.

If the actual matrix jet contains \(st\,C_{st}\), the raw coefficient additionally contains the linear term \(\partial_u\operatorname{Pf}(\mathcal A+u C_{st})|_{0}\), bounded by \(C_0 b\|C_{st}\|_1D_1(A)\) by the same paired-slot argument. This explicit contact cannot be omitted. Factors in the physical measure that are themselves differentiated (including gauge/source weights) must also stay in the response. In particular \((\partial_s p_A)(\partial_t p_A)/p_A\) at a **fixed field** is not covered by the two-distinct-block expansion and can pay the smallest paired inverse twice.

For a true integrated conditional generating function \(Z(s,t)=\int\operatorname{Pf}(\mathcal A(s,t))\,d\mu_g\) with \(Z(0,0)>0\) and fixed measure during these source derivatives, the exact connected derivative instead reads
\[
 \partial_{st}\log Z=\frac{Z_{st}}{Z}
       -\frac{Z_s}{Z}\frac{Z_t}{Z}.
\]
The first term uses distinct raw pairs and the actual mixed contact; the second is a product of **integrated** first pressures, not a same-field square. If \(Z_B/Z_A\), the actual normalized source norms at the physical scale, and the relevant conditional denominator all have the required bounds, this approach does not demand \(g_1^{-2}\) for this class of two-mark responses. It does not identify an unstated susceptibility with these generating derivatives. Matching the complete literal physical Ward/soft-mass source, and proving its own normalized budgets, remain necessary. No gate or score increment.
