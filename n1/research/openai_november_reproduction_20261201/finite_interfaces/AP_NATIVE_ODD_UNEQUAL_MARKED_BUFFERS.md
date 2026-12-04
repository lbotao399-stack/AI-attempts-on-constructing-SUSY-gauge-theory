# Native AP odd control with unequal marked buffers

Keep the original Wilson–Majorana AP history, even \(N\), \(m=\mu/N\), \(|\mu|\le1\), two original reflected cubic marks at cyclic separation at least \(\alpha N\), and the known free ratio \(r_0\ge c_\alpha N^{-9}\). The mark half factors are unchanged. Insert any number of the original bounded-duration, bounded-spatial-support, small-angle or internally palindromic native clusters in the actual clock slots. The different clusters are at least \(g_*\) apart cyclically, after the fixed placement offsets, with \(g_*\) a sufficiently large constant. Write \(h_s,h_t\ge2\) for one plus the minimum actual clock distance from each mark to all clusters, with the same placement convention. There need not be equal buffers at the two marks. In the modified native AP history's own vacuum normalization,
\[
 \left|\frac{r_U}{r_0}-1\right|
 \le C\left(h_s^{-2}+h_t^{-2}+\frac{N^6}{(h_sh_t)^5}\right).
\]
In particular \(J=\Theta(N)\) is still allowed. When one buffer is macroscopic, the other needs only \(h/N^{1/5}\to\infty\), not \(h/N^{3/5}\to\infty\). For equal buffers the sufficient exponent remains \(3/5\). This is fixed-history control at the stated bare mass, not a claim about the actual interacting critical trajectory or the ambient ensemble.

## Native AP resolvent and block estimates

Use the cut-space native AP inverse of AP_NATIVE_AP_RESOLVENT_PACKED_DIPOLES, with no spatial difference on the linear Majorana modes in a cubic mark. In its notation \(D^{-1}=G+GV(I-K)^{-1}WQ_0G\). The finite-dimensional per-cluster Schur inverse comes from the actual isolated-cluster thermal expectation via the trace-square identity, including the same AP seam. Each changed cut still represents the actual ordered cluster evolution; the free comparison uses its original duration. The original normalized covariance uses the inverse with the *modified* monodromy. Nothing here replaces the native vacuum by a product or demands that this product remain large.

Write \(B_j=(I-K_{jj})^{-1}\), \(B=\mathrm{diag}(B_j)\), \(K_{\mathrm{off}}=K-\mathrm{diag}(K_{jj})\). The established \(B_j\) bounds and the actual free AP decay give
\[
 \|(BK_{\mathrm{off}})_{ij}\|\le C(1+d(i,j))^{-3},
 \qquad
 \sup_i\sum_{j\ne i}\|(BK_{\mathrm{off}})_{ij}\|\le C'(1+g_*)^{-3},
\]
and the same column-sum bound. Thus the true inverse exists, with \((I-K)^{-1}=(I-BK_{\mathrm{off}})^{-1}B\) of uniformly bounded Hilbert norm. Clock packing yields, for \(p>1\) and a mark \(x\),
\[
 \sum_j (1+d(x,j))^{-p}
 \le C_p \left[h_x^{-p}+g_*^{-1}h_x^{1-p}\right].
\]
All spatial coordinate kernels use the true flat AP Fourier estimate, including both cyclic images, uniformly after the bounded mark half factors. In particular the row and column attaching one mark to the cluster interface have norm \(\le C h_x^{-5/2}\), by squared summation with \(p=6\). The resolvent correction to any same-mark pair of linear Majoranas is therefore \(\le C h_x^{-5}\). Equal-time contractions may include the original CAR contact; that contact is identical in the two histories and is not part of the correction.

For a cross-mark pair, expand \((I-BK_{\mathrm{off}})^{-1}\) over sequences of \(r\ge1\) visits. Some edge of each path has cyclic length at least \(\alpha N/(r+1)\), including possible repeated cluster labels (consecutive identical labels are absent). Reserve this edge, paying \(C_\alpha (r+1)^3N^{-3}\); sum the two surviving chains toward their own ends. If the reserved edge meets one mark, the other mark contributes its attachment row-sum \(C h_{\rm other}^{-2}\), and the other \(r-1\) factors are bounded by the cluster packing row/column sum. If the reserved edge is internal (\(r\ge2\)), the two marks give \(C h_s^{-2}h_t^{-2}\), and the remaining \(r-2\) cluster sums are small. The at most \(r+1\) choices and bounded factors sum geometrically. Consequently the original cross block differs from its flat value by at most \(C N^{-3}(h_s^{-2}+h_t^{-2})\) for each pair of original source modes. It is itself \(O(N^{-3})\).

## Contract the full cubic Wick polynomial

For one monomial in each cubic, order the six linear Majoranas as the three at \(s\) then the three at \(t\), with its inherited source-order sign. With true within-mark antisymmetric pair blocks \(A_s,A_t\) and cross block \(C\), set \(a=(A_{s,23},-A_{s,13},A_{s,12})^T\) and likewise \(b\) at \(t\). The exact Gaussian Wick contraction is
\[
 \operatorname{Pf}\begin{pmatrix}A_s&C\\-C^T&A_t\end{pmatrix}
 =-\det C + a^T C b .
\]
This includes the one-cross term; dropping it after perturbation gives an incorrect exponent. Original same-mark flat contractions vanish by the cubic color tensor; for each nonzero epsilon monomial the three colors are distinct and the original free covariance is color diagonal. The same holds for the unchanged free half factors in the source. Thus \(a,b\) are perturbative corrections, bounded by \(C h_s^{-5},C h_t^{-5}\). The difference in the determinants is bounded by \(C N^{-9}(h_s^{-2}+h_t^{-2})\) by cubic multilinearity. The one-cross sector has absolute bound \(C N^{-3}h_s^{-5}h_t^{-5}\). Sum original source monomials with their exact finite coefficients and reflected signs, then divide by the positive free \(r_0\) bound. No re-Wick-ordering of the actual operator is used. Before upper-bounding \(a^T C b\), its signed physical value can also be used as a finite-history diagnostic; the abstract entrywise estimates alone cannot neglect it.

The companion uses exact integers to replay the Pfaffian orientation and both Wick sectors on general signed blocks, and checks explicit weighted paths and the buffer scaling. It is a finite algebra and packing replay rather than a gauge average or a fit of the native asymptotic bounds.
