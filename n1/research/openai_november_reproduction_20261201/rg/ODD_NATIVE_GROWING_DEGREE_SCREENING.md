# Growing-degree native odd-source screening

The original, signed, all-period angular estimate in [all-period clipping](../majorana_elimination/all_period_clipped_normalization.md) gives the same good inverse and absolute bad cofactor control at **all** source degrees. Here it is combined with a crossed-block Pfaffian interpolation, rather than a count of individual Wick matchings.

Let \(I,J\) be disjoint sets of time slices separated by periodic distance \(d\). A source on either set is an exact sum of Grassmann row monomials of odd degree in that set, with each row supported in the indicated set (no spatial support restriction). Normalize all rows to Euclidean norm at most one, and let \(A_I,A_J\) be uniform bounds on the sums of absolute coefficients for these expansions. They include the charge and source conventions. Allow bounded gauge dependence. The degree of the complete insertion is at most \(2k\). These hypotheses apply to symbols after any exact coherent source conversion; no assertion that an arbitrary operator supported on multiple times has such a representation is needed.

On a physical good configuration, write \(K\) for the native skew contraction, with \(\|K\|\le C_b\beta\) and \(\|\mathbf1_I K\mathbf1_J\|\le C_b\beta e^{-c_bd/\beta}\). The latter follows by the weight \(d_{\rm time}(\cdot,I)\) in the [native one-slice argument](ODD_NATIVE_RADIAL_TIMELIKE_SCREENING.md), whose Lipschitz constant remains one. Preserve the AP seam. Restrict \(K\) to \(I\cup J\), and interpolate \(K_z=zK+(1-z)\operatorname{diag}(K_{II},K_{JJ})\) on \(0\le z\le1\). Then \(\|K_z\|\le C_b\beta\). For row matrix \(R\), an even \(2h\)-row compression satisfies
\[
  |\operatorname{Pf}(RK_zR^{\mathsf T})|
  \le\|K_z\|^h\det(RR^\dagger)^{1/2}
  \le(C_b\beta)^h .
\]
Indeed, square the Pfaffian and take the exterior determinant bound on the two row frames; the Gram bound also covers linearly dependent rows. The interpolated Pfaffian at \(z=0\) is zero because both row counts are odd. Its derivative is exactly a sum over cross entries with complementary Pfaffian cofactors. Each derivative entry costs \(C_b\beta e^{-c_bd/\beta}\); each complementary cofactor costs only \((C_b\beta)^{h-1}\). Thus at \(z=1\) an individual degree \(2h\) word costs \(4h^2(C_b\beta)^h e^{-c_bd/\beta}\), without a Wick factorial.

On the bad set use the original undivided complementary Pfaffian comass \(a^{-h}H_a\), not a fieldwise ratio. The verified all-degree clipping controls its integral by \((C_b\beta)^h e^{-c'_b\beta^2}\) in the original signed \(Z\) units. Therefore
\[
 |C_{IJ}|
 \le A_I A_J (C_b\beta)^k
   \big[4k^2e^{-c_bd/\beta}+C_b e^{-c'_b\beta^2}\big].
\]
In particular any such family with \(k\log\beta+\log^+(A_IA_J)=o(\beta^2)\) screens faster than every inverse power of \(N\) when \(d\) is at least a fixed positive fraction of \(N\). The same applies to two slabs separated by that distance, with time widths diverging, if their exact completed symbols obey the stated odd-degree and coefficient budgets.

For products of at most \(O(k)\) uniformly bounded canonical rows on each individual slice, the exact coherent half-conjugation gives bounded linear rows and bounded contractions as in the one-slice argument. Expanding the two row types and all possible partial matchings gives the conservative coefficient budget \(\exp(O(k\log(k+2)))\). That class thus includes \(k=o(\beta^2/\log\beta)\) and arbitrary fixed polynomial external renormalizations. This calculation does not assume a positive fixed-field measure on the exceptional set, a global physical gap, or an estimate at the actual tuned negative mass beyond the angular cutoff.

The adjacent exact checker exercises the odd block zero and every signed cross-cofactor derivative on deterministic integer matrices; it does not evaluate the interacting integral.
