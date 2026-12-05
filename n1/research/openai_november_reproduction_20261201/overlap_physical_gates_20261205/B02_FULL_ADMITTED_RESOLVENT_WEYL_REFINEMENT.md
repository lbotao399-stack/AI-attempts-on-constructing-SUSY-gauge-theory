# Independent root Weyl audit and full-resolvent refinement

No blocking issue found in the chart-localization comparison. Width-one neighbor ribbons work for either sign and when crossing a coordinate root plane: subsequent coordinate segments differ by translation by a single transverse step, and noncommuting unitary factors stay in order. The direct-sum commutator Schur proof identifies padded output chart coordinates with original sites before taking the \(\ell^2\) norm of chart labels; gauge factors preserve that norm. The two direct-sum donor tail placements are each controlled by the square partition. Hilbert-Schmidt cancellation of the random site frame is exact because it is a right-column unitary commuting with the cutoff. The patch-polynomial argument uses only the finite-stencil \(H_{\max}\) bound and \(0\le1-H_{\rm patch}^2/H_{\max}^2\le1\), not admissibility of the patch. Threshold, enlarged-chart case, and spectral absorption all check. Hard/dressed pressure split is correct subject to the stated true \(\operatorname{Tr}B\) bound; preserve the separate raw contribution of exact zero fibers of positive bare measure.

## Optional sharper rooted comparison: use the full native resolvent, not a patch

On the N=32·3^j same-history family, massless_source_action_range.md Eq. (1) in degree zero plus translation invariance implies the stronger one-face \(\mathbb E_\nu D_p\le C/\beta\). The true normalized vacuum is nonnegative; \(E E_W\le UV/\beta+O(Ve^{-2V})\) and each translated orientation cost is nonnegative. Let chart support have spacing \(L\asymp C_0/\eta\), enlarge to \(L'=L+w\) if necessary, and include nested outer halos of width \(w=\lceil C\log(2+\beta)\rceil\).

For each chart extend the local tree gauge and seam-rephasing arbitrarily to a full sitewise unitary, so its conjugated *full native* \(H_j\) still has the original gap. Take \(H_f\) on the same full thermal torus, free, using seam outside that chart's halos by the matching site rephasing convention. These are both genuinely gapped; no ungapped finite patch enters this step. Split \(H_f-H_j=\Delta_{\rm in}+\Delta_{\rm out}\), where \(\Delta_{\rm in}\) contains all stencil hops wholly inside the largest halo, with their exact sign/color matrices. Its individual link mean squared norm is \(CL'^2/\beta\) from the exact ribbons; \(\Delta_{\rm out}\) has uniformly bounded norm and input support at distance at least \(w-1\) from the chart interior. Let \(f\) be a deterministic chart-right vector in that interior, \(\delta_t=(g^2+t^2)^{1/2}\) the donor gap denominator. Since \(R_{f,t}f\) is deterministic, a bounded-stencil Cauchy sum gives
\[
 \|\Delta_{\rm in}R_{f,t}f\|_{L^2(\nu)}
 \le CL'\beta^{-1/2}\delta_t^{-1}\|f\|.
\]
For the outer piece conjugate the free resolvent by the exponential of a small fixed multiple of graph distance to the input support. The donor conjugation perturbation is at most \(g/2\) by its bounded nearest-neighbor stencil, so the weighted resolvent norm is at most \(2/\delta_t\). This, followed by the bounded stencil norm, gives \(C e^{-cw}\delta_t^{-1}\|f\|\). The actual left resolvent is uniformly at most \(\delta_t^{-1}\). Thus the exact sign resolvent subtraction, integrated with \(\int\delta_t^{-2}=\pi/g\), gives
\[
 \|(D_j-D_f)f\|_{L^2(\nu)}
 \le C(L'\beta^{-1/2}+e^{-cw})\|f\| .
\]
This removes the binomial truncation degree factor from the random chart error. It uses a full actual gap, not a claim that the box boundary preserves it.

To keep free dimension counting on the small auxiliary torus, restrict both full operators' outputs to the inner halo and embed. Input \(\chi_j f\) and retained output halo are identical for the corresponding full-free and auxiliary-free hopping polynomials to degree \(cw\): reserve an additional buffer before the auxiliary periodic seam. Both exact tails are \(O(e^{-cw})\), and the direct sum of these comparisons has that bound by \(\sum_j\chi_j^2=1\). For deleted actual output outside the inner halos use the off-diagonal original-overlap kernel vector bound after chart labels are pulled back:
\[
 C e^{-cd(x,y)}\left(\sum_j{\bf1}_{x\notin{\rm halo}_j}\chi_j(y)^2\right)^{1/2}.
\]
It vanishes unless \(d(x,y)\ge w\), so vector Schur bounds this direct-sum remainder by \(Ce^{-c'w}\). The exact actual commutator [D,\chi] is bounded separately as in the audited note. Random chart-right unitary cancels column by column from the full HS norm of the remaining comparison. The resulting expected squared error/V is \(C L'^2/\beta +Ce^{-cw}\), so the root's same spectral transfer gives \(C\eta^4+C\eta^{-4}/\beta\) at \(L\ge w\), threshold \(\eta\gtrsim\beta^{-1/8}\). For \(L<w\) the same estimate with \(L'=L+w\) is \(O(\eta^4)\): after dividing by \(\eta^4\), the extra part is \(O(w^8/\beta)\). Choose the fixed multiplier in \(w\) large so all deterministic tails can be absorbed and the small HS tail negligible; no sharp constant asserted.

If one only has the weaker one-face \(C\log(2+\beta)/\beta\) bound, retain that factor (but still remove the three further powers). This extends the moderate window only. No deep root pressure inference, exact-zero exclusion, or score increment.