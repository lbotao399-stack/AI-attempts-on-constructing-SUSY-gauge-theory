# C14: actual all-degree scalar mass-source bound at arbitrary thermal slices

This extends the original signed scalar mass subalgebra beyond two antipodal cuts, but for **unconditional** coefficients only. It uses the actual canonical transfer and all positive hole occupation factors from [the all-degree proof](c14_complete_antipodal_mass_source_subalgebra.md). Bare \(m=-t\), \(0\le t\le1/2592\), fixed original gauge coupling and any original allowed thermal period with positive signed trace. No replacement of Pfaffian orientation, approximation in the coupling, or fixed-terminal restricted normalization.

For each of \(q\) selected distinct thermal slices put all its local scalar mass source variables in the single slice deformation \(b_t+\sum_x s_x\Pi_x\). In the frozen coherent representation its relative hole-Fock coefficient \(B_i\) for multiindex \(\nu_i\) satisfies
\[
 \|B_i\|_\infty\le\prod_x \frac{c^{\nu_{i,x}}}{\nu_{i,x}!}, \qquad c=\frac6{1-t}.
\]
All same-slice contacts are in this full coefficient, not replaced by products of individual first derivatives. If desired, allow an extra separate bounded physical adjoint spatial multiplication \(E_i\) at that cut and replace \(B_i\) by \(E_i B_i\); the operator norm pays \(\|E_i\|_\infty\). The factors act on the original Gauss-subspace transfer and preserve the Majorana grading.

Order the cuts cyclically and let \(\ell_i\ge1\) be the steps between successive cuts, so \(\sum_i\ell_i=N_t\). With the native unmarked transfer \(T=J^*J\) and \(S=JJ^*\), insertion at a cut replaces the transfer by \(J^*B_iJ\). The identity \(J T^{\ell_i-1}J^*=S^{\ell_i}\) and cyclicity give the **actual** unnormalized coefficient
\[
 \operatorname{Tr}\left(B_1S^{\ell_1}\cdots B_qS^{\ell_q}\right).
\]
The original antiperiodic thermal boundary yields the ordinary physical trace, not a supertrace; scalar mass sources are even. No antipodal separation is needed. Apply noncommutative trace Hölder with \(p_i=N_t/\ell_i\) for \(S^{\ell_i}\) and infinity for each bounded \(B_i\):
\[
 |\operatorname{Tr}(B_1 S^{\ell_1}\cdots B_q S^{\ell_q})|
 \le \prod_i \|B_i\|_\infty
       \prod_i(\operatorname{Tr} S^{N_t})^{\ell_i/N_t}
 = Z\,\prod_i\|B_i\|_\infty .
\]
In particular each unconditional normalized coefficient is bounded in absolute value by the product of caps, and the weighted absolute coefficient sum over all multiindices is at most \(\exp(c\sum_{i,x} r_{i,x})\) for nonnegative radii with bounded total, uniformly in the number and positions of marked slices. If factors \(E_i\) are supplied multiply by their sup norms. The same coefficients are present on the fully integrated exact blocked image where the normalized kernels and signed Fubini identities apply. No inference about the fixed-terminal or partially integrated conditional law is made.

This estimate is a bound on a coefficient **after** the complete signed integral, or with a specified product of bounded adjoint probes. It does not bound the variation of the full signed joint history measure, or yield binwise relative domination for arbitrary times. Noncommutation matters: even for \(S=I\), the product of three positive rank-one projectors onto the real unit vectors proportional to \((1,0),(1,1),(-1,2)\) has trace \(-1/10\). The arbitrary-cut argument does not recover the antipodal positivity result, which requires exactly two reflected segments to obtain a square. General odd/spin/color sources, fixed final gauge, nonlocal conditional source norms, and the actual tuned running trajectory are still not covered, so no C14 gate closure.

For a countable choice of summable radii, this is a bound uniform over finite selections. It alone does not establish any thermodynamic or continuum convergence. Independently checked for adjacent slices, even degree across the seam, cyclic grouping and the scope of factorized tests.
