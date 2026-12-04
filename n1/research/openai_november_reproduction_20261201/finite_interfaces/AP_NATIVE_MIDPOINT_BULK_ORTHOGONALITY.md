# Bulk orthogonality and subtracted positivity of the native midpoint defect

Use the original physical transfer support, graded coherent reflection and signed AP vacuum of AP_NATIVE_MULTIPOINT_PARTNER_DERIVATIVES and AP_NATIVE_MIDPOINT_PARTNER_BOUNDARY. Fix a single bounded Hermitian balanced original mark \(A\) and its actual partner \(B\). One boundary word contains \(2B/a\) smeared at link-reflection midpoint clocks \(s_j=a(j+1/2)\), \(0<s_j\le L<\liminf\mathcal T/4\), with Riemann-integrable \(f\) continuous at zero. Include any finite collection of bulk test words \(V_i\), each consisting of bounded original native marks, ordered on the reflected half-cylinder. Use the original homogeneous graded sectors, adjoint order and phases. Assume a common positive gap \(d\) between consecutive cyclic slots of the bulk-bulk entries and the bulk word with one boundary **\(A\)**, uniformly over the entire smear window including \(s=0\); for instance all bulk slots can be placed away from both ends of their half-cylinder and internally separated. Assume bare separated-word convergence on this chart, not operator-norm convergence of the partners.

## Crossed entries do not carry the escaped mass

Let \(S_a(f)\) denote the native reflected Gram vector of the one-partner boundary word. Every complete graded crossed word has the uniform bound \(4M_i/d\) by the one-slot complex-clock derivative theorem, where \(M_i\) is the product of the original operator norms including \(\|A\|\). There is no bound on \(\|2B/a\|\) in this estimate. Consequently
\[
 |\langle V_i,S_a(f\,1_{[0,\epsilon)})\rangle|
 \le (4M_i/d)\|f\|_\infty(\epsilon+a).
\]
Here \(\epsilon+a\) bounds the total midpoint-cell weight. Normal-family convergence of the separated analytic word and its derivative on compact subsets, plus the uniform one-slot error \(O(a^2)\), identifies the crossed entries on the whole interval as integrals of the separated continuum derivative, including its native reflection phase. At \(s=0\) this is legitimate because all crossed cyclic intervals still have strictly positive width. Thus the crossed entries have ordinary bulk limits, with no escaped-mass augmentation.

## Positivity of the full limiting Gram after subtracting the defect

On a common subsequence with bounded positive two-point measures \(\mu_a\) tending vaguely to \(\mu\), \(\mathcal T\to\mathcal T_*\), and \(\tau_a=\int\operatorname{sech}^2(ag/2)d\mu_a\to\tau\), write \(\kappa=\tau-\mu([0,\infty))\ge0\). For a finite family \(f_\alpha\) of smears of the same scalar mark, the limiting full native Gram \(G_{\rm nat}\) over \(V_i,S_a(f_\alpha)\) is given by the bulk-bulk limits, the crossed derivatives above, and the scalar native midpoint form in the boundary block. The latter has the extra term \(\kappa\,\overline{f_\alpha(0)}f_\beta(0)\).

Fix \(\epsilon>0\) first and form the positive native matrix with all smears replaced by \(f_\alpha1_{[\epsilon,L]}\). The forward kernel gains a geometric prefactor at most \(e^{-g(\epsilon-a/2)}\) relative to the absolute full midpoint transmission bound when \(a\le\epsilon\). The native reverse/AP wrap term is also uniformly exponentially decaying as \(g\to\infty\). Compact-frequency kernel convergence is an ordinary midpoint sum, so vague convergence gives exactly the truncated continuum spectral boundary block, without an escaped term. The mixed blocks converge to the truncated separated derivative integrals and the bulk block is unchanged. Next let \(\epsilon\downarrow0\). The continuum spectral kernels are uniformly bounded and converge pointwise, hence the truncated spectral block tends to the full continuum block by dominated convergence on finite \(\mu\). The crossed blocks converge by the shell estimate. Both limits preserve positivity, proving
\[
 G_{\rm cont}=G_{\rm nat}
 -\begin{pmatrix}0&0\\0&\kappa\,(\overline{f_\alpha(0)}f_\beta(0))_{\alpha\beta}\end{pmatrix}
 \succeq0.
\]
Subtracting a positive contact from a positive block is not justified by matrix positivity alone. The native separated-clock truncation is essential. In the same ordered limit (first \(a\to0\), then \(\epsilon\downarrow0\)), the shell-shell Gram tends to the displayed rank-one term, and its overlaps with every separated bulk word vanish. The limiting escaped direction therefore admits an orthogonal auxiliary realization relative to the tested bulk sector, without deciding whether the physical native \(\kappa\) is zero.

For the fixed two-level balanced benchmark \(g_a=a^{-1/2}\), the midpoint transmission tends to one, whereas both crossed transfer exponents with a bulk elementary mark at any fixed strictly interior physical time tend to zero. The exact replay checks 57,057 rational identities and inequalities: forward midpoint shell plus tail, the exponential cutoff-tail bound, and positivity of the reflected two-vector Gram with the reverse thermal wrap retained. These do not test the actual interacting ensemble.

This extends scalar-mark boundary positivity to multiword bulk tests, not to a product of several boundary insertions, colliding clocks, a new reflection convention, or a determination of any composite Ward contact. No score change.
