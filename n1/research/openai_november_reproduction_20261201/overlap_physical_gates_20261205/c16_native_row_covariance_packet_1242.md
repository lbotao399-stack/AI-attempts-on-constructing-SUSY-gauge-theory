# Quantitative second-block rank witness from the actual coarse conditional law

2026-12-11 12:42 UTC. Same-fine-operator sufficient criterion for a delocalized zero-mode packet. This is a conditional finite-probability bound, not a tail estimate on omitted exteriors or an award to C16.

Freeze the fine history, fine operator \(D\) and first transported coisometry \(A\). Restrict to a chiral kernel \(K\) of complex dimension \(k\). Suppose first-block admission gives \(A^\dagger A|_K\ge d I_K\) as a compressed form. Decompose the first-row image by actual disjoint second-block cells, with \(A_C:K\to\) the fine-to-first-block sites in cell \(C\). As \(A\) is contractive, \(\sum_C A_C^\dagger A_C\le I_K\). For a true second tree row \(B_C\) (normalization \(q^{-1/2}\) per site, \(q=81\) for a factor-three four-dimensional block), set \(Z_C=A_C^\dagger B_C^\dagger B_C A_C\).

On a row chart where the intermediate root-path variables can be independently integrated over the adjoint Haar group, with the root fixed, the reference average is
\[
 \mathbb E_{\rm Haar} Z_C=q^{-1} A_C^\dagger A_C .
\]
The diagonal terms use the actual unitaries. Every cross term contains an independent nonroot mean, which vanishes in the adjoint representation. This identity concerns the entire retained output of one cell, not a single color.

The actual positive conditional coarse law need not factor across cells. It suffices that in an actual revealed order, with \(\mathcal F_{C-1}\) denoting the past, one proves for each cell
\[
 \mathbb E[Z_C\mid\mathcal F_{C-1}]
        \ \ge\ \frac{c}{q}A_C^\dagger A_C ,
 \qquad \|A_C^\dagger A_C\|\le e.
\]
A true cell conditional density component of mass \(c\) dominating the reference Haar law would imply the first inequality, but is **not** assumed automatic; an equivalent direct moment estimate on the actual chart suffices. Constant \(e\) measures packet concentration in a single cell. This prevents replacing the law by full independent Haar at a volume-dependent density cost.

The conditional mean of the sum is at least \((cd/q)I_K\) pathwise. The fluctuation \(T=\sum_C(Z_C-\mathbb E[Z_C\mid\mathcal F_{C-1}])\) has orthogonal increments in Hilbert–Schmidt mean square. Since \(0\le Z_C\le A_C^\dagger A_C\le eI\),
\[
 \mathbb E\|T\|_{\mathrm{HS}}^2
 \le \sum_C \mathbb E \operatorname{Tr} Z_C^2
 \le e\sum_C\operatorname{Tr}A_C^\dagger A_C
 \le e k .
\]
It follows that the weakest singular value of \(BA|_K\) is at least \(\sqrt{cd/(2q)}\) with actual conditional probability at least
\[
 1-\min\{1,4q^2 ek/(c^2d^2)\}.
\]
This applies simultaneously to all vectors in the indicated packet, unlike a positive mean-square test for each separately. Under fully independent reference Haar the variance bound improves to \(ek/q\). The form uses complex dimension; one may convert multiplicities only after the actual quaternionic structure is pinned.

This can furnish a quantitative witness when each first-block cell contains only a small fraction of the packet in operator norm and the original conditional row has a uniform covariance component. For localized packets the single-site/two-chirality transversality test is different. This bound does not establish the row covariance on the actual conditioned exteriors, the law of \(e,d,k\), absence of protected failures, or a small-value tail below the stated threshold. Without control of omitted histories it cannot pay the annealed Gram log tail or next physical coarse integration.
