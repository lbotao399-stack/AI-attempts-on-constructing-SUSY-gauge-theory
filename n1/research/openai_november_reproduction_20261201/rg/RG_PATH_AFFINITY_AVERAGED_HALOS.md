# Averaged native path-affinity budget across retained scales

Let \(P,Q\) be two positive native path laws on the same aligned physical suffix variables, with conditional next-step kernels \(P_j,Q_j\). Include any initial comparison as step zero. For each common prefix denote \(b_j=1-\int\sqrt{dP_jdQ_j}\) in the convention \(H^2=1-\mathrm{affinity}\). Subtract the affine overlap of consecutive prefix lengths to obtain the exact identity
\[
 H^2(P,Q)=\sum_j\int\sqrt{p_{<j}q_{<j}}\,b_j
 \le\tfrac12\sum_j (\mathbb E_P b_j+\mathbb E_Q b_j).
\]
Null prefixes cost nothing in the exact sum. The inequality is just arithmetic--geometric mean on the positive overlap. A maximal coupling of the paths disagrees with probability at most \(\sqrt{\sum_j(\mathbb E_P b_j+\mathbb E_Q b_j)}\), by the usual affinity-to-TV inequality.

If on an actual good halo \(Q_j=e^u P_j/\mathbb E_{P_j}e^u\) with \(B=\operatorname{osc}u\), put \(f(s)=\log\mathbb E_{P_j}e^{su}\). Then
\(b_j=1-\exp(f(1/2)-[f(0)+f(1)]/2)\).
The second derivative is the tilted variance, bounded on \(0\le s\le1\) by \(\min(B^2/4,e^B\operatorname{Var}_{P_j}u)\) (use the prior mean as candidate center for the latter). The convex midpoint error is at most one eighth of a second derivative bound. Hence
\[
 b_j\le\min(B^2/32,\ e^B\operatorname{Var}_{P_j}(u)/8).
\]
An additive action constant costs zero. On bad halos use \(b_j\le1\); their expected cost is the actual sum of their probabilities under both native histories, not a required exterior-uniform inverse. If two depths share the bulk and differences are genuinely confined to a UV tail \(j\ge n\) with \(B_j=O(j^{-1})\) off summably rare bad halos, the square-summed deterministic budget is \(O(n^{-1})\) before the TV square root. This is an all-pairs tail criterion, not telescoping a nonsummable sequence of adjacent TV distances.

Use the resulting path mismatch in the aligned-suffix signed comparison and add the independent normalized mark mismatch. Initial-state mismatch, native average halo estimates and actual mark budgets must still be certified; it is not a critical or determinant-relative assertion.
