# Original and midpoint AP grams bound folded electric variance

For the two original \(16/32\) arcs at period 48 (more generally \(t,N-t\)), write \(w=(\lambda_r\lambda_s)^t(\lambda_r^{N-2t}+\lambda_s^{N-2t})\) and \(x=(\lambda_r^{N-2t}-\lambda_s^{N-2t})/(\lambda_r^{N-2t}+\lambda_s^{N-2t})\) on a transfer pair. Terms of zero weight need no ratio. Any common source padding may be included as a further multiplier in \(w\), held fixed when shifting the clock. Use the actual complete source columns, applying electric projectors before forming the joint original-current and electric Gram measure \(H(dx)\). Both arcs share the original \(Z_N\). Let \(H_j=\int x^j H(dx)\); the exact joint moment constraints include
\[
\begin{pmatrix}H_0&H_1\\ H_1&H_2\end{pmatrix}\succeq0,\qquad H_0-H_2\succeq0 .
\]
In particular \(H_1H_0^+H_1\preceq H_2\), including singular \(H_0\), because the block Gram kills its null directions. On support \([l,u]\), the stronger upper bound is \(H_2\preceq(l+u)H_1-luH_0\).

The midpoint folded weight is exactly \(w\sqrt{1-x^2}=2(\lambda_r\lambda_s)^{N/2}\), with the same common source factors. Denote the resulting joint Gram by \(H_m\), including the same factor of two and normalization. The scalar inequalities \(1-\sqrt{1-x^2}\le x^2\le 2(1-\sqrt{1-x^2})\) and the block Gram for functions \(1,\sqrt{1-x^2}\) give
\[
H_0-H_m\preceq H_2,\qquad H_2\preceq 2(H_0-H_m),\qquad H_2\preceq H_0-H_mH_0^+H_m.
\]
Thus original and midpoint companion Grams can bound the physical folded variance without directly estimating the rational \(x^2\) insertion.

For any fixed original coefficient pair acting through \(A+xB\), use \(A^*H_0A+A^*H_1B+B^*H_1A+B^*H_2B\), with cross terms included. This is a joint margin diagnostic and does not license fitting either electric holdout. It does not certify values of the required complete source Grams at \(N=48\), nor apply to a signed scalar measure after discarding the original positive transfer realization.
