# Adjacent-depth cross defects for the actual marked hierarchy

At consecutive UV depths \(j,j+1\), block the actual co-tuned histories to the **same** retained physical lattice and gauge/wave/source chart. Keep the original signed evaluation and the full coincidence dictionary. With \(z_j=Z_j(0)\ne0\), the complete adjacent defect is
\[
 E_j(J)=\frac{z_jZ_{j+1}(J)-z_{j+1}Z_j(J)}{z_jz_{j+1}}
       =G_{j+1}(J)-G_j(J),\qquad G_j(J)=Z_j(J)/z_j.
\]
Vacuum factors at either depth cancel. The cross product uses separately evaluated vacuum and marked coefficients. Do not replace it by a same-background product or by two independently chosen normalization measures. This is the observable error to supply alongside [the shell-coordinate comparison](MIXED_BOUNDARY_COMMON_SHELL_STABILITY.md).

Use any finite labelled source chart, quotienting by degrees greater than \(d\); odd labels anticommute and even labels commute. For \(X_j=G_j-1\), the connected logarithm is the finite algebraic polynomial
\[
 K_j=\sum_{k=1}^d\frac{(-1)^{k+1}}{k}X_j^k.
\]
In a submultiplicative coefficient norm and for \(\|X_j\|,\|X_{j+1}\|\le M\),
\[
 \|K_{j+1}-K_j\|
 \le (1+M+\cdots+M^{d-1})\|E_j\|.
\]
Indeed telescope each power difference, keeping the order of multiplication. A summable \(\sum_j\|E_j\|\) both bounds \(X_j\) and gives convergence of the **whole** sequence in that chart, with the same constant times the defect tail for the connected coefficients. The finite-degree operation needs no complex zero-free test as a function of the sources, but still needs the actual signed scalar vacuum and estimates in all physical charts; this complements [the conditional subsequence interface](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/286). Uniform complex seminorms or moving-contact compatibility are separate demands. Independent exact replay: 1,024 graded coefficient-norm comparisons with integer data.

## What would make the adjacent defect summable?

A separate \(O(1/\beta_j)\) defect estimate is not summable when \(\beta_j\asymp j\). It is enough, however, to identify a **vanishing common-chart primitive** \(A_j\) for the nonsummable-looking contribution, i.e. \(E_j=A_{j+1}-A_j+R_j\) with \(A_j\to0\) and \(\sum_j\|R_j\|<\infty\). Then \(G_n-G_m=A_n-A_m+\sum_{j=m}^{n-1}R_j\), and the same connected Lipschitz bound applies to any two endpoints. The running correction must be constructed as the same labelled physical insertion on each scale, not fitted independently to numerical residuals.

Another precise supplier uses a true common-chart interpolation in \(u=1/\beta\), with all relevant coordinates matched and even density and contact jets transported on the same trajectory. If its normalized marked derivative \(\partial_u G\) is uniformly bounded in the coefficient norm, and the two endpoints represent the neighboring depths up to errors \(r_j^\pm\), then
\[
 \|E_j\|\le C|u_{j+1}-u_j|+\|r_j^+\|+\|r_j^-\|.
\]
For \(\beta_j\asymp j\) and bounded increments this provides \(O(j^{-2})\) plus the two genuine common-chart errors. The normalized derivative is the signed centered density derivative, including explicit source and coordinate response:
\(
\partial_u (Z(J)/Z(0))=[\partial_u Z(J)-G(J)\partial_u Z(0)]/Z(0).
\)
A bounded derivative on isolated depths, or derivative at fixed bare coupling instead of fixed relevant chart coordinates, does not prove this interpolation. The first practical chart should contain the vacuum, one separated original Ward coefficient, and one complete collision coefficient. That keeps the first error certificate small without dropping contacts. The actual signed adjacent defect estimate is open.
