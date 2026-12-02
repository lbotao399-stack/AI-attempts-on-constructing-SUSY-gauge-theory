# Ward sign and residual from independent bounded Gram samples

Use the original \(t=N/3\), \(h=N/2-t\), signed partition \(Z\) and actual spectral Gram of [the physical Ward secants](../majorana_elimination/physical_ward_secant_variance.md). Its electric and full current vectors are \(e_i,u_i\) in each transition block (sum polarizations and degeneracies as in the donor). Let \(s_i=\sinh E_i\), \(A_i=\|u_i\|^2\), \(z_i=\operatorname{Re}\langle u_i,e_i\rangle\), \(C_i=A_i+\|e_i\|^2\). The complete independent-history numerators are
\[
 P/Z^2=2(X_+S_--X_-S_+),\quad
 \widehat\delta/Z^2=2(X_+A_--X_-A_+),\quad
 W=2(S_+A_--S_-A_+),
\]
where \(X_\pm,S_\pm,A_\pm\) sum \(e^{\pm hE_i}z_i s_i,\ e^{\pm hE_i}A_i s_i,\ e^{\pm hE_i}A_i\), respectively. This is the exact mean factorization, not a new spectral comparison.

Take \(i,j\) independently from the tilted positive measures with weights \(e^{+hE_i}\cosh E_i\,C_i\) and \(e^{-hE_j}\cosh E_j\,C_j\), with respective totals \(J_+,J_-\). These totals are neighboring-clock positive full-plus-electric Gram sums. Define \(\alpha_i=A_i/C_i,\ \gamma_i=z_i/C_i,\ t_i=\tanh E_i,\ c_i=\operatorname{sech}E_i\), omitting weight-zero blocks. Then \(0\le\alpha_i\le1,\ |\gamma_i|\le1/2\). The three random variables
\[
 t_it_j(\gamma_i\alpha_j-\alpha_i\gamma_j),\qquad
 t_i\gamma_i\alpha_j c_j-\alpha_i c_i t_j\gamma_j,\qquad
 \alpha_i\alpha_j(t_ic_j-c_it_j)
\]
have means \(P/(2Z^2J_+J_-)\), \(\widehat\delta/(2Z^2J_+J_-)\) and \(W/(2J_+J_-)\), respectively, by independent factorization. Their magnitudes are bounded by \(1,1,2\), so no division by \(W\), energy gaps or individual current amplitudes is needed. At any fixed cutoff an oracle for the two indicated original spectral draws would allow joint bounded-variable confidence intervals. A strict certified sign or a certified small ratio still requires adequate margins in these positive Gram units; no algorithm to sample the exact spectral draws is supplied here.

There is also a deterministic test when \(S_+>0>S_-\). For separate real trials \(\lambda_\pm\) define
\[
 R_\pm=\sum_i e^{\pm hE_i}s_i^2\|e_i-\lambda_\pm u_i\|^2 .
\]
Each is a nonnegative combination at the quadratic level, directly obtained from the complete electric/full Gram coefficients at the five original neighboring clocks (\(s_i^2=(e^{2E_i}+e^{-2E_i}-2)/4\)). Cauchy–Schwarz yields
\[
 |X_\pm/S_\pm-\lambda_\pm|\le \sqrt{A_\pm R_\pm}/|S_\pm|.
\]
If the projected trial fractions satisfy \(\lambda_+-\lambda_->\sqrt{A_+R_+}/|S_+|+\sqrt{A_-R_-}/|S_-|\), the actual \(P\) is strictly negative with margin \(2Z^2|S_+S_-|\) times this difference after subtracting the radii. This avoids the common affine fit's \(t/W\) upper factor. The required signs and separation of the true oriented responses at the interacting negative endpoint are still open.
