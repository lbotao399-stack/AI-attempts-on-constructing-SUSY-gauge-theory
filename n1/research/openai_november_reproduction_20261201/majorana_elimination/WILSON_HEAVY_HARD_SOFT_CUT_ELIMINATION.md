# Heavy cut: exact hard elimination leaves a signed soft Schur Pfaffian

In the native reduced skew chart, retain the side-wise Takagi splitting and exact oriented multipliers. Whiten the true hard modes to internal unitary skew matrices \(J_A,J_D\); whiten the soft modes with the selected clipping floors. Order the two even-dimensional hard groups before the soft groups and use the actual ordered permutation sign. Write the hard block
\[
 H=\begin{pmatrix}J_A&C_{hh}\\-C_{hh}^{\mathsf T}&J_D\end{pmatrix},
\]
the mixed hard-to-soft block \(F\), and the direct soft skew matrix \(L\) (including \(C_{ss}\)). If \(q=\|C_{hh}\|<1\), then \(H\) is invertible and exactly
\[
 \operatorname{Pf}\begin{pmatrix}H&F\\-F^\mathsf T&L\end{pmatrix}
 =\operatorname{Pf}H\,\operatorname{Pf}(L+F^\mathsf T H^{-1}F).
\]
This follows by unit-determinant skew elimination and continues through all soft Pfaffian zeros.

Relative to the cut hard sides, use the square root fixed by continuation along the bridge from zero. The hard Pfaffian ratio is
\(\exp(\tfrac12\operatorname{Tr}\log(I+J_D^{-1} C_{hh}^{\mathsf T}J_A^{-1} C_{hh}))\). With \(f=\|C_{hh}\|_{\mathrm F}\), the series gives \(|\log(\operatorname{ratio})|\le (f^2/2)[-\log(1-q^2)/q^2]\). This uses a nuclear bound \(f^2\) on the quadratic perturbation and operator bound \(q^2\) on its powers, not a trace cost linear in the hard bridge. Either hard cutoff \(\lambda_A,\lambda_D\) bounds the corresponding whitening factor; the Frobenius budget of the actual hard bridge is at most the full original \(\|B\|_{\mathrm F}/\sqrt{\lambda_A\lambda_D}\), and can use the squared original native Green kernel instead of the square of an \(\ell^1\) spatial sum.

If the original cross blocks are written \(C_{hs}, C_{sh}\) in the same native frames, the two same-side soft entries of \(F^\mathsf T H^{-1}F\) are bounded in norm by \(\|C_{sh}\|^2/(1-q^2)\) and \(\|C_{hs}\|^2/(1-q^2)\). Its off-diagonal cross coefficient is bounded by \(q\|C_{sh}\|\|C_{hs}\|/(1-q^2)\), cubic in the original bridge pieces. This follows by the diagonal and off-diagonal bounds on \(H^{-1}\) from its two-block Neumann series. The same-side corrections must be retained before using even-cut rank or clipped bounds on the **effective** soft bridge. These controls are pointwise in the native chart; they do not evaluate its signed normalized physical weight or settle the unrestricted heavy Ward ratio.
