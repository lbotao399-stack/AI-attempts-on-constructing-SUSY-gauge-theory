# C15: isolate source-side defects without identifying a soft spectral cluster

On the original positive-Pfaffian support put
\[
 X=|H|^{-1/2}P_\eta W,\quad P_\eta=1_{(0,\eta]}(|H|),\qquad
 \chi_\ell(X)=\det_{\mathbf H}(I+\ell X^*X).
\]
Use the same physical operator and same angular history at all insertion strengths. For **any** decomposition \(X=Y+Z\) on this field with \(\operatorname{rank}_{\mathbf H}Y\le r\), for \(\lambda\ge1\),
\[
 \frac{\chi_{\lambda b}(X)}{\chi_b(X)}
 \ \le\ \lambda^r\frac{\chi_{\lambda b}(Z)}{\chi_b(Z)}
 \ \le\ \lambda^r\exp\!\left((\lambda-1)b\|Z\|_{\mathrm{HS},\mathbf H}^2\right).
\]
Indeed, the singular-value min–max inequality gives \(s_{j+r}(X)\le s_j(Z)\). One way to see it is to restrict to the nullspace of \(Y\) and intersect with the codimension-\((j-1)\) trial space for \(Z\). The scalar function \(h(t)=(1+\lambda bt)/(1+bt)\) is increasing, bounded by \(\lambda\), and satisfies \(\log h(t)\le(\lambda-1)bt\). Apply these facts to the ordered squared singular values. No commutativity, determinant cancellation between different fields, lower singular bound on \(Y\), or replacement of \(\chi_b(X)\) in the measure is used.

In particular, in the real link-dressed parametrix identity \(H A=W+E\), let \(U\) be any quaternionic orthogonal projection on the **source domain**, of rank at most \(r\). The identity yields the admissible choice
\[
 Y=-|H|^{-1/2}P_\eta E U,\qquad
 Z=|H|^{-1/2}P_\eta H A-|H|^{-1/2}P_\eta E(I-U).
\]
It is fine for \(U\) to select actual coordinates chosen after inspecting the field. It need not commute with the Hamiltonian and need not agree with a projection onto its low modes. For the actual dyadic shells \(I_j=(s_j/2,s_j]\) and \(P_j=P_\eta1_{I_j}(|H|)\), the true remaining trace satisfies
\[
 b\|Z\|_{\mathrm{HS},\mathbf H}^2
 \le 2b\eta\|A\|_{\mathrm{HS},\mathbf H}^2+
        4b\sum_j s_j^{-1}\|P_jE(I-U)\|_{\mathrm{HS},\mathbf H}^2 .
\]
The first term uses the spectral inequality \(\|\,|H|^{-1/2}P_\eta H\,\|\le\sqrt{\eta}\) for the Hermitian operator \(H\). This estimates the desired column-dressed quantity directly, not the number of soft lattice modes.

For the existing native Gaussian shell weights, taking \(\lambda=C(j+2)\) gives the sufficient integrable factor \(\exp(Cr\log(2+r)+C L^2)\), \(L=b\|Z\|_{\mathrm{HS},\mathbf H}^2\), under precisely the original \(J1_{\mathrm{inner}}\chi_b(X)\) weight. It follows from absorbing the linear \(\lambda L\) by a fraction of the Gaussian and summing the remaining polynomial shell weights; if a sharper factor is needed, retain the exact ratio \(\chi_{\lambda b}(Z)/\chi_b(Z)\). The difference from a soft-spectral cluster split is that a few actual source directions (e.g. columns supported on a defect), even if they couple to *many* eigenmodes, cost only \(\lambda^r\). The physical existence of such low-cost source subspaces for enough rough exteriors, and the weighted probability of their complement, remain to be proved. No heatbath closure or score credit.
