# B08.5 research: two-endpoint protected contrast and marked leakage

2026-12-11 03:12 UTC. Exact finite-cutoff algebra for the original Hermitian overlap coordinate \(A_i=\Gamma D_i\) at two genuine endpoints \(i=0,1\), in one fixed frame; no interpolation through singular fields, no determinant or Pfaffian modification, and no score claim. The formula isolates the low response left by the 02:42 compact-edit high-window comparison.

Let \(P_i=\mathbf1_{\{0\}}(A_i)\), \(Q_i=I-P_i\), \(q_i=\operatorname{rank}P_i\), \(E=A_1-A_0\), and \(G_i(s)=Q_i(A_i^2+s^2 I)^{-1}Q_i\). Use the actual physical masses \(0<a<b<1\), with \(\alpha=a/\sqrt{1-a^2}\), \(\gamma=b/\sqrt{1-b^2}\). The real contrast difference (endpoint 1 minus endpoint 0) is exactly
\[
 \Delta F=\tfrac{q_1-q_0}{2}\log(\alpha/\gamma)
 -\tfrac12\int_\alpha^\gamma s[\operatorname{Tr}G_1(s)-\operatorname{Tr}G_0(s)]\,ds.
\]
Indeed \(D_m^\dagger D_m=m^2+(1-m^2)A_i^2\); write the sign-free log contrast as a quarter trace log. Common scalar mass factors cancel between endpoints. Differentiating the real log in the positive regulator and integrating proves the identity, including fields where either \(P_i\ne0\). At \(a\downarrow0\) the protected term displays the exact logarithmic divergence; the remaining integral is finite at each fixed cutoff, without a uniform-in-cutoff assertion.

There is a signed formula for the residual integrand which uses only the actual edit:
\[
 \begin{split}
 \operatorname{Tr}G_1-\operatorname{Tr}G_0={}&
 -\operatorname{Tr} G_1(A_1E+EA_0)G_0\\
 &+\|G_1^{1/2}A_1^{+}E P_0\|_{\rm HS}^2
   -\|G_0^{1/2}A_0^{+}E P_1\|_{\rm HS}^2 .
 \end{split}
\]
Here \(A_i^+\) is its inverse on \(Q_i\) and zero on \(P_i\). For the nonzero/nonzero part insert \(Q_0,Q_1\) on the two traces, and use \(A_1^2-A_0^2=A_1E+EA_0\). Inserting the omitted \(P_0,P_1\) gives \(+\operatorname{Tr}G_1 P_0-\operatorname{Tr}G_0 P_1\), respectively. Since \(Q_1P_0=A_1^+E P_0\) and \(Q_0P_1=-A_0^+E P_1\), these are precisely the two squares. The first trace is real by the same identity; one can retain its sign. Equal nullities remove the explicit logarithm, not the two leakage squares unless the kernels coincide or these weighted squares actually agree. Joint gauge conjugation preserves all three contractions.

For example decompose \(E=|E|^{1/2}J|E|^{1/2}\) (\(\|J\|\le1\)). Define genuine endpoint edit-weighted quantities
\[
 M_i=\operatorname{Tr}|E|G_i^2,\qquad
 B_i=\operatorname{Tr}|E|A_i^2G_i^2,\qquad
 L_{i\gets j}=\|G_i^{1/2}A_i^+EP_j\|_{\rm HS}^2 .
\]
The first line in the integrand has absolute bound \(\sqrt{B_1M_0}+\sqrt{M_1B_0}\) by Hilbert–Schmidt Cauchy–Schwarz. Keep the difference of the two actual \(L\)'s signed where possible. When a transport preserves a common protected subspace both \(L\)'s vanish exactly. Otherwise even a rank-one rational frame rotation with unchanged spectra can have nonzero individual \(L\)'s; dropping them changes the identity. \(|E|\) here is the exact physical endpoint edit, not an independently sampled site projector. The signed scalar pressure identity does not automatically carry a differentiated Ward insertion.

Diagnostics: exact rational two-eigenvector frame, rotation cosine \(3/5\), sine \(4/5\); 9,604 spectrum/positive regulator combinations, including 9,408 mixed zero/nonzero pairs. Compared the spectral trace to the signed bulk plus leakage sum without floating-point evaluation. Still needed in the original admissible law: bound the marked joint \(M,B\) and true leakage at physical \(s\), or prove the signed contraction is small in the original source/clock expectation. No gate has closed.
