# Exact paired-parity endpoint interference

In the native factorization setting of [the electric commutator reduction](ODD_AP_NATIVE_ELECTRIC_TRANSFER_COMMUTATOR.md), let \(O\) be a self-adjoint odd onsite source that commutes with the electric kernel. Set \(X=B^\dagger K[B,O]\); then \([T,O]=X-X^\dagger\). This holds also by \(X=TO-B^\dagger KOB\), with the second term self-adjoint. At the original unequal AP arc powers \(a,b\), pair the mixed-parity eigenbasis entries with weights
\[
W_{ij}=\lambda_i^{2a}\lambda_j^{2b}+\lambda_j^{2a}\lambda_i^{2b}
\]
for even \(i\), odd \(j\). In the exact marked commutator norm, set \(U=\sum W_{ij}|X_{ij}|^2\), \(V=\sum W_{ij}|X_{ji}|^2\), \(C=\sum W_{ij}X_{ij}X_{ji}\). The squared norm is
\[
U+V-2\operatorname{Re}C=(\sqrt U-\sqrt V)^2+
2\sqrt{UV}\left(1-\frac{\operatorname{Re}C}{\sqrt{UV}}\right)
\]
with the second expression interpreted by continuity if \(UV=0\). To pay an \(O(R^{-2})\) relative numerator with both endpoint squared norms of the original marked scale, one needs both endpoint norm matching and overlap-angle control at the same unequal arcs.

Parity alone does not imply alignment: on a single even/odd pair, \(K=I\), \(B=\operatorname{diag}(b_+,b_-)>0\), \(O=\sigma_x\) give \(X_{+-}=b_+(b_+-b_-)\) and \(X_{-+}=-b_-(b_+-b_-)\). The overlap cosine is exactly \(-1\) for \(b_+\ne b_-\), for any positive arc powers. This is an algebraic obstruction to an inference from grading and positivity, not an example of the full Wilson transfer.
