# Exact point-split cubic Ward mark as covariant differences

Use the original conventions and the complete local defect in [eqs. (2), (18), and (19)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/stage30_20261124/wilson/ward/current_and_ward.md), blob 05529a8a27a14f7d99d927dc5f1daac5a51e85f5. Define \(h_+=(T_\mu\lambda)_x,\ h_-=(T_\mu^\dagger\lambda)_x\), with the original AP seam, \(P_\pm=(1\pm\gamma_\mu)/2,\ J_a=\operatorname{ad}(T_a)\), acting on color, and \(W_\mu=1-(T_\mu+T_\mu^\dagger)/2\). The \(T_a\) in \(J_a\) is the color Lie-algebra basis, not the hopping operator. For a forward link derivative the two ends of the Wilson hop contribute \(-\lambda_x^\mathsf{T}CP_-J_a h_++h_+^\mathsf{T}CP_+J_a\lambda_x\). Since \((CP_+J_a)^\mathsf{T}=CP_-J_a\) and both gluinos are odd, this is \(-2\lambda_x^\mathsf{T}CP_-J_a h_+\). The pulled-back incoming link similarly contributes \(+2\lambda_x^\mathsf{T}CP_+J_a h_-\). This derivation keeps the incoming adjoint rotation in the original generator and all seam signs.

Use
\[
 P_-h_+ -P_+h_-=(\nabla_\mu^c\lambda)_x+
             \gamma_\mu(W_\mu\lambda)_x-\gamma_\mu\lambda_x,\qquad
 \nabla_\mu^c=(T_\mu-T_\mu^\dagger)/2 .
\]
In the sum over \(\mu\), the last term is exactly zero after the coincident four-dimensional Fierz contraction. To check it explicitly, write \(G_\mu=C\gamma_\mu\), which is symmetric. After multiplication of the external spin index by \(C\), the symmetric three-input spin tensor to be tested is
\[
 \sum_\mu\bigl[(G_\mu)_{ar}(G_\mu)_{st}
 +(G_\mu)_{as}(G_\mu)_{rt}
 +(G_\mu)_{at}(G_\mu)_{rs}\bigr]=0 .
\]
The symmetrization is required because the three Grassmann inputs and the color tensor \((J_a)_{bc}=\epsilon^{acb}\) are both alternating. In the explicit basis \(\gamma_0=\sigma_1\otimes I_2,\ \gamma_j=\sigma_2\otimes\sigma_j,\ C=\gamma_0\gamma_2\), direct integer-complex multiplication checks all 256 entries and \(C^\mathsf{T}=-C\). The equality is basis covariant. It does not set any point-split color tensor to zero.

Thus the original cubic part of \(B(x)\), with its original order, is exactly
\[
 -\frac{g^2}2\sum_{\mu,a}\gamma_\mu\lambda_x^a\,
 \lambda_x^\mathsf{T} C J_a
   [(\nabla_\mu^c\lambda)_x+\gamma_\mu(W_\mu\lambda)_x].
\]
If \(D_\mu=W_\mu+\gamma_\mu\nabla_\mu^c\), the bracket is \(\gamma_\mu(D_\mu\lambda)_x\). For \(\mu=0\) use \(D_0=D_W-m-\sum_{i=1}^3D_i\). Inside the original Berezin integral the \(D_W\lambda\) slot can be integrated by parts at \(x\). The two possible internal contact terms are zero because \(C^{-1}\) in the field derivative is color diagonal and identifies two of the three antisymmetric colors. If all other Grassmann sources have no support at \(x\), the external contact terms also vanish; otherwise the Berezin derivative of those exact rows must be retained. For separated sources only, this replaces the temporal cubic difference by the same coefficient applied to \(\gamma_0[-m\lambda-\sum_i D_i\lambda]_x\). At \(m=-1/2\) the resulting temporal piece includes a mass contact \(\lambda/2\); the single-\(\mu\) coincident channel is not the vanishing summed Fierz tensor.

A separate bound for a complete transported row isolates the analogous *linear* spatial mark without dropping its gluino momentum. Let the covariant shifts be spin-independent and unitary, \(U_i=P_{i,-}T_i+P_{i,+}T_i^\dagger\), \(L_s=\sum_{i=1}^3(1-U_i)\), \(W_s=\sum_i(1-(T_i+T_i^\dagger)/2)\). Since \(U_i\) is unitary and \(2-U_i-U_i^\dagger=2W_i\), Cauchy gives both \(L_s^\dagger L_s\preceq6W_s\) and \(L_s L_s^\dagger\preceq6W_s\). Thus for any complete coefficient row \(F\),
\[
 \|FL_s\|_{\rm HS}^2\le3\sum_i\|(T_i-1)F^\dagger\|_{\rm HS}^2 .
\]
The norm on the right is a covariant spatial gradient of the transported row; a gauge-integrated lower or upper comparison to the complete propagated current does not follow from this algebra. The residual keeps original coefficient tests and all other marks. The negative Ward sign and score remain open.
