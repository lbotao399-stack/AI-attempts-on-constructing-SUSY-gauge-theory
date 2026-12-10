# Exact chiral determinant bound for the zero-energy overlap Schur complement

Let \(A=\gamma_5D\) be real-parameter Hermitian overlap in the normalization \(D=(1+\mathrm{polar}(X))/2\), so \(\{\Gamma,A\}=2A^2\) with \(\Gamma=\gamma_5\). Take a fixed \(P\) commuting with \(\Gamma\), put \(Q=1-P\), and assume \(H=QAQ|_Q\) invertible at the real field considered. No invariance of \(P\) under \(A\) is required. With \(E=(I,-H^{-1}QAP)^T\) denoting the embedding of the graph into \(P\oplus Q\), exact elimination gives \(AE=(S,0)^T\) for the zero-energy Schur complement \(S=PAP-PAQH^{-1}QAP\). Thus \(E^*\{\Gamma,A\}E=\{\Gamma|_P,S\}\) and \(E^*A^2E=S^2\). In particular
\[
\{\Gamma|_P,S\}=2S^2 .
\]
This identity generally does not hold for a spectral pencil at nonzero energy. It does hold at every real perturbation for which the same fixed compression \(H\) is invertible.

For balanced chirality, write \(S=\left(\begin{smallmatrix}C&T\\T^*&-D_-\end{smallmatrix}\right)\). The identity implies \(C,D_-\succeq0\), because \(C=(S^2)_{++}\) and \(D_-=(S^2)_{--}\). For \(\epsilon>0\) regularize both diagonal blocks by the appropriate signed \(\epsilon I\); the absolute determinant is then
\[
\det(C+\epsilon I)\det(D_-+\epsilon I+T^*(C+\epsilon I)^{-1}T)\ge |\det T|^2 .
\]
Taking \(\epsilon\downarrow0\) proves the bound including singular blocks. It requires balanced chirality; it does not remove index-protected zeros in an unbalanced block.

Here is a precise sufficient condition for a first-order marked witness without needing a small baseline. Assume the positive mark \(M\) commutes with chirality and is invertible on \(P\); write \(\widetilde T=M_+^{-1/2}T M_-^{-1/2}\) and suppose a realizable real perturbation satisfies
\[
\widetilde T(\rho)=\widetilde T_0+\rho J+R(\rho),\quad
s_{\min}(J)\ge j,\quad
\widetilde T_0^*J+J^*\widetilde T_0\succeq-\tfrac12\rho j^2 I,\quad
\|R(\rho)\|\le \tfrac14\rho j .
\]
These are conditions on the *chiral off-diagonal* block and on an actual control. Squaring the linear part gives \(s_{\min}(\widetilde T_0+\rho J)\ge \rho j/\sqrt2\), regardless of the size of the baseline. The residual bound and the exact determinant inequality give \(|\det S|\ge\det M\,(c\rho j)^{\dim P}\). The hard determinant and native measure must still be compared separately. In particular this does not construct the required near-phase-quadrature physical link derivative or prove a native witness. The neutral zero-slope obstruction is unaffected.
