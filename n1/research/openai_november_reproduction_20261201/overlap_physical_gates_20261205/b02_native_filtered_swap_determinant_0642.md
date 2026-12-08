# B02 native soft swap determinant, with stable relative normalization

Setting: original conditioned exterior z of deep separated regions A,B, \(m=c_*/N>0\), \(\beta=4\log N\), actual massive adjoint Pf and both native AP cuts. Four admissible corners \(D_{ij}\) at the same z; \(G_{ij}=D_{ij}^{-1}\). This analysis applies on the common four-soft intersection from the native marked row likelihood criterion, but does not require that restriction for the pointwise comparison.

Define \(\mathscr A=D_{10}-D_{00}\), \(\mathscr B=D_{01}-D_{00}\), \(D_{\mathrm{add}}=D_{00}+\mathscr A+\mathscr B\), and \(M_{\mathrm{odd}}=I-\mathscr A G_{01}\mathscr B G_{10}\). The previous exact normalized swap-odds proof gives
\[
 \ell=\log\frac{p_{00}p_{11}}{p_{10}p_{01}}
   =\tfrac12\log\det M_{\mathrm{odd}}+O(N^C e^{-cN}).
\]
This uses the physical positive Pf branch; the difference of the true and additive corner is the gapped Wilson-sign rectangle defect. Crucially the exact odds matrix itself has a polynomially controlled inverse:
\[
 M_{\mathrm{odd}}=(I+\mathscr A G_{01})(I+\mathscr A G_{00})^{-1}
     =D_{\mathrm{add}}G_{01}D_{00}G_{10},
 \quad \|M_{\mathrm{odd}}^{-1}\|\le C/m^2 .
\]
All exact corner norms are uniformly bounded and all corner inverse norms \(\le1/m\), while \(D_{\mathrm{add}}\) differs from \(D_{11}\) by \(O(N^C e^{-cN})\), so its inverse is \(\le2/m\). This controls **relative determinant error**, avoiding any determinant-size bound that grows exponentially with subspace rank.

Let \(\mathscr A'\),\(\mathscr B'\) truncate insertions to disjoint logarithmic halos \(P_A,P_B\), by replacing \(\mathscr A\) with \(P_A\mathscr A P_A\), etc. Genuine gapped Wilson-sign endpoint difference gives exponentially localized two-leg tails by its one-perturbation resolvent identity; arbitrary inverse-power truncation tolerance is attained by increasing the log halo constant. Here A and B remain physically separated on the AP torus. Thus replacing the insertions in \(M_{\mathrm{odd}}\) changes it in operator and Schatten trace norm by a prescribed \(O(N^{-J'})\), after including worst-case mass amplification and finite dimension. The resulting full matrix differs from identity only in its rows in \(P_A\); its determinant equals that of the restriction to \(P_A\), whose inverse norm is bounded by the full inverse norm (triangular decomposition). Within this restricted matrix both G factors are strictly between physically separated supports. By the earlier two-cut rational filter theorem they can be replaced by
\[
 \widehat G_i=\Pi_i G_i F_i^k,\qquad
 \Pi_i=1_{\{|D_i|\le \alpha \log N/N\}},\quad
 F_i=\frac{(\alpha\log N/N)^2}{|D_i|^2+(\alpha\log N/N)^2},\quad
 k=\lceil K\log N\rceil ,
\]
where \(i=01,10\). For completeness, writing \(M_f=\alpha\log N/N\), the exact discarded resolvent is
\[
 G_i(1-F_i^k)=D_i^\dagger(|D_i|^2+M_f^2)^{-1}\sum_{j=0}^{k-1}F_i^j.
\]
Conjugate the Hermitian dilation of \(D_i\) with a distance weight of exponent \(cM_f\) and use its resolvents at \(\pm iM_f\). This bounds the weighted norms of \(D_i^\dagger(|D_i|^2+M_f^2)^{-1}\) and \(F_i\) by \(C/M_f\) and \(C\) respectively. Across distance at least \(\delta N\) the bound is \(Ck C^kM_f^{-1}e^{-cM_f\delta N}\). For the remaining filter above the sharp threshold, \(\|(1-\Pi_i)G_iF_i^k\|\le 2^{-k}/M_f\). Choose \(K\) first for this latter power, then \(\alpha\) to absorb the \(C^k\) and the polynomial volume and inverse losses. Both estimates use the original AP distances.

For each fixed final tolerance \(J\), choose K, α and halo constant so all successive matrix errors satisfy a stronger \(J'\), to pay polynomial trace and inverse factors. All interpolation now takes place between **odds matrices** whose perturbation from \(M_{\mathrm{odd}}\), after compression, is at most a prescribed inverse power; no interpolation of background gauge links is used. If \(\|M^{-1}\delta M\|\le1/2\), then \(|\delta\log|\det M||\le 2\|M^{-1}\delta M\|_1\) by integration along this matrix segment. This comparison remains uniform even when the actual odds determinant or individual Pf corner is small.

By Sylvester determinant identity the filtered determinant is exactly computed on one of the two actual soft subspaces \(\mathcal H_1=\operatorname{Ran}\Pi_{01}\), \(\mathcal H_2=\operatorname{Ran}\Pi_{10}\), choosing the smaller dimension for the computation. The bridges are \(B_{12}=\Pi_{01}\mathscr B'\Pi_{10}\), \(A_{21}=\Pi_{10}\mathscr A'\Pi_{01}\). Let \(U_i\) be the polar unitary of \(D_i\) on its soft subspace and \(W_i=|D_i|^{-1/2}F_i^{k/2}\), all commuting on that subspace by native overlap normality. Moving one factor \(W_1\) cyclically, the resulting soft determinant form is
\[
 \ell=\tfrac12\log|\det_{\mathcal H_1}(I-L_{\rm soft})|+O_J(N^{-J}),\qquad
 L_{\rm soft}= U_1^\dagger W_1 B_{12} W_2\,U_2^\dagger W_2 A_{21}W_1 .
\]
Use the modulus because no separate sign/realness statement about a sharply filtered noncommuting product is required. The exact original determinant is positive; the above stable relative comparison suffices. For the native saturated swap observable this yields \(\chi=\tanh(\tfrac14\log|\det(I-L_{\rm soft})|)+O_J(N^{-J})\). No common-basis or commuting-corner approximation is invoked. In particular
\[
 |\chi|\le C\min(1,\ \|W_1 B_{12} W_2\|_{\rm HS}\|W_2 A_{21}W_1\|_{\rm HS})+O_J(N^{-J})
\]
because the product controls \(\|L_{\rm soft}\|_1\), apply the log estimate when small, and use saturation otherwise. This can be inserted into the exact rowwise marked G difference under the actual P⊗Q common-intersection law. It gives a candidate inter-history matrix element criterion, not a self-history spectral density criterion.

Exact relation between the two **untruncated** perturbation legs: \(D_{01}-D_{10}=\mathscr B-\mathscr A\) so
\(\Pi_{01}(\mathscr B-\mathscr A)\Pi_{10}=D_{01,\mathrm{soft}}\Pi_{01}\Pi_{10}-\Pi_{01}\Pi_{10}D_{10,\mathrm{soft}}\); the same statement with halos has a superpolynomial error. This controls the difference by \(O(\log N/N)\) but does not make either bridge small: they can have large near-equal components. Even an overlap scale \(O(m)\) in both legs can yield O(1) feedback after the physical two inverse factors. The needed native marked bounds must control the normalized bridge product or its signed determinant phase under the actual common row likelihood; neither is shown here. No claim about full gauge odd exterior response or RP closure.