# Coordinate elimination as an exact preconditioner for the averaged Majorana block

The coordinate pivot and its gap are parallel Codex, PR #268 at 3c743be2, majorana_elimination/coordinate_decimation.md; the actual averaged block is #157 at dcca26f87e9dd50114da3be53f0aa06591ec14cc, Eq.(6),(11)–(14). The derivation below compares the two factorizations on **one and the same fine gauge history** before the signed gauge integral. It does not assign either factorization a new signed normalization bound.

## Exact comparison, all original sources present

Put \(D=D_W\), \(B=L^{-1/2}Q_L\), and include the actual normalized contact \((\chi-Bu)^TC_c c^{-1}(\chi-Bu)/2\). Let \(r=u_R\) on the coordinate-retained roots and \(e=u_E\) off them. Work when the original coordinate pivot \(D_{EE}\) is uniformly accretive; this assumption does not require invertibility of the entire \(D\). Denote \(G_E=D_{EE}^{-1}\) and \(\mathcal D_{\rm pt}=D_{RR}-D_{RE}G_E D_{ER}\). Coordinate Gaussian completion writes \(e=e'-G_E D_{ER}r\) at zero source, with positive oriented body \(W_{\rm pt}=\operatorname{Pf}(C_E D_{EE})/\operatorname{Pf}(C_E)\), equivalently with the orientation stated by #268. Then
\[
 \bar B=B_R-B_E G_E D_{ER},\qquad
 \bar B^\sharp=B_R^*-D_{RE}G_E B_E^*,\qquad
 \bar c=c+B_EG_E B_E^* .
\]
The sharp is the charge-compatible leg, not in general the Hermitian adjoint. Before integrating any gauge field, the exact body on \(r,\chi\) has kinetic \(\mathcal D_{\rm pt}\) and normalized \(\bar c\) contact on \(\chi-\bar B r\) with the corresponding sharp leg. This follows either by completing the Gaussian in \(e'\) and the original independent contact noise, or by comparing their Gaussian source polynomials. The identity does not assert that the field-dependent \(\bar c,\bar B\) are the original #157 parameters on the coordinate lattice.

For clarity include arbitrary original left-ordered linear fermion sources \(\eta^T(F_Rr+F_Ee)\). Before imposing the contact, the centered fluctuation \(e'\) has covariance \(G_E C_E^{-1}\), shifted source \(F_R-F_EG_E D_{ER}\) on \(r\), and direct coefficient \(-\tfrac12\eta^TF_EG_E C_E^{-1}F_E^T\eta\). The fluctuation of \(B_Ee'\) in the new contact shares this same draw; its cross-covariance with the original source is \(B_EG_E C_E^{-1}F_E^T\) in the displayed field order. A convenient sign-safe definition for all new source factors is to retain the full joint covariance of \((e',\epsilon)\) under the map
\[
 (e',\epsilon)\longmapsto
    (F_Ee',\,B_Ee'+\epsilon),\qquad
 \operatorname{Cov}(e',\epsilon)=\operatorname{diag}(G_E C_E^{-1},\,c C_c^{-1}).
\]
The \(\epsilon\) is the original normalized contact noise. Then apply the original left-ordered Grassmann source rule to this entire covariance, not independently to the two output rows. This gives the same source completion as retaining both mixed and direct contacts in #157 Eq.(13), with its negative direct source sign. All higher incoming source polynomials are obtained by derivatives of the unnormalized joint Gaussian generating polynomial and are retained; no pointwise division by the original physical Pfaffian or by \(\mathcal D_{\rm pt}\) occurs.

Independently, set \(M=D+B^*c^{-1}B\). The exact coordinate compression and Schur quotient of this **actual** averaged fluctuation operator are
\[
 M_{EE}=D_{EE}+B_E^*c^{-1}B_E,\qquad
 \bar M=M_{RR}-M_{RE}M_{EE}^{-1}M_{ER}
      =\mathcal D_{\rm pt}+\bar B^\sharp\bar c^{-1}\bar B .
\]
For example, the second equality follows from Woodbury and cancellation of the mixed blocks, or the same joint Gaussian completion above. The real part of \(\bar c\) is at least \(c\) on the actual compact histories since accretivity of \(D_{EE}\) implies accretivity of \(G_E\). On any interval where \(\Re M\ge\delta I\), both pivots \(M_{EE}\) and \(\bar M\) have the same lower bound (insert the minimizing non-Hermitian Schur vector in the quadratic pairing). The Pfaffian factors obey
\[
 W_{\rm avg}
 =W_{\rm pt}\,\det(\bar c)^{1/2}
        \frac{\operatorname{Pf}(C_R\bar M)}{\operatorname{Pf}(C_R)} .
\]
The signs are the continuous ones on accretive charge-compatible matrices: the eliminated positive factors and \(\det M_{EE}/\det D_{EE}=\det\bar c/\det c\), then the two Gaussian Schur orientations. Take full retained \(\chi\) integration (or equivalently finish \(r\) after integrating \(\chi\) first). The final gauge integrand, including any original source derivative and the **full terminal signed factor**, is exactly unchanged. Tensor this separately for the two independent histories when evaluating Ward minors. Derivative invariance for the full physical original measure follows before dividing by the physical signed vacuum; it is not a quotient estimate for either scalar body individually. Both \(\bar c\) and the source cross-covariance are gauge dependent and must be carried in any truncation.

## Stronger first ratio-three averaged pivot cap from previous path variance

The previous exact per-cell variance estimate in #5884e998493c44981587568f31c21cfe000da252, averaged_gap/anchor_complement.md, is
\(\|u\|^2-\|Q_1u\|^2\le(49/2)\,W_{\rm within}(u)\), at arbitrary compact links, with Wilson kinetic \(W=\Re(D-m)\). Its proof counts the four shortest-path depths of the actual ratio-three #157 contact. Here \(L^{-1}c^{-1}=1\); then
\[
 \Re M=m+W+Q_1^*Q_1 \succeq (m+2/49)\,I.
\]
Indeed \(W+(2/49)\|Q_1u\|^2\ge (2/49)\|u\|^2\), and replacing \(2/49\) by 1 in the positive contact only improves it. This uses existing cell variance, not a claim that the coordinate pivot's sharper lower bound automatically transfers. It gives a common domain with both pivots gapped, e.g. \(m\ge-1/25\), considerably larger than the original one-step #157 cap. Each pivot inverse and \(\bar c^{-1}\) is exponentially local at this fixed ratio by the gapped grouped Neumann estimate, including small complex link and mass neighborhoods with margins held fixed. The resulting source-complete bridge is volume local but does not bound its multi-sector contribution relative to the actual signed Ward \(W\).

## A strict flat obstruction to resetting either retained kernel into the other

Take \(U=1,m=0,L=3\) with the physical AP temporal line and zero spatial momentum. Use coarse \(q=(q_0,0,0,0)\), \(q_0=\pi/n\); the fine and retained Gaussian operators are invertible. Restricting \(D_W^{-1}\) to the coordinate roots yields the equal-weight four-axis alias formula
\[
 \mathcal D_{\rm pt}^{-1}(q)
   = L^{-4}\sum_{\alpha\in(\mathbb Z/L)^4}
         D_W((q+2\pi\alpha)/L)^{-1}.
\]
In the principal term the axial fine inverse has linear pole \(-iL\gamma_0/q_0\) and scalar \(1/2\). The remaining terms at \(q=0\) have cancelling spin-vector parts by reflection and real scalar \(W(p)/D(p)\), \(D=W^2+\sum\sin^2 p_i\). Thus the wave-normalized coordinate endpoint has expansion
\[
 L^{-3}\mathcal D_{\rm pt}(q)=i\gamma_0 q_0+
      \frac1L\left[\frac12+\sum_{\alpha\ne0}
                 \frac{W(2\pi\alpha/L)}{D(2\pi\alpha/L)}\right]q_0^2+O(q_0^3).
\]
At \(L=3\), write \(j\) for the number of nonzero alias indices. Then \(W=3j/2\), \(W/D=2/(3j+1)\), with exact multiplicity \(\binom4j2^j\). The quadratic scalar coefficient is consequently
\[
 \tfrac13\left(\tfrac12+4+\tfrac{48}{7}+\tfrac{32}{5}+\tfrac{32}{13}\right)
       =\frac{6133}{910}>\frac{1}{2}.
\]
In the actual averaged #157 endpoint this same thermal-axis coefficient is exactly \(1/2\) and the normalized linear slope is exactly 1. The additive mass and overall wave are already fixed by the constant and linear terms, so they cannot absorb this quadratic difference. The massless axial test is on the physical AP subsequence, not the insertion of an AP zero mode. It does not assert that a correctly transported irrelevant operator of this order changes signed continuum physics. Its role is to rule out *literal* equality under a mass/wave reset, despite exact equality of the final source-complete fine gauge integrals after the two differing kernels complete their reductions.
