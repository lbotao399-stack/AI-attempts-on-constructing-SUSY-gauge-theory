# Dynamic terminal bad-cell degree in the true top-source law: exact deletion and a Gram-volume obstruction

Use the actual massless adjoint overlap D with its full original thermal AP and compact plaquette law. At fixed terminal resolution r, Q=Q_b, P=Q†Q, physical t=(bc_b)^−1, lift F=D+tP and positive top-source Pf density T_b as before. \(\nu_t\) is the genuine T_b-normalized gauge law, not an independently regularized or pure-gauge measure. On its support put R=t QF^-1Q† and \(M=(1+t)\Re R-tI\) with \(0\preceq M\preceq I\). No uniform cutoff estimate of \(\mathbb E_{\nu_t}\) is claimed; this is an exact dynamic-current criterion and a sharp obstruction to a proposed pointwise local Gram transfer.

## 1. Field-dependent block deletion is exactly a conditional degree event

Choose *any* measurable field-dependent set B of complete terminal cells, e.g. flagged by actual fine curvature/low-mode profiles, and let \(\Pi_B\) project onto their full spin-color coordinate rows. At fixed U the determinant lemma and positive Pf orientation give
  
  \(T_{b,\neg B}(U)/T_b(U)=|\det(I-\Pi_B R\Pi_B|_B)|^{1/2},\)
  
where the altered expression only suppresses the lift on those selected cells and keeps the identical source-law gauge history. The ratio is left undefined off support of T_b. The ordinary chiral-pair independent lift couplings give nonnegative coefficients pointwise, so they define a conditional degree distribution under the full lift at this U, with K_B the number of chosen pairs in the cells B. The ratio is exactly \(P(K_B=0|U)\), and
  
  \(\mathbb E(K_B|U)=\tfrac12\operatorname{Tr}(\Pi_B\Re R),\qquad
  \Pr(K_B>0|U)\le \min(1,\tfrac12\operatorname{Tr}(\Pi_B\Re R)).\)
  
This follows by differentiating all activities in B simultaneously, preserving their full even Majorana pairing and the positive top measure. Conversely \(\Pr(K_B>0|U)\ge \operatorname{Tr}(\Pi_B\Re R)/r_B\) if B has r_B>0 rows, since K_B≤r_B/2. Therefore the dynamic deletion loss in exactly normalized top units is
  
  \((\int[T_b-T_{b,\neg B}]w_\beta)/(\int T_b w_\beta)
    =\mathbb E_{\nu_t}[\Pr(K_{B(U)}>0|U)]\).
  
No independent bad-cell law is substituted; a B chosen from the original spectrum is valid before integrating. A gain in this *actual* expectation would be a genuine localized-source control, not a comparison of pure Wilson action tails.

## 2. Exact zero modes force unit **normalized** detected occupancy, even with tiny Gram volume

On any true supported field set K=ker D, Q_0=Q|K, and G=Q_0†Q_0, which must be positive to lift this zero sector. Since \(F\phi=tQ^\dagger Q\phi\) for \(\phi\in K\), exactly \(R(Q\phi)=Q\phi\). By the known normal circle relation, \(\Re R\) has eigenvalue one on the full normalized detected span \(P_{QK}=Q_0 G^{-1}Q_0^\dagger\). For any dynamic B this yields
  
  \(\operatorname{Tr}(\Pi_B\Re R)\ge
    \operatorname{Tr}(\Pi_B P_{QK})=\operatorname{Tr}[G^{-1} Q_0^\dagger\Pi_B Q_0].\)
  
In particular \(\operatorname{Tr}\Re R\ge s=\dim K\), and if all detected zero modes lie in B then \(K_B\ge s/2\) conditionally (vanishing of every lower-degree saturation follows directly from exterior zero filling). If the outside detection is small, the lower trace is at least \(s-\|(I-\Pi_B)Q_0\|_{\rm HS}^2/\lambda_{\min}(G)\). This is a relative detection-spill estimate, not a bound by \(\det G^{1/2}\). Therefore an exponentially tiny zero-mode Gram *cannot* suppress the conditional occupied degree on a field already tilted by the top word. The Gram factor from the previous note reduces that field's **weight against its actual high-mode complement**; it cancels from the normalized conditional response. Absolute probability of such fields under \(\nu_t\) remains essential. For example the actual open in-range index-eight sector in PR331 has conditional trace≥8 everywhere it is detected; whether its \(\nu_t\) probability is appreciable as b grows has not been established.

Exact strictly local **algebraic GW comparator** illustrating sharpness (not a Wilson-kernel gauge history): \(D=I-\Pi_K\), with a C-compatible chiral-invariant rank-s projection on one fine site, so D is local and satisfies the GW circle law. With actual four-dimensional averaging weights b^-2, each chosen local orthogonal zero direction has coarse detection of norm b^-2 and \(G=b^{-4}I_s\). In the two-dimensional span of each zero direction and its coarse average, direct determinant of the lifted block is \(t b^{-4}\); the remaining r−s directions give \(1+t\). Hence
  \(T_b=c_b^{r/2}(t b^{-4})^{s/2}(1+t)^{(r-s)/2}\),
yet the bad cell containing that site has conditional \(K_B\ge s/2\) exactly. This invalidates any claimed **pointwise** degree bound proportional to the small Gram volume on arbitrary GW data, and the preceding K identity is on the actual overlap route too. It does not establish actual occurrence of strictly localized overlap zero modes with such weight.

## 3. Nearly-zero generalized energy and an exact source-aligned sufficient upper on invertible fields

For a low spectral subspace L (possibly with exact zeros) with injective \(V=Q|_L\), write G=V†V, \(T=VG^{-1/2}\) isometry onto its normalized detection span, and \(\widetilde D=G^{-1/2}D_LG^{-1/2}\). Here T denotes only this frame, not a transfer. Use the exact high complement \(B_H=I-R_H=(I+tQ_H D_H^{-1}Q_H^\dagger)^{-1}\) with \(\Re B_H\ge b_0 I,\ b_0=(1+t/\lambda_H)^{-2}\) if \(\sigma_{\min}(D_H)\ge\lambda_H\), since GW gives \(\Re D_H^{-1}=I\) and the denominator norm is ≤1+t/λ_H. The complete block inverse and \(D F^{-1}Q^\dagger=Q^\dagger(I-R)\) give the correctly oriented identity
  
  \((I-R)T=B_H T[\widetilde D+t T^\dagger B_H T]^{-1}\widetilde D.\)
  
One may derive directly from \((I-R)Q|_L=QF^{-1}D_L\), so no commutation of Q with D is assumed. As \(\Re\widetilde D\succeq0\), the norm of (I−R)T is ≤\(h=\|\widetilde D\|/(t b_0)\). The exact full circle identity gives \(T^\dagger\Re R T\succeq [1-(1+t) h^2]I\). For a localized detected span this also implies
  
  \(\mathrm{Tr}(\Pi_B\Re R)\ge
      (\sqrt{\mathrm{Tr}(\Pi_B P_V)}-\sqrt{s}\sqrt{1+t}\,h)_+^2.\)
  
Indeed positive \(\Re R\le I\) ensures \(\|(I-\sqrt{\Re R})T\|_{\rm HS}^2\le\mathrm{Tr}[T^\dagger(I-\Re R)T]\); compare the Hilbert–Schmidt norms after Π_B and use \(TT^\dagger\le1\). Thus even tiny detection produces near-unit occupancy whenever **generalized** low energies are below the lift, not merely small in raw lattice units.

On invertible fields, set \(X=Q(D^{-1}-I)Q^\dagger\) skew-Hermitian and \(\alpha=t/(1+t)\). The exact identity \(I-R=(I+t+tX)^{-1}\) yields \(M=\alpha^2 X^\dagger X(I+\alpha^2 X^\dagger X)^{-1}\). For any dynamic B and any fine splitting at λ,
  
  \(\operatorname{Tr}(\Pi_B M)\le\min\{r_B,\ \alpha^2[\sqrt{r_B}/\lambda+
    \sum_{\sigma_i<\lambda}\sigma_i^{-1}\|Q\phi_i\|\|\Pi_B Q\phi_i\|]^2\}.\)
  
Here the high bound follows from \(|1/d_i-1|\le1/\sigma_i\) on the GW circle, and the low bound is the Frobenius norm of the rank-one coarse profile terms. Use no inverse on actual singular histories: include their exact response or upper by r_B, rather than deleting them. Taking \(\nu_t\)-expectation and adding the known baseline \(\mathrm{Tr}(\Pi_B\Re R)=(t r_B+\mathrm{Tr}(\Pi_B M))/(1+t)\) gives a concrete physical bad-cell deletion criterion. To close C14 one must estimate its actual normalized low-profile spectral moment **and** exact-zero sector weight; using a Gram factor twice (once in the top density and once in the conditional degree) is invalid. Neither the obstruction nor this conditional criterion establishes survival, mass tuning or score gain.

Exact independent check_X3_overlap_dynamic_bad_cell_degree.mjs passed 4,828 mod-65537 identities covering the full GW response, generalized detection-frame Schur identity, zero-mode unit occupancy, invertible M spectral response, and localized Gram toy determinant (using a rational similarity-rescaled two-coordinate basis so no square root is needed). No actual hot/good cell probability was inferred.
