# Positive physical micro-mass moment controls the exact terminal-rank bridge

Use the original compact adjoint overlap D, actual AP seam and original top lift \(F=D+tP\), \(P=Q_b^\dagger Q_b\), \(t=(bc_b)^{-1}\), at fixed terminal rank \(r\). The normalized top law is the true \(p(F)w_\beta/Z_{t,0}\), \(p=\operatorname{Pf}(C\cdot)\), with the common physical top-contact factor cancelling. This gives a cofinal expected bound for the **rank-r term of an exact terminal/orthogonal Schur decomposition**, including physically paired roots. It does not bound the remaining orthogonal low bridge or establish the needed augmented ratio at the actual gauge law.

## 1. Exact positive rank-r excess in the lifted inverse, including detected exact zeros

On top support F is invertible, even if D has exact zero modes. Put \(Z=P F^{-1}\) and use the exact GW identity \(\Re D=D^\dagger D\):
  
  \(\Re F^{-1}=(I-tZ)^\dagger(I-tZ)+t Z^\dagger Z
    = I-\frac{t}{1+t}P+\mathcal C_t,\quad
     \mathcal C_t=t(1+t)(Z-P/(1+t))^\dagger(Z-P/(1+t))\succeq0.\)
  
This is **physical contact-subtracted excess**, rank≤r, not a fictitious scalar mass operator. In particular \(\|Q_b F^{-1}\|_{\rm HS}^2\le C[r+t^{-1}\operatorname{Tr}\mathcal C_t]\) and \(\Re(Q_b F^{-1}Q_b^\dagger)\succeq(1+t)^{-1} I\). The latter gives a uniform inverse bound even on detected topological sectors. The compression \(D_\perp=P^\perp D P^\perp\) is invertible on the orthogonal subspace on top support: a null vector there would have \(\|Du\|^2=0\) and Qu=0, impossible for invertible F. The exact Schur split is
  
  \(F^{-1}=\iota_\perp D_\perp^{-1}\iota_\perp^\dagger+K_t,\quad
    K_t=F^{-1}Q_b^\dagger (Q_b F^{-1}Q_b^\dagger)^{-1}Q_b F^{-1}.\)
  
This is an actual terminal-rank term, not an expansion through \(D^{-1}\) at a vacuum zero. Its two-ended contour bridge at endpoint data x,y is bounded by (1+t) times the product of the respective \(\ell^2\) norms of \(Q_bF^{-\dagger}R_W(\zeta)^\dagger E_x^\dagger\) and \(Q_bF^{-1}\gamma R_W(\eta)E_y^\dagger\). Here \(R_W\) is the genuine positive-donor reference contour resolvent used in the patch comparison. From \(F^\dagger=\gamma F\gamma\) and \(Q_b\gamma=\gamma_c Q_b\), the two reference Hilbert–Schmidt norms match. Finite-overlap endpoints and the uniform contour Laurent sum bound the site sum of squared endpoint sup norms by \(C\|Q_b F^{-1}\|_{\rm HS}^2\). Consequently for any physically paired/cofinal root law with each marginal \(\le C/W_N\) at every eligible placement (independence unnecessary), Cauchy–Schwarz gives
  
  \(\mathbb E_{\mathrm{roots}}[\text{two-ended bridge of }K_t]
      \le C\,W_N^{-1}[r+t^{-1}\operatorname{Tr}\mathcal C_t].\)
  
The same handles self bridges summed over spread roots. Pure \(D_\perp^{-1}\), including its actual low spectrum, is not controlled by this rank theorem.

## 2. A genuine mass susceptibility bounds that positive contact moment

Use the **physical** positive mass deformation \(D_m=m+(1-m)D\), holding the same \(tP,Q_b\), complete Gaussian top-contact factor and original compact gauge weight fixed. Let \(Z_{t,m}=\int p(D_m+tP)\,w_\beta\). On F-invertible top support the exact derivative is
  
  \(2 p'_m(0)/p(F)=\Re\operatorname{Tr} F^{-1}(I-D)
     =\operatorname{Tr}\mathcal C_t+\operatorname{Tr}M_t/(1+t)\),
  
where \(R=tQ_b F^{-1}Q_b^\dagger\) and \(M_t=(1+t)\Re R-tI\succeq0\) is the actual terminal degree matrix. The two background trace pieces \(t r/(1+t)\) cancel **exactly** before integration, since \(F^{-1}D=I-t F^{-1}P\). At p(F)=0 use raw polynomial derivatives (shown nonnegative below), not division. Consequently, as an inequality under the actual top law,
  
  \(\mathbb E_{\nu_t}\operatorname{Tr}\mathcal C_t\le 2 Z'_{t,0}/Z_{t,0}.\)
  
The contribution to \(Z'_{t,0}\) of sectors with p(F)=0 could be nonzero and reinforces the inequality; do not assert unconditional equality of the normalized derivative with the supported moment.

## 3. Nonnegative coefficients in the *physical* m variable, including index sectors

This is stronger than just coefficient positivity for \(D+\rho I+tP\), which carries the extensive scalar rescaling. For invertible massless D, set \(K=D^{-1}-I\), skew-Hermitian, C-compatible and anti-commuting with genuine chirality. Define \(B=I+tP\), \(A=(mI+tP)B^{-1}\). Then
  
  \(D^{-1}(D_m+tP)=B+K(mI+tP)=(I+K A)B.\)
  
Thus for m≥0 the positive Pf ratio is \(\det(B)^{1/2}\ p(I+A^{1/2}K A^{1/2})/p(I)\), by Sylvester and the genuine accretive positive branch. The latter matrix has real part I and is C-compatible since A commutes with the charge pairing. In a chirality- and C-compatible paired basis diagonalizing P, A has equal activity \(a_j=(m+t p_j)/(1+t p_j)\) in each rank-two pair, \(p_j=0,1\). Expand its Pf in the C identity paired entries and the K terms. Selecting K vertices forces **whole C pairs**, since the other vertices must pair by the identity C block; their square roots therefore produce a polynomial multiaffine in the a_j. Every coefficient for a subset of activities is nonnegative: set others to zero, raise all selected to a common real s→∞, and read the highest possible degree from the positive oriented accretive Pf. Substitution of the positive affine a_j(m) gives nonnegative coefficients in physical m, with no volume scalar derivative.

For singular D, use an algebraic charge-compatible auxiliary zero block of **opposite chirality** to balance the original positive/negative kernel dimension. These dimensions are even by the actual Kramers antiunitary \(J=C^{-1}\mathcal K\) preserving chirality and the GW kernel; its square is −1. Choose \(\operatorname{Pf}(C_{\rm aux})=1\) in its auxiliary pair orientation. On the balanced kernel choose quaternionic unitary W between chiral halves and set \(K_\epsilon=(i/\epsilon)\begin{pmatrix}0&W\\W^\dagger&0\end{pmatrix}\). This is skew-Hermitian, chirality odd and C-compatible because it anti-commutes with the antiunitary J (i flips under J and W intertwines). Replace zero on that block by \((I+K_\epsilon)^{-1}\), leaving original nonzero sector unchanged and extend P by zero. This produces an invertible exact GW matrix, converging to the original D plus auxiliary zero block. The just-proved polynomial positivity applies coefficientwise in this finite dimension. In the limit the polynomial is exactly \(m^{\dim(\mathrm{aux})/2}p(D_m+tP)\); remove this known monomial to obtain nonnegativity at all original index sectors. The auxiliary block was a proof of a fixed finite-matrix positivity statement; it is not part of the AP measure, top source, or final normalization.

Therefore the actual normalized mass difference obeys
  \(Z'_{t,0}/Z_{t,0}\le [Z_{t,m}/Z_{t,0}-1]/m\)
for m>0, and even the signed central difference \( (Z_{t,m}-Z_{t,-m})/(2m Z_{t,0})\) is a nonnegative upper if computable; the latter is not required as an extra normalized measure.

## 4. Explicit cofinal expectation condition and scope

Combining the previous sections gives
  
  \(\mathbb E_{\nu_t,\mathrm{roots}}[\text{rank-}r\text{ bridge and self response}]
   \le C\big[r/W_N + (Z_{t,m}/Z_{t,0}-1)/(m t W_N)\big].\)
  
In the volume-spread case \(W_N=V=N^4,\ t\asymp N^{-1}\), take the **micromass** \(m\asymp N^{-2}\), keeping the known even hard pressure \(m^2V\) on order one. A bounded actual augmented top ratio then suffices for O(N^-1) cofinal expectation; even o(N) ratio excess suffices to vanish. Do not presume bounded ratio at m≈N^-1: the unretained physical scalar mass can generate genuine extensive even hard pressure there. At fixed-time spatial root weighting W=N³ the condition scales differently as shown. This is an explicit natural **positive physical top ratio** to prove or measure, not a prescription to substitute a known massive comparator or to drop skipped exact zero sectors. It controls the finite rank term only, not the unlifted orthogonal part, the full T_b/Z_0, a signed odd lower, or the score.

Exact independent check_X3_overlap_rank_bridge_positive_physical_mass.mjs passed 2,728 integer/mod-65537 checks of the nonnegative physical-m Pf coefficients, complete GW inverse-square contact identity and exact supported derivative cancellation, including unbalanced chiral kernel with P mixed across zero/nonzero same-chirality pairs. The auxiliary balancing and arbitrary physical normalized expectation are proved analytically; no interacting microscopic augmented ratio was estimated.
