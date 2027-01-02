# Sharpened linear plaquette-defect lower bound (no square root loss)

This strengthens ACTUAL_TUNED_HEAT_CURVATURE_RESOLVENT on the identical literal all-AP source. The prior use of positive square-root commutator estimates is unnecessary because each actual K_i has an exact first-difference square, not an arbitrary positive matrix. Retain all source and scope of the previous theorem, but improve √δ to δ.

## Exact oriented difference factorization

Let F_i=I−T_i. Then K_i=F_i†F_i/2, ||F_i||≤2. All [F_i,F_j], [F_i,F_j†] and their adjoints have norm ≤δ for distinct axes by original oriented plaquette argument. For i≠j,
  4 K_iK_j
   =F_i† F_i F_j† F_j
   =F_i† F_j† F_i F_j + F_i†[F_i,F_j†]F_j
   =F_i† F_j† F_j F_i
      +F_i† F_j†[F_i,F_j]+F_i†[F_i,F_j†]F_j.
The first term is (F_j F_i)†(F_j F_i), positive. Each error norm ≤4δ, so
  K_iK_j = (F_j F_i)†(F_j F_i)/4 + O(2δ),
and taking adjoints
  K_iK_j+K_jK_i ≥−4δ I.
In particular exact H²=I+Σ_{i<j}{K_i,K_j}+E≥(1−Cδ)I with original E=[K,A]+Σγ_iγ_j[S_i,S_j], ||E||≤Cδ. Thus L=(H²)^−1/2≤(1+Cδ)I for small δ. This is linear and dimension independent, solely UV regulator.

## Exact overlap dissipative estimate with original directional difference

The previous sym(KL) comparison may also be sharpened: [F_i,H]≤Cδ because [T_i,W] is sum over the other directional hops, and Γ commutes with color/site shifts. Fixed positive contour hence [F_i,L]≤Cδ (same for F_i†). Consequently
  K_i L = (1/2)F_i† L F_i +(1/2)F_i†[F_i,L],
  sym(K_i L) ≥ (1/2)F_i†L F_i−Cδ I ≥ G^-1 K_i−Cδ I.
This is exact commutator expansion with no sqrt functional calculus or operator-monotonicity inference. Sum over actual four axes. The exact ReD formula from previous note,
  2 ReD=I−L+sym(KL)+(AL−LA)/2,
now gives ReD≥c K−Cδ. The bound [A,L]≤Cδ is unchanged from the previous exact X polynomial expansion. Use original ReD=D†D≥0.

The remainder B_T=(Γ sign H)g_T(H²) with removable holomorphic g_T has the SAME uniform ||B_T||≤Ce^-cT and [K_i,B_T]≤Cδe^-cT. Using each actual K_i² and K² as in the preceding form proof yields
  |<ψ,R_T ψ>|≤Ce^-cT [<ψ,Kψ>+δ||ψ||²].
Substitute the refined dissipative K bound:
  Re(D_T−m_T)≥(tanh T−Ce^-cT) ReD−Cδ e^-cT I.
For T large this gives the sharper gauge-invariant lower bound
  Re(D_T−m_T)≥−C δ e^-cT I.
On regular fields with δ in the compact interval away from zero, the same conclusion (enlarged constant) follows directly from ||D_T−D−m_T||≤Ce^-cT on the original uniform Wilson regulator band. Therefore there is no need to restrict the final bound to an artificially shrinking regulator gap threshold.

Thus fixed positive continuum TEST mass ρ provides inverse norm ≤2/(aρ) whenever δ e^-cT=o(a). This includes the previous smooth fixed-background result and permits a broader rough curvature regime, while imposing no global link gauge. It still does not follow from arbitrary fixed-cutoff regularity along microscopic bare side of the actual full interacting construction; no physical massless inverse gap is asserted.

The proof uses only exact first-difference factorization and original oriented plaquette commutators, plus the previous fixed UV contour. The independent finite all-AP noncommuting diagnostic checks the exact product identity and the refined linear error, not a numerical proof of the continuum theorem. No native replay or score.
