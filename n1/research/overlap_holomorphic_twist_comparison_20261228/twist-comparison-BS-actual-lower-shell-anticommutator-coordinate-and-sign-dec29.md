# Actual lower separated shell anticommutator, intrinsic coordinate correction and relative sign (Dec29)

Source-only follow-on to the moving operation-defined lower shell source, not a physical raw-Q2 calculation. Same selected A, First/Product/Ring and #1103 hypotheses, actual finite free-pair quotient and three separate assigned shell matrices; exact pins: First 7e2782608c928f42c08c2967ecef9a8501b63f94, Product c149eb433c5be3426445a436f9a94a9a0183cce2, #1103 Scale a8e936ba958e9a57c6089f5ed8b5c42708b9c89d. These blobs are present on the actual branch ce6baa76264a0fbe21254e6db9efebf64afd5f55. The underlying analytic inputs remain hypotheses, not established by formal arithmetic.

## Relative sign independently from the original physical shell relation

Product §1 uses the original shell on B,S with linear profile g=z1. Its two separate matrices have limits H(B,S)=u J2 and H'(C,S)=v p2 S (u,v nonzero). First (6) gives alpha_l H(B,S) expressed on p_i S plus gamma_l H'(C,S)=O(M^{-1+5epsilon}); the division by gamma_l is justified by First (4), |gamma_l|>=c M^{-4epsilon}. Product itself concludes alpha_l/gamma_l→-v/u. Scale (D1) proves gamma_l/alpha_l→2 using independent product rank, so v/u=-1/2. This establishes r=-1/2 in the shell convention used for the actual moving lower source, with NO Wick-sign assumption. The receiving phase and derivative units must remain those in Product and Scale. It supersedes the earlier initial +1/2 and the author-only signed Wick calibration; conditional on the original hypotheses, not independently proving them.

## Exact anticommutator with physical assigned sources

Let sigma_l=-zeta_l, D_l=T_l/sigma_l, kappa_B=u. Write A_i,l=H_i,l(B_l,-)/u, C_i,l=H_i,l(C_l,-)/u with each first, second and output top prescribed by First. Thus the free limits are A_i c=z_i b, and C_1=r p2, C_2=-r p1. For a bounded finite input V_l in this roster, the three-matrix version of First (5),(6) yields
  D_l A_i,l V_l+A_i,l D_l V_l
      =-(gamma_l/sigma_l) C_i,l V_l+O(M^{-1+5epsilon}/|sigma_l|).
The A_i in the two terms is the corresponding separately assigned matrix, not an assertion of equality of full raw finite operators between incompatible tops. The remainder is uniform on bounded inputs with the fixed finite roster, and follows from the existing estimate (not a local contact anticommutator). The exact charge acts before dividing. This is actual separated physical anticommutator at order gamma_l, not a Feynman fitting equation.

Apply the anticommutator to the actual normalized translation sources U_l,V_l derived from S,Z in the earlier note. Let P_l be the genuine compact opposite-spin projection on the output and set
  Bcal_l=P_l(-A_1 U_l/3+A_2 V_l/2),
  Xi_l=-P_l(-A_1 D_l U_l/3+A_2 D_l V_l/2),
  R_l=P_l(-C_1 U_l/3+C_2 V_l/2).
We have T_l D_l U_l=T_l D_l V_l=0 exactly, and from the anticommutator
  Xi_l=D_l Bcal_l+(gamma_l/sigma_l) R_l
          +O(M^{-1+5epsilon}/|sigma_l|).
This is a genuine known first-positive coordinate correction relative to the actual moving exact column D_l Bcal_l, not the fixed literal M+N source. The free rank calculation verified in the prior exterior checker gives P[-p2 U/3-p1 V/2]=-W/4, hence R_l→-r W/4=W/8. R_l is a specified physical source operation, not a chosen fitted representative. If the signed elementary calibration gives gamma_l~g_l² and sigma_l~g_l, then the above error is o(g_l), and Xi_l-D_l Bcal_l=(gamma_l/sigma_l)(W/8+o(1)) in the actual finite normalized spaces. More generally the original lower gamma bound makes that error o(|gamma_l/sigma_l|) with no coupling-rate hypothesis. This last statement is a stronger same-source coordinate relation than comparing numerical output coefficients.

Apply T_l again: exact T_l D_l=0, and T_l/sigma_l→delta on the same complete normalized finite spaces. On the compact output plus error, T_l is O(|sigma_l|), so the residual after applying T_l is O(M^{-1+5epsilon})=o(g_l²) in the conditional calibrated scaling. Thus
  (T_l Xi_l)/gamma_l → delta W/8.
In LLC units gamma_l/g_l²=-1/(16 pi²), this is -delta W/4 in g²/(32pi²) units, as earlier, now with the sign from the actual original Ward. The relative output rank is one: delta W nonzero, with selected monitor pair (2,-4), and the normalized signed image lies on this line. Its coefficient is not the literal formal M+N coefficient -delta W/6: the operation-defined moving Xi_l and fixed formal M+N do not yet have the same source map. Their difference cannot be determined by fitting output numbers.

There is no spectral d2 consequence here. On the exact physical block the moving source corrected by subtracting (gamma_l/sigma_l)R_l differs from an exact physical column only by the explicitly controlled shell residual. Its free limit is a delta boundary. The cohomological comparison and the actual chain-map into the literal relative finite block remain separate. No scalar qP, full semi-chiral ring or score claimed. In particular this argument only requires the original relative finite shell Ward, not physical mass-gap or xi!=0.

Independent run in current lane on the exact exterior operation-defined checker 5590B SHA256 36a1279262b031c7cd299b0a8f8541bc3061f585276b651a0684568319d6259b, EXIT0: all exact U,V translation and doublet projection identities, M+N=delta B, rank5/rank4 uniqueness and deltaW=(2,-4) reproduced. Original Product relation and #1103 Scale (D1) checked directly in pinned blobs. New note needs peer review; scope-level conclusions only.
