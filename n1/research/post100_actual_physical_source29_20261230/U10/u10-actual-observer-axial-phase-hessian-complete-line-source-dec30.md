# Actual fitted-observer auxiliary phase Hessian from complete lines

Source only. Use exact #1611 Source §1(1),(3), §3(5), physical source scaling and original real spinblind observed B on its own actual fixed history. Use the same original positive real m gauge law omega_m. The phase-characteristic identity 7242fea5 applies to F_B=B^T B (real spinblind symmetric), as an auxiliary fixed-history phase direction, NOT an independently fitted local physical mass profile.

For each actual coarse coordinate pair i in a chosen paired chiral orthonormal coarse basis, let f_i,f_i'=bar f_i J_spin be the corresponding rows of B, chirality sigma_i. Let Z_i^B=sigma_i X(f_i)X(f_i') with the original ordered occupied convention. Define the normalized pointwise complete readings
   P_i(U)= coefficient(W_m,Z_i^B)/p_m,
   P_ij(U)= coefficient(W_m,Z_i^B Z_j^B)/p_m   (i<j).
Here the notation means the unscaled original complete reading after appending the indicated signed pair(s) to the massive ket, before physical (1-m) factors. Source §3 proves both nonnegative for arbitrary paired rows, including repeated or dependent rows. Put C_1=sum_i P_i, C_2=sum_{i<j} P_ij. This does not assume pair-product independence. Same-label square vanishes by exterior antisymmetry; distinct repeated rows may vanish too.

On the literal phase A(theta)=m exp(i theta F_B Gamma), insert the difference from real m into the actual occupied ket by the commuting quadratic exponential S(theta)=-X^T C(A(theta)-mI)X/2. The first derivative at zero is
   S'=i m sum_i sigma_i Z_i^B,
since B intertwines the real paired structure and Gamma. The second derivative is S''=-m Z_{F_B²}, where for a real spinblind symmetric positive F, Z_F=-X^T C F X/2. The literal product derivative is S''+(S')²; the latter is -2m² sum_{i<j} sigma_i sigma_j Z_i^B Z_j^B. No extra external sources, no physical scale conversion in the empty reading.

The unscaled positive complete reading of Z_F divided by p_m is (m/2)tr(F T*T), by Source(3) and the Pf determinant derivative for a scalar positive direction. F_B² <= ||B||op² F_B as positive matrices, so its reading <= ||B||op² C_1. In particular |b_B|/2=|sum_i sigma_i P_i|<=C_1, with b_B=tr(Gamma_s B T B^T). Differentiating the SAME integrated original vacuum partition at the auxiliary direction gives

H(F_B)=-partial_theta² log Z(A(theta))|0
 = m E Z_{F_B²} + 2m² E sum_{i<j} sigma_i sigma_j P_ij - m² (E sum_i sigma_i P_i)^2.

Indeed Z'/Z=i m E sum_i sigma_i P_i, and minus log second derivative includes +(Z'/Z)^2, a NONPOSITIVE real term. The exact H>=0 follows from 7242fea5, so

 0 <= H(F_B) <= m E(||B||op² C_1) + 2m² E C_2.

The upper bound does not require reflection, and no estimate on a separate phase pressure function for F_B. In particular m² Var_m b_B/4 <= H(F_B). If ||B||op²<=M_B on the true admitted histories, this gives <=m M_B E C1+2m² E C2. The original generated overlap row bound yields a fixed polynomial factor times H^-1 for the physical H=a_s/a scale only when that bound is for this actual raw B, not the canonically disjoint Q. Use actual complete observed coefficient bounds before gauge pushforward by positivity and the one common normalized vacuum (for fixed finite roster, original #1628 retained theorem on its actual generated or measured list). If observed source rows are physically scaled by r including sqrt(1-m), the same unscaled E C1 and E C2 are obtained by r^-2 and r^-4, respectively. No arbitrary row norm replacement or TV inference on unsigned fine inverse.

Cross-polarization with a genuine local phase F yields
 |Cov(b_B,b_F)| <= (4/m²) sqrt([m E(||B||² C1)+2m² E C2] H(F)).
This is a concrete same-source auxiliary upper bound for the nonlocal side of the covariance in f0165550. The local total H(F) still requires actual same-sign degree-two normalized sector pressure (5b3b5548), and correct physical H, a, rho, beta powers of the observed C1/C2 and local derivative remain necessary; no conclusion of screened physical rate from just this bound. No score.
