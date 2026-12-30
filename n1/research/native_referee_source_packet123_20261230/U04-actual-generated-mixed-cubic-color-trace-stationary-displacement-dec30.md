# Actual original Mixed (4)-(5): ordered Wick derivative and color-trace cancellation

Original exact overlap_occupied_mixed_dec24.md and Generated(2), tree 4f09814db59708457bc4fed099cb21d7f19f01a0. The previous occupied receiver supplies the literal common low-order cumulants and physical read lists. This note expands the finite Gaussian/cubic step including the color-zero contraction; no new fit or additional model.

At a fixed genuine ideal geometric tree tag, work in the original fine slice. Write A=A_id(0), C=A^{-1}, m=a_lin(b), a=m+Z, Z the centered real Gaussian with this actual covariance. Let R=R_int,3 be the whole cubic of the original positive gauge action minus actual affine square and coarse base. Let W1 be the actual zero-wave occupied degree-one coefficient (even exterior coefficient), W2 degree two. First scalar linear coefficient vanishes by common color invariance; the free graph has already zero constant. No Haar or loop coefficient is restored by hand.

For ordinary scalar coordinates, define the exact Gaussian moments
E[X_j X_k X_l] = m_j m_k m_l + m_j C_kl+m_k C_jl+m_l C_jk,
E[X_i X_j X_k X_l] = m_i m_j m_k m_l + six single-pair terms C_ab m_c m_d + C_ij C_kl+C_ik C_jl+C_il C_jk.
Subtracting m_i times the first moment leaves precisely
  C_ij(m_k m_l+C_kl)+C_ik(m_j m_l+C_jl)+C_il(m_j m_k+C_jk).
This is the direct fourth-order Wick formula, no integration-by-parts boundary question. For the actual cubic coefficient T_jkl in R (arbitrary ordered tensor, not assumed symmetric), sum all three placements. Relabel the actual dummy indices, giving
Cov(X_i,R(X)) = Σ_j C_ij Σ_kl (T_jkl+T_kjl+T_klj)(m_k m_l+C_kl)
= (C ∂R(m))_i + (C t)_i,
where t_j=Σ_kl (T_jkl+T_kjl+T_klj) C_kl. The same formula handles cubic factors containing external b by adding degree≤3 terms: the gradient expectation of a quadratic term is its gradient at m, linear term constant; purely external term has zero covariance. Apply coefficientwise to W1=linear in a,b. There are no complex conjugates; coefficient multiplication is in the actual commutative even exterior algebra.

The extra t is exactly the color-invariant linear functional in original Mixed(4). The whole cubic scalar at fixed geometric tag (not each individual path summand) is invariant under the common adjoint SU(2) rotation of all fine/coarse Lie algebra arguments. Its color tensor is obtained by differentiating this exact scalar identity at the identity (choose the symmetric cubic polarization if desired). The flat fine slice covariance is C_geom⊗δ_color because the actual flat gauge Hessian is scalar on the adjoint color representation and its inverse carries the same color. The output gradient color c and contracted colors b then have the form
  t_{i,c}=Σ_{j,k,b} T'_{i,j,k;c,b,b} C_geom(j,k),
for T' the actual three gradient placements summed, with external b factors excluded from this quadratic-fluctuation piece. Let s_a(c)=1 for c=a and −1 otherwise, the adjoint matrix of the actual SU(2) π rotation about color axis a (choose a normalized standard su2 basis only for this audit). Each T' component transforms with sign s_a(c)s_a(b)^2=s_a(c). Hence t_{i,c}=s_a(c)t_{i,c}. Choose a≠c, so t_{i,c}=−t_{i,c} and is zero. This is an explicit check of the original invariant-vector argument, not an assumption that an individual Taylor coefficient or arbitrary interacting color covariance vanishes. Thus Cov(W1,R)= (∂_a W1) C ∂_a R(m).

The actual affine center is m+ν₂ at second Taylor order, and its exact stationary affine equation gives grad E_aff,3(m)=−A ν₂. Output coarse base has no fine derivative; grad R=grad S3−grad E_aff,3=grad S3 +Aν₂. Consequently the actual linear mean shift plus the mixed cubic covariance gives
   ν₂−C grad R = −C grad S3 = a₂
using C A=I on the same original ideal fine slice. The exact corrected quadratic coefficient in the original positive occupied logarithm is
  W2(m,b)+(∂_a W1)a₂
  +½ E[∂_a² W2[Z,Z]]
  +½ E[((∂_a W1)Z)^2].
The last two terms have no external b; the self term may have four external exterior slots and must not be discarded because a later vacuum projection vanishes. Their coefficients are independent of the slowly growing chart threshold S_y (only actual fixed flat covariance and rooted coefficient tables), so after the one physical Gaussian pair they are O(g² poly(b_cover)), not O(g² S_y^j). This is the reason they fit the original Generated(1) norm substantially smaller than w(x). The first two terms are precisely the same original stationary graph/rooted scalar matching jets, including the actual compensated kinetic row, not a separate effective center.

In the actual localized comparison, replace the finite short root tensors by their ideal complete path sums with one exp(-c b_cover) discrepancy; because every conditional covariance Wick term still has a connecting covariance edge, root inward summation preserves that error with the complete exponential connected coefficient norm. Never sum a disconnected product over arbitrary roots. For actual tag average use law of total covariance exactly: E_tag Cov_cond + Cov_tag(mean1,mean2). The second term vanishes for the whole IDEAL first coefficients by original tag-independent values; localized tags are not declared independent at overlapping roots. On cut lists subtract that tag-independent ideal mean, bound its per-root discrepancy by exp(-c b_cover), use actual independent tag windows for disjoint roots, and the actual polynomial count O((1+b_cover)^4) for overlapping roots. This yields exp-small localized error under the original actual overlap cover norm and maintains the same local profiles and masks.

Native drafts OriginalActualMixedCubicMoment432.lean (ordered moment/gradient identity) and OriginalActualMixedStationaryColor432.lean (explicit half-turn trace and same inverse affine shift) have been archived for strict sequential replay; until then no new native report.
