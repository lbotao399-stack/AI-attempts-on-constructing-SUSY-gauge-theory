import Paper.GramDet
import Paper.Pfaffian
import YM.CF.Fock.Salary

/-! # The sign of the occupied vacuum at a fixed field

When the occupied rank equals the size of the reference set, the
matrix element is a Pfaffian on the reference set. Compression of
the positive square root fixes its sign, even at a zero. At other
ranks both vacuum coefficients are zero by the grade projection. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Fock Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {n : Type} [Fintype n] [LinearOrder n]

/-- Only the restriction of the pair to the selected rows and columns matters. -/
theorem restrict_pf (s : Finset n) (J : Op n) :
    pf (cutM s * J * cutM s) s = pf J s := by
  unfold pf
  nth_rw 2 [← self_t s]
  rw [← pair_cov,quantCut,cut_apply,if_pos (mem_powerset.mpr (subset_refl _))]

theorem compressed_pos (s : Finset n) (P : Op n) (p : 0 ≤ P) :
    0 ≤ cutM s * P * cutM s := by
  have h := star_left_conjugate_nonneg p (cutM s)
  rwa [(cutM_idp s).isSelfAdjoint.star_eq] at h

theorem quant_pos (s : Finset n) (P : Op n) (p : 0 ≤ P) :
    0 ≤ quant P s s := by
  rw [principal]
  exact (Matrix.nonneg_iff_posSemidef.mp
    (add_nonneg (compressed_pos s P p) (cutM_idp s).one_sub.nonneg)).det_nonneg

theorem root_intertwines (A J L : Op n) (p : 0 ≤ A)
    (a : A * J = J * Aᵀ) (b : A * L = L * A) :
    CFC.sqrt A * J = J * (CFC.sqrt A)ᵀ ∧ CFC.sqrt A * L = L * CFC.sqrt A := by
  obtain ⟨q,hq⟩ := cfc_is_polynomial A (IsSelfAdjoint.of_nonneg p) Real.sqrt
  rw [CFC.sqrt_eq_real_sqrt A p,cfcₙ_eq_cfc,hq,transpose_aeval]
  exact ⟨intertwine_aeval a q,intertwine_aeval b q⟩

/-- The positive square root furnishes the congruence, including at a singular compression. -/
theorem compressed_pair (s : Finset n) (P J : Op n) (p : IsStarProjection P)
    (a : P * J = J * Pᵀ) (b : cutM s * J = J * cutM s) :
    ∃ c : ℂ, 0 ≤ c ∧ c^2 = quant P s s ∧ pf (P * J * Pᵀ) s = c * pf J s := by
  let L := cutM s
  let A := L * P * L
  have l : L * L = L := (cutM_idp s).1
  have t : Lᵀ = L := self_t s
  have h : 0 ≤ A := compressed_pos s P p.nonneg
  have e : A * J = J * Aᵀ := by
    change L * J = J * L at b
    unfold A
    rw [transpose_mul,transpose_mul,t,mul_assoc,b,← mul_assoc,mul_assoc L P,
        a,← mul_assoc,b,mul_assoc,mul_assoc]
  have k : A * L = L * A := by
    unfold A
    rw [mul_assoc,l,← mul_assoc,← mul_assoc,l]
  obtain ⟨u,v⟩ := root_intertwines A J L h e k
  refine ⟨_,quant_pos s _ (CFC.sqrt_nonneg A),?_,?_⟩
  · rw [pow_two,← column_product v,CFC.sqrt_mul_sqrt_self _ h,principal,principal]
    unfold padded A L
    have j := (cutM_idp s).1.eq
    rw [← mul_assoc,← mul_assoc,j,mul_assoc,j]
  have z : P * J * Pᵀ = P * J := by rw [mul_assoc,← a,← mul_assoc,p.1.eq]
  have w : CFC.sqrt A * J * (CFC.sqrt A)ᵀ = L * (P * J * Pᵀ) * L := by
    change L * J = J * L at b
    rw [mul_assoc,← u,← mul_assoc,CFC.sqrt_mul_sqrt_self _ h,z]
    unfold A
    rw [mul_assoc,b,← mul_assoc,← mul_assoc]
  rw [← pf_frame v,w]
  exact (restrict_pf s _).symm

/-- The rank selector also kills the reference component at unequal ranks. -/
theorem reference_component (s : Finset n) (P J : Op n) (p : IsStarProjection P) :
    (filled P J).ofLp s =
    if P.trace = trace (cutM s) then pf (P * J * Pᵀ) s else 0 := by
  obtain ⟨U,t,rfl⟩ := spot_projection P p
  rw [filled,lineOp,trace_twist,trace_cut,trace_cut]
  simp_rw [choose_nat _ _ _ (card_le_univ t),ite_smul,one_smul,zero_smul]
  rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_add_one_of_le (card_le_univ _))),
    selector_quant,act_mul,pair_cov,selector,cut_apply]
  simp [pf,eq_comm]

/-- Invertibility would conjugate the two projections and force equal ranks. -/
theorem unbalanced (P L D : Op n) (p : P * P = P) (l : L * L = L)
    (d : D = L * P + (1-L) * (1-P)) (e : trace P ≠ trace L) :
    D.det = 0 := by
  have r : D * P = L * D := by
    rw [d,add_mul,mul_assoc,p,mul_assoc (1-L),sub_mul 1 P,one_mul,p,sub_self,
      mul_zero,add_zero,mul_add,← mul_assoc,l,← mul_assoc L (1-L),mul_sub L 1 L,
      mul_one,l,sub_self,zero_mul,add_zero]
  by_contra z
  have u := isUnit_iff_ne_zero.mpr z
  apply e
  calc
    trace P = trace (D⁻¹ * (D * P)) := by rw [← mul_assoc,nonsing_inv_mul _ u,one_mul]
    _ = trace L := by rw [r,trace_mul_comm, mul_assoc,mul_nonsing_inv _ u,mul_one]

/-- The reference phase cancels even when the massless determinant is zero. -/
theorem signed_vacuum (s : Finset n) (P J D : Op n) (p : IsStarProjection P)
    (a : P * J = J * Pᵀ) (b : cutM s * J = J * cutM s) (w : ‖pf J s‖ = 1)
    (d : D = cutM s * P + (1-cutM s) * (1-P))
    (x : ℂ) (hx : 0 ≤ x) (q : x^2 = D.det) :
    inner ℂ (pf J s • basisKet s) (filled P J) = x := by
  rw [inner_smul_left,basis_inner,reference_component s P J p]
  change star (pf J s) * _ = _
  by_cases t : trace P = trace (cutM s)
  · obtain ⟨c,hc,h,e⟩ := compressed_pair s P J p a b
    rw [if_pos t,e,mul_left_comm,scale_unit_self w,mul_one]
    have y : c^2 = x^2 := by
      rw [h,principal,q]
      exact det_eq _ _ _ p.1.eq (cutM_idp s).1.eq t d
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp y with u|u
    · exact u
    have z : c ≤ 0 := u.le.trans (neg_nonpos.mpr hx)
    have v := le_antisymm z hc
    rw [v] at u
    rw [v,neg_eq_zero.mp u.symm]
  rw [if_neg t,mul_zero]
  rw [unbalanced P _ D p.1.eq (cutM_idp s).1.eq d t] at q
  exact ((pow_eq_zero_iff (show 2 ≠ 0 by decide)).mp q).symm

/-- The occupied vector has unit norm even when its reference component vanishes. -/
theorem pair_norm (P J : Op n) (p : IsStarProjection P) (a : P * J = J * Pᵀ)
    (w : J * star J = 1) (g : Jᵀ = -J) : ‖filled P J‖ = 1 := by
  have r : cc P = Pᵀ := by
    nth_rw 1 [← p.isSelfAdjoint.star_eq]
    ext i j
    simp [cc]
  have k : Fock.body P J = P * J := by
    rw [Fock.body,r,mul_assoc,← a,← mul_assoc,p.1.eq]
  have h : shrinkV P J = 1 := by
    rw [shrinkV,k,star_mul,p.isSelfAdjoint.star_eq,← mul_assoc,mul_assoc P J,
      w,mul_one,p.1.eq,add_sub_cancel]
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (show 4 ≠ 0 by decide)).mp
  rw [← determinant_filled p g,h,det_one,norm_one,one_pow]

end
end Paper.Occupied
