import XuGap.WardTaperMonotone

/-!
# Interchanging the overlap and its complement inverts every positive mass
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {O : Matrix I I ℂ} {a : I → ℝ}

theorem circle_other (ho : circle O) : circle (1-O) := by
  rw [circle] at ho ⊢
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr ho)
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
  noncomm_ring

omit [Fintype I] in
theorem rem_eq (a : I → ℝ) : rem a = 1-diag a := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [rem,diag]
  · simp [rem,diag,h]

theorem inverse_factor (ha : ∀ i, 0 < a i) :
    diag a * diag a⁻¹ = 1 := by
  rw [diag_mul]
  have he : (fun i => a i * a⁻¹ i) = fun _ => 1 := by
    funext i
    exact mul_inv_cancel₀ (ha i).ne'
  rw [he]
  simp [diag]

theorem reciprocal_base (ha : ∀ i, 0 < a i) (O : Matrix I I ℂ) :
    base (rem a) O = diag a * base (rem a⁻¹) (1-O) := by
  rw [base,base,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,rem_eq a⁻¹,
    Matrix.mul_sub (diag a) 1 (diag a⁻¹),Matrix.mul_one,inverse_factor ha,rem_eq]
  noncomm_ring

theorem det_diag_norm (ha : ∀ i, 0 < a i) :
    ‖(diag a).det‖ = ∏ i, a i := by
  rw [diag,Matrix.det_diagonal,norm_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ha i)]

theorem reciprocal (ha : ∀ i, 0 < a i) (O : Matrix I I ℂ) :
    amplitude a O = Real.sqrt (∏ i, a i) * amplitude a⁻¹ (1-O) := by
  rw [amplitude,reciprocal_base ha,Matrix.det_mul,norm_mul,det_diag_norm ha,
    Real.sqrt_mul (Finset.prod_nonneg (fun i _ => (ha i).le))]
  rfl

#print axioms XuGap.WardTaper.circle_other
#print axioms XuGap.WardTaper.rem_eq
#print axioms XuGap.WardTaper.inverse_factor
#print axioms XuGap.WardTaper.reciprocal_base
#print axioms XuGap.WardTaper.det_diag_norm
#print axioms XuGap.WardTaper.reciprocal

end XuGap.WardTaper
