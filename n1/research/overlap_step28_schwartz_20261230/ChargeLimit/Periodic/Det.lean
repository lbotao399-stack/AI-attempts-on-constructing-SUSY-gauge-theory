import ChargeLimit.MinorDet
import ChargeLimit.Periodic.Log

/-! Dimension-independent inverse bound and a determinant bound with only one factor of the matrix size in the exponent. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {f : ℂ → ℂ} {R M : ℝ} {z : ℂ}
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  {A B C D : Mat I I}

lemma near_one (ha : ‖A - 1‖ ≤ 1/2) : IsUnit A.det ∧ ‖A⁻¹‖ ≤ 2 := by
  have hh := isUnit_one_sub_of_norm_lt_one (show ‖1 - A‖ < 1 by
    rw [norm_sub_rev]
    linarith)
  rw [sub_sub_cancel,Matrix.isUnit_iff_isUnit_det] at hh
  have hb : ‖A⁻¹ - 1‖ ≤ ‖A⁻¹‖ * (1/2) := by
    have he := norm_mul_le A⁻¹ (1 - A)
    rw [mul_sub,mul_one,nonsing_inv_mul _ hh,norm_sub_rev (1:Mat I I) A] at he
    exact he.trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have ht := norm_le_norm_sub_add A⁻¹ (1:Mat I I)
  rw [norm_one] at ht
  exact ⟨hh,by linarith⟩

lemma size_det (ha : ‖A - 1‖ ≤ 1/2) :
    ‖A.det‖ ≤ Real.exp (Fintype.card I) := by
  have h : ‖A‖ ≤ 2 := by
    have ht := norm_le_norm_sub_add A (1:Mat I I)
    rw [norm_one] at ht
    linarith
  have hd := Minor.det_bound (show ‖(2:ℂ)⁻¹ • A‖ ≤ 1 by
    rw [norm_smul,norm_inv,Complex.norm_ofNat]
    linarith)
  rw [det_smul,norm_mul,norm_pow,norm_inv,Complex.norm_ofNat,inv_pow] at hd
  have hk := (inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^Fintype.card I)).mp hd
  rw [mul_one] at hk
  refine hk.trans ?_
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  exact (pow_le_pow_left₀ (by norm_num) he (Fintype.card I)).trans_eq (by
    rw [← Real.exp_nat_mul,mul_one])

end ChargeLimit.VectorLoop.WindowBound
