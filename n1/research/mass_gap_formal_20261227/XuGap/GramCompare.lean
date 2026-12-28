import XuGap.OverlapDetBound
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# A determinant comparison from contraction of quadratic forms

Take square roots only in a finite dimensional auxiliary argument.
The final bound compares the original determinants without loss.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace XuGap

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {A B : CBlock I}

local notation "opI" => (toEuclideanCLM (𝕜 := ℂ) (n := I))

theorem square_det_control (hb : B.det ≠ 0)
    (he : ∀ v, ‖opI A v‖ ≤ ‖opI B v‖) :
    ‖A.det‖ ≤ ‖B.det‖ := by
  have hi := isUnit_iff_ne_zero.mpr hb
  have hc : ‖A * B⁻¹‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [map_mul,ContinuousLinearMap.mul_apply,one_mul]
    apply (he _).trans
    rw [← ContinuousLinearMap.mul_apply,← map_mul,mul_nonsing_inv _ hi,
      map_one,ContinuousLinearMap.one_apply]
  have hp := mul_le_mul_of_nonneg_right (block_det_le_one hc) (norm_nonneg B.det)
  rwa [← norm_mul,← det_mul,mul_assoc,nonsing_inv_mul _ hi,mul_one,one_mul] at hp

theorem gram_det_control (ha : A.PosSemidef) (hb : B.PosSemidef) (hr : B.det ≠ 0)
    (he : ∀ v, realForm v A ≤ realForm v B) :
    ‖A.det‖ ≤ ‖B.det‖ := by
  obtain ⟨X,hx⟩ := posSemidef_iff_eq_transpose_mul_self.mp ha
  obtain ⟨Y,hy⟩ := posSemidef_iff_eq_transpose_mul_self.mp hb
  subst A B
  have hi := right_ne_zero_of_mul (by rwa [← det_mul] : Yᴴ.det * Y.det ≠ 0)
  have hl : ‖X.det‖ ≤ ‖Y.det‖ := by
    apply square_det_control hi
    intro v
    have hz := he v
    change realForm v (star X * X) ≤ realForm v (star Y * Y) at hz
    rw [realForm_square,realForm_square] at hz
    exact le_of_sq_le_sq hz (norm_nonneg _)
  rw [det_mul,det_mul,det_conjTranspose,det_conjTranspose,norm_mul,norm_mul,norm_star,norm_star]
  exact mul_self_le_mul_self (norm_nonneg _) hl

end XuGap

#print axioms XuGap.square_det_control
#print axioms XuGap.gram_det_control
