import Step08GaussianPfaffianNonnormal
import TargetThinPressure.Determinant

/-! The comparison needs the square of an arbitrary skew Gaussian. The auxiliary matrix need not be normal or invertible. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

theorem square_normalized {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ × Bool ≃ ι)
    (hr : C.map star = C) (hs : Cᵀ = -C) (h₂ : C * C = -1)
    (hc : pfaffian e C ≠ 0) (ha : Aᵀ = -A) :
    berezinOn (gaussianOn A) ^ 2 = (-C * A).det * berezinOn (gaussianOn C) ^ 2 := by
  have eq : C * (-C * A) = A := by
    rw [← mul_assoc,mul_neg,h₂,neg_neg,one_mul]
  have sd : (-C * A)ᵀ * C = C * (-C * A) := by
    rw [transpose_mul,transpose_neg,hs,neg_neg,ha,mul_assoc,h₂,neg_mul,mul_neg,
      mul_one,neg_neg,eq]
  have a := gaussian_pfaffian_real_charge_nonnormal e C (-C * A) hr h₂ sd
  have b := pfaffian_sq_real_charge_nonnormal e C (-C * A) hr h₂ sd
  rw [eq] at a b
  apply mul_right_cancel₀ (pow_ne_zero 2 hc)
  rw [← mul_pow,a,mul_pow,b]
  ring

theorem charge_det (h₂ : C * C = -1) : ‖(-C).det‖ = 1 := by
  have e : ‖(-C).det‖ ^ 2 = 1 := by
    rw [sq,← norm_mul,← det_mul,neg_mul_neg,h₂,det_neg,det_one,mul_one,norm_pow,
      norm_neg,norm_one,one_pow]
  nlinarith [norm_nonneg (-C).det]

theorem square_abs {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ × Bool ≃ ι)
    (hr : C.map star = C) (hs : Cᵀ = -C) (h₂ : C * C = -1)
    (hc : pfaffian e C ≠ 0) (ha : Aᵀ = -A) :
    ‖berezinOn (gaussianOn A)‖ ^ 2 = ‖A.det‖ * ‖berezinOn (gaussianOn C)‖ ^ 2 := by
  rw [← norm_pow,square_normalized e hr hs h₂ hc ha,norm_mul,norm_pow,det_mul,
    norm_mul,charge_det h₂,one_mul]

end
end TargetThinPressure

#print axioms TargetThinPressure.square_normalized
#print axioms TargetThinPressure.charge_det
#print axioms TargetThinPressure.square_abs
