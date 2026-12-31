import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SameLawConditionalSourceTest

/-- Keep the same scalar denominator in the joint, single and test moments. -/
theorem normalized_covariance (F X W D : ℝ) (hD : D ≠ 0) :
    F/D - (X/D)*(W/D) = (F*D-X*W)/D^2 := by
  have h : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  simp only [div_eq_mul_inv,pow_two,mul_inv_rev]
  calc
    _ = F*D⁻¹ - X*W*(D⁻¹*D⁻¹) := by ring
    _ = (F*D-X*W)*(D⁻¹*D⁻¹) := by
      have h' : F*D⁻¹ = F*D*(D⁻¹*D⁻¹) := by
        calc
          _ = (F*D⁻¹)*(D*D⁻¹) := by rw [h,mul_one]
          _ = _ := by ring
      rw [h']; ring

theorem centered_test (F X W D q : ℝ) :
    (F-q*X)*D-X*(W-q*D) = F*D-X*W := by ring

theorem reset_joint_split {R : Type*} [CommRing R] (J M N Q : R) :
    J = Q*N + (M-Q)*N + (J-M*N) := by ring

/-- Cross-term doubling given the odd/skew reversal identity. -/
theorem doubled_cross (jj jk kj kk : ℝ) (h : kj=jk) :
    -((jj+jk+kj+kk)-jj)/2 = -jk-kk/2 := by rw [h]; ring

theorem truncation_rate (eta : ℝ) :
    2*eta+3*(-(1/2:ℝ)+4*eta) = -(3/2:ℝ)+14*eta := by ring

theorem rate_numeric : -(3/2:ℝ)+14*(1/1000:ℝ) = -(743/500:ℝ) := by norm_num

#print axioms normalized_covariance
#print axioms centered_test
#print axioms reset_joint_split
#print axioms doubled_cross
#print axioms truncation_rate
#print axioms rate_numeric
end SameLawConditionalSourceTest
