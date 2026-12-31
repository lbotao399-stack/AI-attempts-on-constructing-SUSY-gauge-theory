import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace ShiftedCommonReferenceGaussianRecompensation

/-- Exact covariance congruence, given the intertwining binomial series. -/
theorem scalar_covariance_congruence {R : Type*} [Ring R] (S C ST N : R)
    (h : C*ST=S*C) (h2 : S*S=N) :
    S*C*ST = N*C := by
  rw [mul_assoc, h, ← mul_assoc, h2]

theorem normalized_weak_endpoint {F : Type*} [Field F] (b b0 e en : F)
    (he : e ≠ 0) (hen : en ≠ 0) :
    b0/e+(en/e)*((b-b0)/en)=b/e := by
  field_simp
  ring

theorem degree_caps :
    (2:ℕ) ≤ 2 ∧ 3+2 ≤ 5 ∧ 3+3+2 ≤ 8 ∧ 4+2 ≤ 8 := by norm_num

theorem next_rate :
    (-3/2:ℚ)+18*(1/100) = -33/25 ∧ (-33/25:ℚ) < -11/10 := by norm_num

theorem radius_ratio (N : ℕ) (D U R : ℝ)
    (hU : 0 ≤ U) (hD : D ≤ U*R) (hR : 1 ≤ R) :
    2*D/(8*(1+(N:ℝ))*(1+U)*R) ≤ 1/(4*(1+(N:ℝ))) := by
  have hh : 0 < 1+(N:ℝ) := by positivity
  have hr : 0 < R := by linarith
  have hU' : 0 < 1+U := by linarith
  have hp : D ≤ (1+U)*R := by
    calc
      D ≤ U*R := hD
      _ ≤ (1+U)*R := by nlinarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 8*(1+(N:ℝ)) by positivity)]

theorem multi_cauchy_reserve (m : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hm : (m:ℝ)*x ≤ 1/4) (h1 : x ≤ 1) :
    3/4 ≤ (1-x)^m := by
  have hB : 1-(m:ℝ)*x ≤ (1-x)^m := by
    clear hm
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.cast_succ,pow_succ]
        have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
        calc
          1-((m:ℝ)+1)*x ≤ (1-(m:ℝ)*x)*(1-x) := by
            have ht : 0 ≤ (m:ℝ)*x^2 := by positivity
            nlinarith
          _ ≤ _ := h
  linarith

#print axioms scalar_covariance_congruence
#print axioms normalized_weak_endpoint
#print axioms degree_caps
#print axioms next_rate
#print axioms radius_ratio
#print axioms multi_cauchy_reserve

end ShiftedCommonReferenceGaussianRecompensation
