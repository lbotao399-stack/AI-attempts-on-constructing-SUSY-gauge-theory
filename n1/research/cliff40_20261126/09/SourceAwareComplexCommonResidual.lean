import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace SourceAwareComplexCommonResidual

/-- The physical endpoint has the fixed physical denominator, not the
intermediate auxiliary deviation variable. -/
theorem physical_endpoint {K : Type*} [Field K] (b b0 e : K) (_he : e ≠ 0) :
    b0/e+(b-b0)/e = b/e := by ring

/-- The independent path division and deviation division agree at the
physical endpoint. -/
theorem normalized_mark_endpoint {K : Type*} [Field K] (k k0 e : K)
    (_he : e ≠ 0) :
    (k0/e+(k-k0)/e)/2 = k/(2*e) := by ring

theorem cauchy_axis_budget (eta kap : ℚ)
    (h₁ : eta=1/100) (h₂ : kap=1/200) :
    (4*eta+4*kap=3/50) ∧
    (-3/2+12*eta+14*kap= -131/100) ∧
    (-3/2+11*kap= -289/200) ∧
    (-3/2+12*eta+13*kap= -263/200) := by
  subst eta
  subst kap
  norm_num

theorem two_scale_slack :
    (0:ℚ)<1/200 ∧ (1:ℚ)/200<1/100 ∧
    -(131:ℚ)/100 < -11/10 ∧ -(289:ℚ)/200 < -131/100 := by norm_num

/-- Bernoulli reserve for independent Cauchy axes. -/
theorem product_reserve (m : ℕ) (x : ℝ) (_hx : 0 ≤ x) (h1 : x ≤ 1) :
    1 - (m:ℝ)*x ≤ (1-x)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
      calc
        1 - ((m:ℝ)+1)*x ≤ (1-(m:ℝ)*x)*(1-x) := by
          have hn : 0 ≤ (m:ℝ)*x^2 := by positivity
          nlinarith
        _ ≤ _ := h

theorem independent_taylor_factor (m : ℕ) :
    (3:ℝ)/4 ≤ (1 - 1/(4*(1+(m:ℝ))))^m := by
  let x : ℝ := 1/(4*(1+(m:ℝ)))
  have hp : 0 < 4*(1+(m:ℝ)) := by positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 := by
    dsimp [x]
    apply (div_le_iff₀ hp).2
    linarith [show 0 ≤ (m:ℝ) by positivity]
  apply le_trans _ (product_reserve m x hx hx')
  have hm : (m:ℝ)*x ≤ 1/4 := by
    dsimp [x]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).2
    linarith
  linarith

/-- Budget after the normalized scaled Gaussian mark: a bounded quadratic
mark and a cubic Cauchy remainder retain the stated margin. -/
theorem marked_remainder_rate (eta kap : ℚ) :
    2*kap+3*(-1/2+(4*eta+4*kap)) = -3/2+12*eta+14*kap := by ring

#print axioms physical_endpoint
#print axioms normalized_mark_endpoint
#print axioms cauchy_axis_budget
#print axioms two_scale_slack
#print axioms product_reserve
#print axioms independent_taylor_factor
#print axioms marked_remainder_rate

end SourceAwareComplexCommonResidual
