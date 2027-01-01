import ComponentBound.Delay

/-! Absorb arbitrary fixed powers into one positive cover reserve. Order zero consumes no multiplicative constant from the derivative rate. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open scoped ENNReal
open Guarded (factor fourth)
variable {K R D B μ : ℝ} {d n : ℕ}

variable {f : ℕ} {ρ Z : ℝ}

theorem spare (k f : ℕ) (hρ : 0 < ρ) :
    (1+(f:ℝ))^k ≤ (1+k/ρ)^k * Real.exp (ρ*f) := by
  by_cases h : k = 0
  · simp only [h,pow_zero,one_mul]
    exact Real.one_le_exp (by positivity)
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have a : 1+(f:ℝ) ≤ (1+k/ρ)*Real.exp (ρ*f/k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    have e : k/ρ*(ρ*f/k) = (f:ℝ) := by field_simp
    nlinarith only [e,show 0 ≤ k/ρ by positivity,show 0 ≤ ρ*f/k by positivity]
  refine (pow_le_pow_left₀ (by positivity) a k).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_div_cancel₀ _ hk.ne']

theorem active {U : ℝ} (hu : 0 ≤ U) (size : (d:ℝ) ≤ U*f) :
    (d:ℝ)+1 ≤ (1+U)*(1+f) := by
  nlinarith [Nat.cast_nonneg (α:=ℝ) f]

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.spare
#print axioms XuGap.ComponentBound.active
