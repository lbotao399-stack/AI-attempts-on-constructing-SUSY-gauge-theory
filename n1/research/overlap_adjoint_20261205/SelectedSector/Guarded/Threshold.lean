import Guarded.Price

/-! Exact delay threshold for paying the read count, with the empty-direction case separated. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

theorem threshold (n b d : ℕ) (K a R μ : ℝ) :
    factor n K a R μ * (2*(b:ℝ)+1)^4 * d ≤ 1 ↔
      d = 0 ∨ 2*a*K*n + 4*(μ + Real.log ((2*(b:ℝ)+1)^4 * d)) ≤ a*R^2 := by
  by_cases hd : d = 0
  · simp [hd]
  have hp : 0 < (2*(b:ℝ)+1)^4 * d := by positivity
  rw [or_iff_right hd,factor,mul_assoc,← Real.exp_log hp,← Real.exp_add,Real.exp_le_one_iff]
  rw [Real.log_exp]
  constructor <;> intro e <;> linarith

end
end XuGap.Guarded
#print axioms XuGap.Guarded.threshold
