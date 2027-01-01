import BareBound.Polarity

/-! The totalized matrix series is zero in the nonsummable case. On every hermitian input the actual polarity therefore has operator norm at most one, globally. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} (H : Op n)

theorem dichotomy (h : star H = H) :
    polarity H = 0 ∨ star (polarity H) * polarity H = 1 := by
  by_cases a : Summable (terms H)
  · exact Or.inr (by rw [self_adjoint H h,involution H a])
  left
  change (1/16:ℂ) • H * series H = 0
  rw [series,tsum_eq_zero_of_not_summable a,mul_zero]

theorem norm_le [NeZero n] (h : star H = H) : ‖polarity H‖ ≤ 1 := by
  rcases dichotomy H h with e|e
  · simp [e]
  have a := congrArg norm e
  rw [CStarRing.norm_star_mul_self,norm_one] at a
  nlinarith

end
end XuGap.BareBound
#print axioms XuGap.BareBound.dichotomy
#print axioms XuGap.BareBound.norm_le
