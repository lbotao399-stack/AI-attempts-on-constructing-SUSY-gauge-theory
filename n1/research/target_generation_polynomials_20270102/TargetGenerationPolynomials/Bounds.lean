import TargetGenerationPolynomials.Scalar

/-! One summed reading has the same exponent as the simultaneous estimate. The forward constant for the norm is multiplied by the square root of the roster length. -/

namespace TargetGenerationPolynomials
noncomputable section
open Filter Topology TargetGenerationWords
variable {I : Type} {a : I → ℕ → ℕ → ℝ} {v : I → ℝ} {L : List I} {B : ℝ}
theorem total_small (h : ∀ i ∈ L, ∃ v, converges (a i) v ∧ 0 ≤ v) (C y : ℝ)
    (e : observed L a ((C*y)^2)) :
    small (total L a) ((√(L.length : ℝ) * C * y)^2) := by
  choose! v t _ using h
  rw [small_iff (total_limit t),mul_assoc,mul_pow,Real.sq_sqrt (by positivity)]
  exact sum_upper ((observed_iff t).mp e)

theorem all_small (h : ∀ i ∈ L, ∃ v, converges (a i) v ∧ 0 ≤ v)
    (e : small (total L a) B) : observed L a B := by
  choose! v t p using h
  rw [observed_iff t]
  exact fun i hi => (sum_lower p i hi).trans ((small_iff (total_limit t)).mp e)

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.total_small
#print axioms TargetGenerationPolynomials.all_small
