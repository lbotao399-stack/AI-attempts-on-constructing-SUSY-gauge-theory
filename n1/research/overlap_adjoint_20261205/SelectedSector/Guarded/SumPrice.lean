import Guarded.ReadCount

/-! Use the common Gaussian constant after summing the charged majorants. The owner price is independent of the number of words. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open GroupedPaths MeasureTheory Matrix
open scoped ENNReal
variable {J χ ι : Type} [Fintype χ]
    (coord : J × χ ↪ ι) (old U : Finset J)
variable {γ : Type} [Fintype γ] [Fintype ι] [DecidableEq J]
    (β : ℂ) (K D a R S : ℝ) (k : ℕ) (x : γ → ℝ) (B μ : ℝ)

omit [DecidableEq J] in
theorem one_factor {w : ℝ} (hw : 0 ≤ w) :
    integralPrice β K D a R S k (embed coord old) x (B * w) =
      ENNReal.ofReal w * integralPrice β K D a R S k (embed coord old) x B := by
  rw [mul_comm B w]
  exact scale_price coord old β K D a R S k x B hw

omit [DecidableEq J] in
theorem sum_price {I : Type} (f : I → ℝ≥0∞) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (bd : ∀ i, f i ≤ ENNReal.ofReal (p i) * integralPrice β K D a R S k (embed coord old) x B)
    {P : ℝ} (sp : Summable p ∧ (∑' i, p i) ≤ P) :
    (∑' i, f i) ≤ integralPrice β K D a R S k (embed coord old) x (B * P) := by
  have hP := (tsum_nonneg hp).trans sp.2
  refine (ENNReal.tsum_le_tsum bd).trans ?_
  rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg hp sp.1,
    one_factor coord old β K D a R S k x B hP]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal sp.2) _

end
end XuGap.Guarded
#print axioms XuGap.Guarded.one_factor
#print axioms XuGap.Guarded.sum_price
