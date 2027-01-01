import OddVacuum.Stride

/-! Multiplying by a real nonnegative constant plus X squared preserves the two parity inequalities. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
namespace OddVacuum

variable {a : ℕ → ℝ} {c : ℝ}

theorem Stride.quadratic (h : Stride a) (p : ∀ i, 0 ≤ a i) (q : 0 ≤ c) :
    Stride (fun i => shift (shift a) i + c * a i) := by
  intro i j u v
  by_cases e : i = j
  · subst j
    exact le_of_eq (mul_comm _ _)
  have h₀ := (h.shifted p).shifted (shift_nn p) i j u v
  have h₁ := mul_le_mul_of_nonneg_left (h.crossed p i j (by omega) v) q
  have h₂ := mul_le_mul_of_nonneg_left (h i j u v) (sq_nonneg c)
  change shift (shift a) i * a j ≤ a i * shift (shift a) j at h₀
  change (shift (shift a) i + c * a i) * (a j + c * a (j+2)) ≤
    (a i + c * a (i+2)) * (shift (shift a) j + c * a j)
  linear_combination h₀ + h₁ + h₂

theorem Stride.single (a : ℕ → ℝ) (p : ∀ i, 0 ≤ a i)
    (e : ∀ i, a (i+1) = 0) : Stride a := by
  intro i j _ _
  rw [show a (j+2) = 0 from e (j+1),mul_zero]
  exact mul_nonneg (p _) (p _)

end OddVacuum

#print axioms OddVacuum.Stride.quadratic
#print axioms OddVacuum.Stride.single
