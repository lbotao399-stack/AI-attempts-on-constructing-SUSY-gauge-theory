import OddVacuum.Stride

/-! At a mass where one step costs half, consecutive weighted terms obey opposite one-sided bounds on the two sides of the chosen order. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
namespace OddVacuum

variable {a : ℕ → ℝ} {j : ℕ}

theorem Stride.tilt (h : Stride a) (x : ℝ) (p : 0 ≤ x) :
    Stride (fun i => a i * x ^ i) := by
  intro i k w u
  rw [mul_mul_mul_comm, mul_mul_mul_comm (a (i+2)), ← pow_add, ← pow_add,
      show i+2+k = i+(k+2) by omega]
  exact mul_le_mul_of_nonneg_right (h i k w u) (pow_nonneg p _)

theorem Stride.left (h : Stride a) (p : 0 < a j) (e : a j = 2 * a (j+2))
    {i : ℕ} (u : i ≤ j) (v : i % 2 = j % 2) : a i ≤ 2 * a (i+2) := by
  apply le_of_mul_le_mul_right _ p
  linear_combination 2 * h i j u v + a i * e

theorem Stride.right (h : Stride a) (p : 0 < a j) (e : a j = 2 * a (j+2))
    {i : ℕ} (u : j ≤ i) (v : i % 2 = j % 2) : 2 * a (i+2) ≤ a i := by
  apply le_of_mul_le_mul_right _ p
  linear_combination 2 * h j i u v.symm - a i * e

end OddVacuum

#print axioms OddVacuum.Stride.tilt
#print axioms OddVacuum.Stride.left
#print axioms OddVacuum.Stride.right
