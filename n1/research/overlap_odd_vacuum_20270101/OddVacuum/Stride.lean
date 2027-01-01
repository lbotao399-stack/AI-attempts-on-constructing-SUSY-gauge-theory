import Mathlib.Data.Complex.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Decreasing adjacent ratios in each parity class, in cross-multiplied form. No positivity in the interior of the sequence is assumed. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
namespace OddVacuum

def Stride (a : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → i % 2 = j % 2 → a i * a (j+2) ≤ a (i+2) * a j

def shift (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => a n

variable {a : ℕ → ℝ}

theorem Stride.shifted (h : Stride a) (p : ∀ i, 0 ≤ a i) : Stride (shift a) := by
  intro i j u v
  cases i with
  | zero =>
    cases j <;> simp only [shift, zero_mul]
    · simp
    · exact mul_nonneg (p _) (p _)
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact h i j (by omega) (by omega)

theorem shift_nn (p : ∀ i, 0 ≤ a i) : ∀ i, 0 ≤ shift a i
  | 0 => le_rfl
  | _+1 => p _

theorem Stride.crossed (h : Stride a) (p : ∀ i, 0 ≤ a i)
    (i j : ℕ) (u : i+2 ≤ j) (v : i % 2 = j % 2) :
    shift (shift a) i * a (j+2) ≤ a (i+2) * shift (shift a) j := by
  refine le_trans (b := a i * a j) ?_ ?_
  · match i with
    | 0 | 1 => simp only [shift,zero_mul]; exact mul_nonneg (p _) (p _)
    | i+2 => exact h i j (by omega) (by omega)
  · obtain ⟨j,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
    exact h i j (by omega) (by omega)

end OddVacuum

#print axioms OddVacuum.Stride.shifted
#print axioms OddVacuum.shift_nn
#print axioms OddVacuum.Stride.crossed
