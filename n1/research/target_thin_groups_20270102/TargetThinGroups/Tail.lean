import TargetThinGroups.Bill

/-! The reciprocal volume-scale tail is controlled by the first scale. Keep the factor at the first level instead of replacing it by a volume constant. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
open Finset
theorem inverse_tail (v : 0 < X l) (g : ∀ i ≥ l, 3 * X i ≤ X (i+1)) :
    ∀ n ≥ l, (∑ i ∈ Ico l n, 2 * (X i)⁻¹) + 3 * (X n)⁻¹ ≤ 3 * (X l)⁻¹ := by
  have pos : ∀ n ≥ l, 0 < X n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact v
    | succ i hi ih => exact lt_of_lt_of_le (by positivity) (g i hi)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [sum_Ico_succ_top hi]
    have xiv := pos i hi
    have j := one_div_le_one_div_of_le (by positivity : 0 < 3 * X i) (g i hi)
    rw [one_div,one_div,mul_inv] at j
    linarith

end
end TargetThinGroups

#print axioms TargetThinGroups.inverse_tail
