import TargetThinGroups.Supply

/-! The scale X is the auxiliary price center. Its logarithmic coefficient is not the physical bare coupling displacement between two starts. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology TargetThinQuotient
variable {x t u δ K C : ℝ} {X M : ℕ → ℝ} {q s : ℕ}
variable {L D c J B F P : ℝ} {L₀ J₀ p₀ g₀ h₀ Y : ℕ → ℝ} {l n : ℕ}
open Finset
variable {b₀ b₁ b₂ u : ℝ}
def spaced (M L₀ : ℕ → ℝ) : Prop :=
  M 0 = 1 ∧ ∀ i, 3 ≤ L₀ i ∧ M (i+1) = L₀ i * M i

theorem spacing_bound (e : spaced M L₀) (i : ℕ) : 1 ≤ M i ∧ 3 * M i ≤ M (i+1) := by
  have u : 1 ≤ M i := by
    induction i with
    | zero => exact e.1.ge
    | succ i h =>
      rw [(e.2 i).2]
      exact one_le_mul_of_one_le_of_one_le ((by norm_num : (1:ℝ) ≤ 3).trans (e.2 i).1) h
  exact ⟨u, (mul_le_mul_of_nonneg_right (e.2 i).1 (zero_le_one.trans u)).trans_eq (e.2 i).2.symm⟩

theorem spacing_large (e : spaced M L₀) : Tendsto M atTop atTop := by
  have h : ∀ i : ℕ, (i:ℝ) ≤ M i := by
    intro i
    induction i with
    | zero => rw [e.1]; norm_num
    | succ i ih =>
      push_cast
      obtain ⟨a,b⟩ := spacing_bound e i
      linarith
  exact tendsto_atTop_mono h tendsto_natCast_atTop_atTop

theorem spacing_mono (e : spaced M L₀) : Monotone M := by
  apply monotone_nat_of_le_succ
  intro i
  obtain ⟨a,b⟩ := spacing_bound e i
  linarith

end
end TargetThinGroups

#print axioms TargetThinGroups.spaced
#print axioms TargetThinGroups.spacing_bound
#print axioms TargetThinGroups.spacing_large
#print axioms TargetThinGroups.spacing_mono
