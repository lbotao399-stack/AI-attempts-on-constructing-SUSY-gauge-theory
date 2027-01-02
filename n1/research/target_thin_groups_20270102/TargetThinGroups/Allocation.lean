import TargetThinGroups.Varying

/-! The actual per-root price may use a new scale ratio and a new inherited coefficient for every scale of the expansion. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology Finset
variable {K L D c J B C P F b₀ b₁ b₂ : ℝ} {l q : ℕ} {M x₀ : ℕ → ℝ}
def allocation (D c K B C P b₀ b₁ b₂ : ℝ) (M : ℕ → ℝ) (l q : ℕ) (u : ℝ) : Prop :=
  ∃ (n : ℕ) (p g h Y : ℕ → ℝ) (S : ℕ → Finset ℕ) (L₀ J₀ : ℕ → ℝ), l ≤ n ∧
    varying L₀ J₀ D c K B C (spectator B C) (radius C P) P M p g h q l n ∧
    g l ≤ ordinary C (spectator B C) (M l) + thin C (radius C P) P (M l) (M q) ∧
    (∀ i ∈ Ico l n, 1 ≤ Y i ∧ Y i ≤ M i) ∧
    u ≤ b₀ + b₁ * (g l + h l) + b₂ * varying_sum L₀ J₀ D c M Y p g h l n S

theorem normalize_account (a : ∀ i ≥ l, eligible D c K (M i))
    (hc : 0 < c) (b : 0 ≤ b₂) {u : ℝ}
    (w : allocation D c K B C P b₀ b₁ b₂ M l q u) :
    account 1 D (c/2) 1 B C P b₀ b₁ b₂ M l q u := by
  obtain ⟨n,p,g,h,Y,S,L₀,J₀,e,d,s,m,v⟩ := w
  exact ⟨n,p,g,h,Y,S,e,normalize a hc d,s,m,v.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (normalize_sum a hc d m S) b))⟩

end
end TargetThinGroups

#print axioms TargetThinGroups.allocation
#print axioms TargetThinGroups.normalize_account
